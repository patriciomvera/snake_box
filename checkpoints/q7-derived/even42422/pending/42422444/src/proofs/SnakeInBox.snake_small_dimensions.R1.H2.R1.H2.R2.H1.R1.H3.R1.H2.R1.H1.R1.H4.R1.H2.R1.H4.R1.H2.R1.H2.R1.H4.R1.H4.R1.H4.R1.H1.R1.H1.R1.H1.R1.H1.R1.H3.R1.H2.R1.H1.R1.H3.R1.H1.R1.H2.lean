import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s25217 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123159530176596) (lf 155653) (lf 155653)) (node (lf 7046750245) (lf 792710507210866700) (lf 7046750245) (lf 7046750245)) (lf 14295916691) (lf 140204243140798)) (node (node (lf 1140957193) (lf 1103486371706159116) (lf 1140957193) (lf 1140957193)) (node (lf 4362477613) (lf 101165405372442) (lf 4362477613) (lf 4362477613)) (lf 15101304989) (lf 3211601)) (node (node (lf 14564139169) (lf 16443179112) (lf 14564139169) (lf 14564139169)) (node (lf 869299194305118368) (lf 7305766428382346068006) (lf 869299194305118368) (lf 869299194305118368)) (lf 134155788370084) (lf 94568469331996)) (node (node (lf 12819095707) (lf 747672311913824264) (lf 12819095707) (lf 12819095707)) (node (lf 119311039013063) (lf 118760007335998) (lf 119311039013063) (lf 119311039013063)) (lf 140203773485231) (lf 1785946))) (node (node (node (lf 2483134469) (lf 139653412798566) (lf 2483134469) (lf 2483134469)) (node (lf 15772000427) (lf 828750302298767380) (lf 15772000427) (lf 15772000427)) (lf 9002984002601856041108) (lf 3293453)) (node (node (lf 14026940553) (lf 134704671146006) (lf 14026940553) (lf 14026940553)) (node (lf 170428463464486) (lf 882793494874718240) (lf 170428463464486) (lf 170428463464486)) (lf 1008928926708908190) (lf 3408225)) (node (node (lf 10537361555) (lf 134706147213416) (lf 10537361555) (lf 10537361555)) (node (lf 15235342531) (lf 7674737340853250474026) (lf 15235342531) (lf 15235342531)) (lf 131407143297191) (lf 126454307012636)) (node (node (lf 123705863954589) (lf 999900281473581064) (lf 123705863954589) (lf 123705863954589)) (node (lf 120410416439491) (lf 1071975471858434118) (lf 120410416439491) (lf 120410416439491)) (lf 2007219) (lf 125359358771296))) (node (node (node (lf 1122313) (lf 9150621008329054142554) (lf 1122313) (lf 1122313)) (node (lf 103915728511141) (lf 891794097059708948) (lf 103915728511141) (lf 103915728511141)) (lf 1117015867454554312) (lf 3178785)) (node (node (lf 12013756563) (lf 1103490771363348516) (lf 12013756563) (lf 12013756563)) (node (lf 1581245) (lf 972874287541518372) (lf 1581245) (lf 1581245)) (lf 123709890961617) (lf 3244399)) (node (node (lf 121506840682651) (lf 666607518621007880) (lf 121506840682651) (lf 121506840682651)) (node (lf 954873085387358340) (lf 104465953521726) (lf 954873085387358340) (lf 954873085387358340)) (lf 1925227) (lf 125355869110316)) (node (node (lf 2617548835) (lf 972891877848776712) (lf 2617548835) (lf 2617548835)) (lf 6375989319) (lf 17114783975) (lf 119859653066816))) (node (node (node (lf 85771571798148) (lf 1103464381204840456) (lf 85771571798148) (lf 85771571798148)) (node (lf 7449468967) (lf 891795196571336726) (lf 7449468967) (lf 7449468967)) (lf 999920078253867210) (lf 3506497)) (node (node (lf 10604437650) (lf 134701315325990) (lf 10604437650) (lf 10604437650)) (node (lf 1144019871287591070) (lf 1071946878650482724) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 15369789603) (lf 3539321)) (node (node (lf 1302559) (lf 6493992579054663139336) (lf 1302559) (lf 1302559)) (node (lf 126457663250626) (lf 118761215950928) (lf 126457663250626) (lf 126457663250626)) (lf 69826438324327) (lf 8486529189186280128556)) (node (node (lf 125905692565637) (lf 828747003226963980) (lf 125905692565637) (lf 125905692565637)) (lf 1513254010252492816) (lf 1711434936395595868) (lf 128656283091016)))) (node (node (node (node (lf 1335429) (lf 136353669906516) (lf 1335429) (lf 1335429)) (node (lf 3288637449) (lf 101164465848332) (lf 3288637449) (lf 3288637449)) (lf 1744981) (lf 3227907)) (node (node (lf 2214731785) (lf 1103503963892465676) (lf 2214731785) (lf 2214731785)) (node (lf 12953460911) (lf 738678306798600224) (lf 12953460911) (lf 12953460911)) (lf 6510338139) (lf 3342673)) (node (node (lf 972878685320429716) (lf 134704671522884) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1597507) (lf 7674737338654227218470) (lf 1597507) (lf 1597507)) (lf 61029942616135) (lf 125354795368476)) (node (node (lf 14966841503) (lf 7010555456314998652936) (lf 14966841503) (lf 14966841503)) (node (lf 114912455598217) (lf 972886384317087812) (lf 114912455598217) (lf 114912455598217)) (lf 1949872) (lf 1917034))) (node (node (node (lf 4630814725) (lf 8486511196778003169364) (lf 4630814725) (lf 4630814725)) (node (lf 1053937981860438178) (lf 7010501419716539875348) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 188022797254726) (lf 3244303)) (node (node (lf 7674638256168252833928) (lf 1103472079396962336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819341483) (lf 999917875270238240) (lf 12819341483) (lf 12819341483)) (lf 1144036915530023070) (lf 3375461)) (node (node (lf 120407194820755) (lf 6051162634893771505672) (lf 120407194820755) (lf 120407194820755)) (node (lf 1613893) (lf 999900284157935664) (lf 1613893) (lf 1613893)) (lf 1108012517094375590) (lf 9150566931048665137180)) (node (node (lf 10805813393) (lf 8191210127429340741640) (lf 10805813393) (lf 10805813393)) (node (lf 128656686538946) (lf 118761215295568) (lf 128656686538946) (lf 128656686538946)) (lf 1859795) (lf 126459138850916))) (node (node (node (lf 9731907717) (lf 8486529217773582450784) (lf 9731907717) (lf 9731907717)) (node (lf 792728653582860428) (lf 6125039690877872898070) (lf 792728653582860428) (lf 792728653582860428)) (lf 50033349713947) (lf 3326241)) (node (node (lf 1243008891726479364) (lf 1103503965503078436) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12953559197) (lf 882806693040783396) (lf 12953559197) (lf 12953559197)) (lf 1013431976714764496) (lf 3482023)) (node (node (lf 121506572230797) (lf 675614717875765256) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276696404100) (lf 118760410644548) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 109412288167125515646877738) (lf 139649520484396)) (node (node (lf 11476967587) (lf 118756383457288) (lf 11476967587) (lf 11476967587)) (lf 14027448519) (lf 206716307144808) (lf 128655746220096))) (node (node (node (lf 253969) (lf 1103489669972656136) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 6051252716781923729434) (lf 12819243183) (lf 12819243183)) (lf 999919527894007962) (lf 3227973)) (node (node (lf 14563942551) (lf 134702523875376) (lf 14563942551) (lf 14563942551)) (node (lf 175926223028256) (lf 7305703377987562766374) (lf 175926223028256) (lf 175926223028256)) (lf 1876069) (lf 3391869)) (node (node (lf 6375612447) (lf 972867688592605192) (lf 6375612447) (lf 6375612447)) (node (lf 40136939708425) (lf 122060287705182) (lf 40136939708425) (lf 40136939708425)) (lf 13503584176538181550126) (lf 125357211287616)) (node (node (lf 125355399856260) (lf 6051252709085342334988) (lf 125355399856260) (lf 125355399856260)) (lf 14027448521) (lf 16376365244) (lf 9150539933640156676168)))) (node (node (node (node (lf 1597603) (lf 136354475212896) (lf 1597603) (lf 1597603)) (node (lf 1333122667527847972) (lf 6051225691885624573972) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 12544308438262509764628) (lf 3211529)) (node (node (lf 5436088337) (lf 134702523645972) (lf 5436088337) (lf 5436088337)) (node (lf 12953460881) (lf 747685506053357600) (lf 12953460881) (lf 12953460881)) (lf 123710025195727) (lf 3490133)) (node (node (lf 1269787) (lf 134703462809670) (lf 1269787) (lf 1269787)) (node (lf 6644342851) (lf 936839988938145830) (lf 6644342851) (lf 6644342851)) (lf 13208364209916567371846) (lf 7379562406379015110684)) (node (node (lf 53330676293661) (lf 792708308187611144) (lf 53330676293661) (lf 53330676293661)) (node (lf 936859236700815496) (lf 999917877686157380) (lf 936859236700815496) (lf 936859236700815496)) (lf 958515) (lf 125358553464916))) (node (node (node (lf 13221568645) (lf 9150621005030519259220) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 828753600833699860) (lf 26941055082509) (lf 26941055082509)) (lf 15101272277) (lf 3178773)) (node (node (lf 1812127763) (lf 134704671227936) (lf 1812127763) (lf 1812127763)) (node (lf 12819259547) (lf 7010510435711887654948) (lf 12819259547) (lf 12819259547)) (lf 1585320401457348640) (lf 3506533)) (node (node (lf 1286173) (lf 630578721601978376) (lf 1286173) (lf 1286173)) (node (lf 117111478853827) (lf 891809490222497840) (lf 117111478853827) (lf 117111478853827)) (lf 7047274597) (lf 8486529180390187106332)) (node (node (lf 123705863938193) (lf 7674728314962298044424) (lf 123705863938193) (lf 123705863938193)) (node (lf 1695823) (lf 1071978764487688286) (lf 1695823) (lf 1695823)) (lf 991349) (lf 139653412798566))) (node (node (node (lf 9887652997286160605188) (lf 9371981940512506298464) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1433647) (lf 828753600967917590) (lf 1433647) (lf 1433647)) (lf 122610379350219) (lf 3260715)) (node (node (lf 117108525670547) (lf 1103478676869480486) (lf 117108525670547) (lf 117108525670547)) (node (lf 8523358271) (lf 999900283352629284) (lf 8523358271) (lf 8523358271)) (lf 1013430876934635680) (lf 3506547)) (node (node (lf 103914386137229) (lf 6051252706886319079432) (lf 103914386137229) (lf 103914386137229)) (node (lf 6912860231) (lf 936857586492899398) (lf 6912860231) (lf 6912860231)) (lf 130857656139978) (lf 125355869110316)) (node (node (lf 12013854883) (lf 6124985642184786214924) (lf 12013854883) (lf 12013854883)) (lf 14966972619) (lf 136905708437688) (lf 8486511185782886891584))) (node (node (node (lf 1302673) (lf 134699302060040) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 7305631313796454940698) (lf 16040452267) (lf 16040452267)) (lf 6241869853) (lf 3342663)) (node (node (lf 10805747849) (lf 1103503966308384816) (lf 10805747849) (lf 10805747849)) (node (lf 106115691421857) (lf 882806693175001126) (lf 106115691421857) (lf 106115691421857)) (lf 59930162274341) (lf 3506557)) (node (node (lf 4228112407) (lf 6494001586253917896712) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874309) (lf 130854232637544) (lf 57729796874309) (lf 57729796874309)) (lf 16040943791) (lf 1638472)) (node (node (lf 843815) (lf 7305631306099873546252) (lf 843815) (lf 843815)) (lf 14027399313) (lf 1720444884832075838) (lf 9371954905720602493000)))) (node (node (node (node (lf 1409359877) (lf 136354743648356) (lf 1409359877) (lf 1409359877)) (node (lf 1342130966160039970) (lf 7305604288900155785236) (lf 1342130966160039970) (lf 1342130966160039970)) (lf 119311307415701) (lf 3178765)) (node (node (lf 11879456909) (lf 134700107366420) (lf 11879456909) (lf 11879456909)) (node (lf 1466515) (lf 118759605141536) (lf 1466515) (lf 1466515)) (lf 140202833862815) (lf 3359067)) (node (node (lf 1270064574955216914) (lf 134704133898320) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 14161584323) (lf 999890383721447462) (lf 14161584323) (lf 14161584323)) (lf 131407143526599) (lf 116558702215196)) (node (node (lf 87046201075363972919820304) (lf 891813890416492552) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1663051) (lf 972891882009526342) (lf 1663051) (lf 1663051)) (lf 13651140117477859147826) (lf 139652204838996))) (node (node (node (lf 11074183301) (lf 8486511200076538052698) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 792714905257377812) (lf 97318390292621) (lf 97318390292621)) (lf 136904298930377) (lf 3244315)) (node (node (lf 14161191059) (lf 1103478676735262756) (lf 14161191059) (lf 14161191059)) (node (lf 104466222563482) (lf 8191102056431446442020) (lf 104466222563482) (lf 104466222563482)) (lf 123710025212065) (lf 3359083)) (node (node (lf 18143888187405) (lf 6493920521460625080328) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111478853765) (lf 882809992917844030) (lf 117111478853765) (lf 117111478853765)) (lf 66527500738633) (lf 109962706092076)) (node (node (lf 15101075617) (lf 7674737322161552801800) (lf 15101075617) (lf 15101075617)) (lf 7449747535) (lf 2007269) (lf 8412616123096857378880))) (node (node (node (lf 1206988891270258692) (lf 9150621013826612281444) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 3154468903) (lf 936849887629803542) (lf 3154468903) (lf 3154468903)) (lf 122610245066955) (lf 3424567)) (node (node (lf 117108525670533) (lf 1103489671985922086) (lf 117108525670533) (lf 117108525670533)) (node (lf 140200686117039) (lf 936838889426518052) (lf 140200686117039) (lf 140200686117039)) (lf 7181492323) (lf 3424633)) (node (node (lf 8117414157133615939732) (lf 7305631303900850290696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 113263121064130) (lf 1071965575314260038) (lf 113263121064130) (lf 113263121064130)) (lf 7315742821) (lf 8634031084182186917932)) (node (node (lf 1351717) (lf 972858892767887372) (lf 1351717) (lf 1351717)) (lf 16040845519) (lf 1007723) (lf 9150620994035402981440))) (node (node (node (lf 1695903) (lf 1103472078054785036) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 882806692369694746) (lf 1450033) (lf 1450033)) (lf 15101305051) (lf 3244363)) (node (node (lf 14563844233) (lf 134703463465030) (lf 14563844233) (lf 14563844233)) (node (lf 106115557171377) (lf 118759605190694) (lf 106115557171377) (lf 106115557171377)) (lf 107598678076771388835266596) (lf 3408255)) (node (node (lf 10805829783) (lf 7305658325498614562824) (lf 10805829783) (lf 10805829783)) (node (lf 12101532530700077023240) (lf 891817186803892286) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 17114718415) (lf 126457259802696)) (node (node (lf 15436464295) (lf 6494001588452941152268) (lf 15436464295) (lf 15436464295)) (lf 6107603027) (lf 140204310257855) (lf 9150620998433449492552))))) (node (node (node (node (node (lf 286739) (lf 125358553464916) (lf 286739) (lf 286739)) (node (lf 3288653833) (lf 936849886958714892) (lf 3288653833) (lf 3288653833)) (lf 14698569923) (lf 140203706269886)) (node (node (lf 2214731789) (lf 1103489670241091596) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 7674737332057157451802) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14832803997) (lf 3244369)) (node (node (lf 14564139145) (lf 134706147819630) (lf 14564139145) (lf 14564139145)) (node (lf 869299194305052832) (lf 972881984257245222) (lf 869299194305052832) (lf 869299194305052832)) (lf 1099004218327990436) (lf 105563585773596)) (node (node (lf 14966579355) (lf 8781397851398063046664) (lf 14966579355) (lf 14966579355)) (node (lf 114912455614601) (lf 999903577860980798) (lf 114912455614601) (lf 114912455614601)) (lf 9372022478413690945710) (lf 1835104))) (node (node (node (lf 4630618117) (lf 136355146301546) (lf 4630618117) (lf 4630618117)) (node (lf 11745452195) (lf 7231844334202947633172) (lf 11745452195) (lf 11745452195)) (lf 9003002017000365523092) (lf 3326221)) (node (node (lf 11879587985) (lf 134700241584150) (lf 11879587985) (lf 11879587985)) (node (lf 170428463366166) (lf 7674737335355692335136) (lf 170428463366166) (lf 170428463366166)) (lf 1144037465621479582) (lf 3440993)) (node (node (lf 120407060603027) (lf 5460866824533992112136) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 891813893100847152) (lf 14161633475) (lf 14161633475)) (lf 1108016365720846534) (lf 128653330300956)) (node (node (lf 12953329823) (lf 101164197412872) (lf 12953329823) (lf 12953329823)) (node (lf 129207314800843) (lf 999907975907491910) (lf 129207314800843) (lf 129207314800843)) (lf 2023651) (lf 126458870415456))) (node (node (node (lf 4899020805) (lf 9371981937213971415130) (lf 4899020805) (lf 4899020805)) (node (lf 97318390243469) (lf 936830093333495828) (lf 97318390243469) (lf 97318390243469)) (lf 1794139) (lf 3211553)) (node (node (lf 14161240211) (lf 1103492970386636836) (lf 14161240211) (lf 14161240211)) (node (lf 1548461) (lf 792723701350400036) (lf 1548461) (lf 1548461)) (lf 123709890961569) (lf 3285391)) (node (node (lf 86322065875085) (lf 7305586267904576503816) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026930679425286276) (lf 891820490707484740) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 61030076604459) (lf 126455380754476)) (node (node (lf 2885984291) (lf 8191291192222633558024) (lf 2885984291) (lf 2885984291)) (lf 7449731143) (lf 139654621749478) (lf 123158187999296))) (node (node (node (lf 94567664820356) (lf 1103469878763061256) (lf 94567664820356) (lf 94567664820356)) (node (lf 7449600047) (lf 936831192845123606) (lf 7449600047) (lf 7449600047)) (lf 999920078253867162) (lf 3522881)) (node (node (lf 12416376981) (lf 1103512761730449446) (lf 12416376981) (lf 12416376981)) (node (lf 1581121) (lf 828755801064947750) (lf 1581121) (lf 1581121)) (lf 15772475619) (lf 3187075)) (node (node (lf 2214846491) (lf 828752500516749320) (lf 2214846491) (lf 2214846491)) (node (lf 1646665) (lf 999913478834339920) (lf 1646665) (lf 1646665)) (lf 61030076833839) (lf 8634103141776224976940)) (node (node (lf 94569074278532) (lf 7231817308207136849932) (lf 94569074278532) (lf 94569074278532)) (lf 1513262256791076880) (lf 2007261) (lf 136352864600136)))) (node (node (node (node (lf 1597573) (lf 123159932829786) (lf 1597573) (lf 1597573)) (node (lf 7046832165) (lf 891789699013197836) (lf 7046832165) (lf 7046832165)) (lf 12544308438262509879364) (lf 3318163)) (node (node (lf 3288473609) (lf 134699570495500) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 6494001599448057430048) (lf 106114751766673) (lf 106114751766673)) (lf 69825498701915) (lf 3375445)) (node (node (lf 972878684649324680) (lf 134703328591940) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4765294659) (lf 972886382303821862) (lf 4765294659) (lf 4765294659)) (lf 61029942616103) (lf 126454307012636)) (node (node (lf 8191210140627843104918) (lf 7231916385199915925512) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 119310502109321) (lf 891820485338775620) (lf 119310502109321) (lf 119310502109321)) (lf 15973613744) (lf 2031736))) (node (node (node (lf 9463472261) (lf 8486529211176512684116) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 8191093040436098662420) (lf 1417261) (lf 1417261)) (lf 188021991850006) (lf 3260687)) (node (node (lf 1204243) (lf 134702523744288) (lf 1204243) (lf 1204243)) (node (lf 12685041819) (lf 118757994070048) (lf 12685041819) (lf 12685041819)) (lf 1843297) (lf 3391845)) (node (node (lf 14698143899) (lf 6124949611188743929864) (lf 14698143899) (lf 14698143899)) (node (lf 55531042054213) (lf 101166881767472) (lf 55531042054213) (lf 55531042054213)) (lf 1108016365720617126) (lf 8412724189696705167388)) (node (node (lf 12953329821) (lf 855758702970912776) (lf 12953329821) (lf 12953329821)) (node (lf 128657491869899) (lf 999913473465630800) (lf 128657491869899) (lf 128657491869899)) (lf 1859763) (lf 128658162139236))) (node (node (node (lf 13490004101) (lf 9150612004428334268512) (lf 13490004101) (lf 13490004101)) (node (lf 846773498580123788) (lf 828752501456273430) (lf 846773498580123788) (lf 846773498580123788)) (lf 104576584825608357357961290) (lf 3457321)) (node (node (lf 10182981046450943836164) (lf 134701181108260) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12684992669) (lf 891813892295540772) (lf 12684992669) (lf 12684992669)) (lf 1013431976714764448) (lf 3359091)) (node (node (lf 88521223348365) (lf 5903651732698609958920) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 999906881764573252) (lf 1630279) (lf 1630279)) (lf 131407411962059) (lf 105564659515436)) (node (node (lf 12013838499) (lf 999873891047030792) (lf 12013838499) (lf 12013838499)) (lf 14966989007) (lf 25233924212) (lf 136352327729216))) (node (node (node (lf 385041) (lf 1103490769484300296) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 6125039693076896153626) (lf 16040468655) (lf 16040468655)) (lf 1810525) (lf 3162439)) (node (node (lf 12416376969) (lf 1103489672657010736) (lf 12416376969) (lf 12416376969)) (node (lf 1441187619047604256) (lf 972874287675736102) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 59930430971973) (lf 3416479)) (node (node (lf 2080595991) (lf 8191093033839028895752) (lf 2080595991) (lf 2080595991)) (node (lf 57729796874311) (lf 14497022056) (lf 57729796874311) (lf 57729796874311)) (lf 16040943847) (lf 126456722931776)) (node (node (lf 1026915284114751620) (lf 6125039685380314759180) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 15101206735) (lf 2089087) (lf 8265123239698251857992)))) (node (node (node (node (lf 106663500726404) (lf 139653010145376) (lf 106663500726404) (lf 106663500726404)) (node (lf 1400875) (lf 6125012668180596998164) (lf 1400875) (lf 1400875)) (lf 119311307530437) (lf 3227913)) (node (node (lf 5436219409) (lf 1103489670777962516) (lf 5436219409) (lf 5436219409)) (node (lf 864788446912544912) (lf 828759099197227040) (lf 864788446912544912) (lf 864788446912544912)) (lf 140202833862875) (lf 3539285)) (node (node (lf 1270031589472165906) (lf 1103512763877933126) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 5033746499) (lf 999917875672891430) (lf 5033746499) (lf 5033746499)) (lf 13208364209916567371814) (lf 105563585773596)) (node (node (lf 53330676293649) (lf 8781442887394336833544) (lf 53330676293649) (lf 53330676293649)) (node (lf 972888033719779464) (lf 118760409989188) (lf 972888033719779464) (lf 972888033719779464)) (lf 1007715) (lf 126458065109076))) (node (node (node (lf 10000375941) (lf 9150639019429028773972) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 7010510426915794632724) (lf 59926403915789) (lf 59926403915789)) (lf 136903762026697) (lf 3227925)) (node (node (lf 10134659219) (lf 134700912672800) (lf 10134659219) (lf 10134659219)) (node (lf 12819194011) (lf 7305658340891777351716) (lf 12819194011) (lf 12819194011)) (lf 1585320401323032608) (lf 3359079)) (node (node (lf 18143888236565) (lf 5682263782215928414216) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907571876035) (lf 999917876343980080) (lf 125907571876035) (lf 125907571876035)) (lf 66527500755017) (lf 9371972895929856196636)) (node (node (lf 123708011454621) (lf 972885280778911752) (lf 123708011454621) (lf 123708011454621)) (lf 5436465227) (lf 958565) (lf 139654620758136))) (node (node (node (lf 1206980094371930116) (lf 9150639026026098540640) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 3288719403) (lf 972868789043773462) (lf 3288719403) (lf 3288719403)) (lf 122610379350171) (lf 3326251)) (node (node (lf 10537312389) (lf 101166210785318) (lf 10537312389) (lf 10537312389)) (node (lf 12953575599) (lf 101166076461092) (lf 12953575599) (lf 12953575599)) (lf 1859683) (lf 3252619)) (node (node (lf 121506572181645) (lf 6125039683181291503624) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736546106405347394) (lf 118760544862278) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 130857656139946) (lf 126455380754476)) (node (node (lf 15235080355) (lf 6493920523659648335884) (lf 15235080355) (lf 15235080355)) (lf 16040714443) (lf 1121531563521802424) (lf 9150593972437638709312))) (node (node (node (lf 1433745) (lf 1103463281961631756) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 972865490777276442) (lf 12819226791) (lf 12819226791)) (lf 6510321749) (lf 3490121)) (node (node (lf 12416458901) (lf 134701986414640) (lf 12416458901) (lf 12416458901)) (node (lf 106115691389105) (lf 891813892429758502) (lf 106115691389105) (lf 106115691389105)) (lf 107598678076773038304280644) (lf 3539325)) (node (node (lf 6375596055) (lf 828753600028393480) (lf 6375596055) (lf 6375596055)) (node (lf 44535120437257) (lf 972885284402790462) (lf 44535120437257) (lf 44535120437257)) (lf 17114718439) (lf 116561655005256)) (node (node (lf 11678310562) (lf 972865489837752332) (lf 11678310562) (lf 11678310562)) (lf 15101206673) (lf 1720444884831944766) (lf 8486529204579442917448)))) (node (node (node (node (lf 2483101701) (lf 139653278580836) (lf 2483101701) (lf 2483101701)) (node (lf 11745468587) (lf 972862191839690772) (lf 11745468587) (lf 11745468587)) (lf 121510330671253) (lf 3195149)) (node (node (lf 14026940557) (lf 1103472078725873686) (lf 14026940557) (lf 14026940557)) (node (lf 4228276247) (lf 999900283084193824) (lf 4228276247) (lf 4228276247)) (lf 140202699612367) (lf 3391835)) (node (node (lf 87421711769747) (lf 134705074339934) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235326147) (lf 8781650069469870669862) (lf 15235326147) (lf 15235326147)) (lf 131407143526567) (lf 119857237147676)) (node (node (lf 10625756967207516225552) (lf 909828288926007304) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1486237360290619458) (lf 8191291226307494019142) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 2023669) (lf 125358956118106))) (node (node (node (lf 13221666949) (lf 8634085152666482901082) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059301) (lf 936849887495585812) (lf 103915460059301) (lf 103915460059301)) (lf 15101272265) (lf 3277083)) (node (node (lf 10403111059) (lf 134702523777060) (lf 10403111059) (lf 10403111059)) (node (lf 104466222497946) (lf 747687705076613156) (lf 104466222497946) (lf 104466222497946)) (lf 123710025179345) (lf 3391851)) (node (node (lf 10478164982626875818004) (lf 7010429355525432049672) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 125907571875973) (lf 891817192172601406) (lf 125907571875973) (lf 125907571875973)) (lf 8121032805) (lf 1409068)) (node (node (lf 123708011454609) (lf 972886380290555912) (lf 123708011454609) (lf 123708011454609)) (lf 5302214727) (lf 2007253) (lf 8486403099391829803072))) (node (node (node (lf 95118293082253) (lf 9371981942711529554020) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243499) (lf 101165136936982) (lf 4228243499) (lf 4228243499)) (lf 122610245066907) (lf 3350935)) (node (node (lf 954848892909928580) (lf 1103490771497566246) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200686117023) (lf 999917875538673700) (lf 140200686117023) (lf 140200686117023)) (lf 15504023779) (lf 3449251)) (node (node (lf 8117414157133615939724) (lf 7674566185375712411656) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1035941177416278210) (lf 936859785516154954) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 7315742765) (lf 8265123224305089069100)) (node (node (lf 6778298403) (lf 666609717644263436) (lf 6778298403) (lf 6778298403)) (lf 1712209) (lf 1007707) (lf 9372062987713613070400))) (node (node (node (lf 1695919) (lf 1103473177566429196) (lf 1695919) (lf 1695919)) (node (lf 3288719405) (lf 891813891624452122) (lf 3288719405) (lf 3288719405)) (lf 14832853205) (lf 3260747)) (node (node (lf 14564139157) (lf 134704134553680) (lf 14564139157) (lf 14564139157)) (node (lf 106115557105825) (lf 999900283486847014) (lf 106115557105825) (lf 106115557105825)) (lf 107598678076773038304034852) (lf 3441023)) (node (node (lf 12819112095) (lf 7674593206973476683784) (lf 12819112095) (lf 12819112095)) (node (lf 114912455614661) (lf 8781541996272953114686) (lf 114912455614661) (lf 114912455614661)) (lf 17114718383) (lf 136352864600136)) (node (node (lf 126455515504802) (lf 828753600296828940) (lf 126455515504802) (lf 126455515504802)) (lf 745555) (lf 140203773386943) (lf 9371981927318366765128))))) (node (node (node (node (node (lf 1161964990027153412) (lf 126458065109076) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 7046832167) (lf 118759604977676) (lf 7046832167) (lf 7046832167)) (lf 14698569875) (lf 3162371)) (node (node (lf 3288473613) (lf 1103492968776024076) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 6125057710773940551712) (lf 106114751783085) (lf 106114751783085)) (lf 1008927827197329564) (lf 3260753)) (node (node (lf 828750302433935496) (lf 1103490773510832196) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 869299194036617376) (lf 8191210143922015158310) (lf 869299194036617376) (lf 869299194036617376)) (lf 134155788124324) (lf 109961632350236)) (node (node (lf 12819095703) (lf 7305676339897124077576) (lf 12819095703) (lf 12819095703)) (node (lf 119310502125705) (lf 1071961172301643838) (lf 119310502125705) (lf 119310502125705)) (lf 16040730801) (lf 1867876))) (node (node (node (lf 2483200005) (lf 139654620758136) (lf 2483200005) (lf 2483200005)) (node (lf 15772016811) (lf 7305631310497920057364) (lf 15772016811) (lf 15772016811)) (lf 9003002018649834291348) (lf 3162383)) (node (node (lf 14027071633) (lf 1103472078994309146) (lf 14027071633) (lf 14027071633)) (node (lf 16711688377) (lf 891800694129475616) (lf 16711688377) (lf 16711688377)) (lf 9371954918371161129118) (lf 3490145)) (node (node (lf 14698127515) (lf 5682227753418909384712) (lf 14698127515) (lf 14698127515)) (node (lf 15235375299) (lf 936849889374634032) (lf 15235375299) (lf 15235375299)) (lf 1108016365720846502) (lf 136349911810076)) (node (node (lf 15100813471) (lf 7305766411889671651336) (lf 15100813471) (lf 15100813471)) (node (lf 129207314768067) (lf 8781650087062056714310) (lf 129207314768067) (lf 129207314768067)) (lf 2023635) (lf 128657893703776))) (node (node (node (lf 4899086345) (lf 9371999951612480929882) (lf 4899086345) (lf 4899086345)) (node (lf 103915728511117) (lf 118757188763668) (lf 103915728511117) (lf 103915728511117)) (lf 51133398212635) (lf 3244321)) (node (node (lf 7748434236364146507923) (lf 1103496268921569316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548445) (lf 8781442902787499622436) (lf 1548445) (lf 1548445)) (lf 123709890896033) (lf 3309935)) (node (node (lf 103914386186389) (lf 7674521149379438624776) (lf 103914386186389) (lf 103914386186389)) (node (lf 8412670170696942895236) (lf 909834889216999492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 109412288176133265261609034) (lf 128654404042796)) (node (node (lf 2886000675) (lf 936823496263729160) (lf 2886000675) (lf 2886000675)) (lf 7449862223) (lf 2039929) (lf 125357211287616))) (node (node (node (lf 94568470151309) (lf 1103472077786349576) (lf 94568470151309) (lf 94568470151309)) (node (lf 11879702699) (lf 118757322981398) (lf 11879702699) (lf 11879702699)) (lf 999920078253801626) (lf 3547567)) (node (node (lf 14563860629) (lf 134702523826218) (lf 14563860629) (lf 14563860629)) (node (lf 35738356162593) (lf 828759099599880230) (lf 35738356162593) (lf 35738356162593)) (lf 15772442819) (lf 3219847)) (node (node (lf 2214846487) (lf 7305649318299359805448) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453701) (lf 114361558171728) (lf 44535120453701) (lf 44535120453701)) (lf 13503584176538450182222) (lf 109964048269376)) (node (node (lf 125355869642914) (lf 7305604284502109274124) (lf 125355869642914) (lf 125355869642914)) (lf 12396644407632502259728) (lf 2007229) (lf 139651399532616)))) (node (node (node (node (lf 1335443) (lf 125359358771296) (lf 1335443) (lf 1335443)) (node (lf 7046733833) (lf 118756651892748) (lf 7046733833) (lf 7046733833)) (lf 12544308438262509879316) (lf 3383707)) (node (node (lf 5435957257) (lf 1103512759985618956) (lf 5435957257) (lf 5435957257)) (node (lf 12953460909) (lf 828753601639006240) (lf 12953460909) (lf 12953460909)) (lf 8523620447) (lf 3391829)) (node (node (lf 972878685320429704) (lf 1103496271203270726) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 5033730115) (lf 8191246172719034187814) (lf 5033730115) (lf 5033730115)) (lf 57731273252903) (lf 136349911810076)) (node (node (lf 1318945) (lf 7305703361494888349704) (lf 1318945) (lf 1318945)) (node (lf 119311039013001) (lf 972891881875308612) (lf 119311039013001) (lf 119311039013001)) (lf 15973613744) (lf 2080894))) (node (node (node (lf 10000343173) (lf 9150611997831264501844) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 738671709728833556) (lf 26941055131661) (lf 26941055131661)) (lf 123709622493385) (lf 3293455)) (node (node (lf 1543675923) (lf 1103489671583268896) (lf 1543675923) (lf 1543675923)) (node (lf 12684976283) (lf 6494001601647080685604) (lf 12684976283) (lf 12684976283)) (lf 53332689952801) (lf 3424613)) (node (node (lf 14698111123) (lf 6493884492663606050824) (lf 14698111123) (lf 14698111123)) (node (lf 11953868501719538221060) (lf 855780693203468336) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 66527500755045) (lf 9150593952646429409308)) (node (node (lf 15100813469) (lf 8781505937789120135176) (lf 15100813469) (lf 15100813469)) (node (lf 128657491845314) (lf 122060287049822) (lf 128657491845314) (lf 128657491845314)) (lf 1728691) (lf 136354743648356))) (node (node (node (lf 13490069641) (lf 9371972933313251541088) (lf 13490069641) (lf 13490069641)) (node (lf 846771849111306380) (lf 972867689532129302) (lf 846771849111306380) (lf 846771849111306380)) (lf 104576584825608357357961242) (lf 3162411)) (node (node (lf 10537312403) (lf 1103512761596231716) (lf 10537312403) (lf 10537312403)) (node (lf 1564735) (lf 936849888569327652) (lf 1564735) (lf 1564735)) (lf 1013431976714698912) (lf 3391859)) (node (node (lf 103914654638221) (lf 828747002958528520) (lf 103914654638221) (lf 103914654638221)) (node (lf 6912811079) (lf 107764488405060) (lf 6912811079) (lf 6912811079)) (lf 131407411962027) (lf 109962706092076)) (node (node (lf 15235063971) (lf 1071931485487693832) (lf 15235063971) (lf 15235063971)) (lf 16040730831) (lf 136905775325369) (lf 139650862661696))) (node (node (node (lf 647215) (lf 134704671031304) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 828750302701420570) (lf 11745452199) (lf 11745452199)) (lf 6510321755) (lf 3211591)) (node (node (lf 14563860617) (lf 1103490772168654896) (lf 14563860617) (lf 14563860617)) (node (lf 175926222913568) (lf 792724800862027814) (lf 175926222913568) (lf 175926222913568)) (lf 59930430971941) (lf 3441021)) (node (node (lf 4228112411) (lf 738665112659066888) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453641) (lf 130856380727406) (lf 44535120453641) (lf 44535120453641)) (lf 17114718443) (lf 136352327729216)) (node (node (lf 125355869642884) (lf 828750301761896460) (lf 125355869642884) (lf 125355869642884)) (lf 15101206729) (lf 69826438225983) (lf 9371927884122838220872)))) (node (node (node (node (lf 1089541) (lf 126459138850916) (lf 1089541) (lf 1089541)) (node (lf 1342097980676988962) (lf 828747003763834900) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 117112149942421) (lf 3260681)) (node (node (lf 9731940489) (lf 1103496267847827476) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 792721502327144480) (lf 1466419) (lf 1466419)) (lf 123710025195679) (lf 3359063)) (node (node (lf 10404368998033204142098) (lf 134703731245130) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 13356277955) (lf 118758396723238) (lf 13356277955) (lf 13356277955)) (lf 13208337187768711561254) (lf 109961632350236)) (node (node (lf 10625612834976808796176) (lf 855785093397463048) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 972891882211819656) (lf 1071975471724216388) (lf 972891882211819656) (lf 972891882211819656)) (lf 811091) (lf 128657088397396))) (node (node (node (lf 11074117765) (lf 9372062998708729348180) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 8191102047635353419796) (lf 97318390292645) (lf 97318390292645)) (lf 14564368585) (lf 3162395)) (node (node (lf 10403094675) (lf 1103473179177041956) (lf 10403094675) (lf 10403094675)) (node (lf 12013887643) (lf 7674593222366639472676) (lf 12013887643) (lf 12013887643)) (lf 123710025212121) (lf 3424615)) (node (node (lf 18143888236557) (lf 5903624711100845686792) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182403) (lf 118759067811888) (lf 125908377182403) (lf 125908377182403)) (lf 8121032807) (lf 9371981903129110954012)) (node (node (lf 12953329809) (lf 882780300735184904) (lf 12953329809) (lf 12953329809)) (lf 5436465223) (lf 958549) (lf 109964048269376))) (node (node (node (lf 1206988890464952324) (lf 9371999954911015813216) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 4228259887) (lf 747680008495218710) (lf 4228259887) (lf 4228259887)) (lf 121510733439179) (lf 3309873)) (node (node (lf 14295474325) (lf 134702523793446) (lf 14295474325) (lf 14295474325)) (node (lf 12953575583) (lf 972881984123027492) (lf 12953575583) (lf 12953575583)) (lf 6913040483) (lf 3375481)) (node (node (lf 6936696433977169445004) (lf 6493974564656153624584) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127007083520195) (lf 999907981276201030) (lf 127007083520195) (lf 127007083520195)) (lf 130857655943338) (lf 128654404042796)) (node (node (lf 15235113123) (lf 828743704692031500) (lf 15235113123) (lf 15235113123)) (lf 14966972615) (lf 136905573990584) (lf 8486529200181396406336))) (node (node (node (lf 1695889) (lf 1103466580496564236) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 6494001596149522546714) (lf 16040452263) (lf 16040452263)) (lf 6510321693) (lf 3162443)) (node (node (lf 14563942549) (lf 134702926594110) (lf 14563942549) (lf 14563942549)) (node (lf 106115691389089) (lf 909828290939273254) (lf 106115691389089) (lf 106115691389089)) (lf 107598678076773038304280612) (lf 3359103)) (node (node (lf 6375858207) (lf 7010510420318724866056) (lf 6375858207) (lf 6375858207)) (node (lf 57729259970569) (lf 7674737351848366751806) (lf 57729259970569) (lf 57729259970569)) (lf 16040911055) (lf 123158724870216)) (node (node (lf 126455515504802) (lf 6125057699778824273932) (lf 126455515504802) (lf 126455515504802)) (lf 1008921229322158224) (lf 140204310388959) (lf 9150611991234194735176)))) (node (node (node (node (lf 4630585349) (lf 128658296356966) (lf 4630585349) (lf 4630585349)) (node (lf 11611234467) (lf 6051252713483388846100) (lf 11611234467) (lf 11611234467)) (lf 9003002018649834406084) (lf 3244301)) (node (node (lf 10805715081) (lf 1103478675795738646) (lf 10805715081) (lf 10805715081)) (node (lf 3422871575) (lf 101165808025632) (lf 3422871575) (lf 3422871575)) (lf 140202699612319) (lf 3440987)) (node (node (lf 10671595675) (lf 16443441256) (lf 10671595675) (lf 10671595675)) (node (lf 13624729795) (lf 1071947978162110502) (lf 13624729795) (lf 13624729795)) (lf 135805726941383) (lf 123155772080156)) (node (node (lf 10805829789) (lf 936849886690279432) (lf 10805829789) (lf 10805829789)) (node (lf 1486246156383641666) (lf 936857581124190278) (lf 1486246156383641666) (lf 1486246156383641666)) (lf 2007267) (lf 126458467762266))) (node (node (node (lf 13221798021) (lf 9150593986731289870426) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 101165002719252) (lf 95119232770189) (lf 95119232770189)) (lf 16711950553) (lf 3326235)) (node (node (lf 12013723795) (lf 1103486373316771876) (lf 12013723795) (lf 12013723795)) (node (lf 103366039781530) (lf 8781397866791225835556) (lf 103366039781530) (lf 103366039781530)) (lf 123710025179297) (lf 3441003)) (node (node (lf 10478164982626875817996) (lf 7305577260705321746440) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 125908377182341) (lf 936853188446388286) (lf 125908377182341) (lf 125908377182341)) (lf 7047258185) (lf 119858310889516)) (node (node (lf 8265006124671624773776) (lf 8191246156226359771144) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 6375989323) (lf 17114800375) (lf 9150485886046581620800))) (node (node (node (lf 95118293049477) (lf 9150639028225121796196) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468971) (lf 972881983183503382) (lf 7449468971) (lf 7449468971)) (lf 122610245001371) (lf 3408193)) (node (node (lf 188435) (lf 1103492970520854566) (lf 188435) (lf 188435)) (node (lf 17114325167) (lf 118758262505508) (lf 17114325167) (lf 17114325167)) (lf 15772459235) (lf 3473785)) (node (node (lf 8117414155484147122316) (lf 720650714149552136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 126457260597442) (lf 118760813297738) (lf 126457260597442) (lf 126457260597442)) (lf 7315693613) (lf 9371927868729675431980)) (node (node (lf 6778363941) (lf 6051225687487578062860) (lf 6778363941) (lf 6778363941)) (lf 53331750412361) (lf 1007725) (lf 116561655005256))) (node (node (node (lf 113261375897744) (lf 1103475376589717516) (lf 113261375897744) (lf 113261375897744)) (node (lf 35737416622125) (lf 118759605092378) (lf 35737416622125) (lf 35737416622125)) (lf 14832853149) (lf 3293515)) (node (node (lf 12416458889) (lf 16443441336) (lf 12416458889) (lf 12416458889)) (node (lf 106115288670369) (lf 101166210678822) (lf 106115288670369) (lf 106115288670369)) (lf 125909316706469) (lf 3506559)) (node (node (lf 14966595743) (lf 972868788104249352) (lf 14966595743) (lf 14966595743)) (node (lf 119310502125765) (lf 936853183077679166) (lf 119310502125765) (lf 119310502125765)) (lf 140203773485287) (lf 139651399532616)) (node (node (lf 3288653861) (lf 8191102043237306908684) (lf 3288653861) (lf 3288653861)) (lf 14698586323) (lf 140204243271902) (lf 9372062992111659581512))))) (node (node (node (node (node (lf 1204357) (lf 128657088397396) (lf 1204357) (lf 1204357)) (node (lf 7046750217) (lf 999900281742016524) (lf 7046750217) (lf 7046750217)) (lf 981901281160872082) (lf 3195139)) (node (node (lf 5435957261) (lf 1103496267310956556) (lf 5435957261) (lf 5435957261)) (node (lf 11879702701) (lf 828752502127362080) (lf 11879702701) (lf 11879702701)) (lf 1826911) (lf 3293521)) (node (node (lf 972865490509791368) (lf 1103496271069052996) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 869298094524989600) (lf 855775195645329446) (lf 869298094524989600) (lf 869298094524989600)) (lf 1892455) (lf 1277980)) (node (node (lf 14966579351) (lf 828759097586614280) (lf 14966579351) (lf 14966579351)) (node (lf 119311039013061) (lf 7674737355146901635140) (lf 119311039013061) (lf 119311039013061)) (lf 1949904) (lf 1884262))) (node (node (node (lf 4630683653) (lf 9150566961834990714964) (lf 4630683653) (lf 4630683653)) (node (lf 15771984035) (lf 972865490374623252) (lf 15771984035) (lf 15771984035)) (lf 6375923735) (lf 3211535)) (node (node (lf 14027202705) (lf 134700510019610) (lf 14027202705) (lf 14027202705)) (node (lf 16644571321) (lf 936836690403262496) (lf 16644571321) (lf 16644571321)) (lf 1144037465621381278) (lf 3514795)) (node (node (lf 10671579283) (lf 5903588682303826657288) (lf 10671579283) (lf 10671579283)) (node (lf 8338874188302428700867) (lf 118759605272624) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1071983720075411622) (lf 8412670146501176623132)) (node (node (lf 123708011454623) (lf 7674701293364533772296) (lf 123708011454623) (lf 123708011454623)) (node (lf 119860593516738) (lf 118760812642378) (lf 119860593516738) (lf 119860593516738)) (lf 2023603) (lf 136354475212896))) (node (node (node (lf 1188989885118226436) (lf 9372063002007264231514) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 846773498580123812) (lf 6125012669280108625942) (lf 846773498580123812) (lf 846773498580123812)) (lf 52232909840411) (lf 3277089)) (node (node (lf 1220629) (lf 134704671260708) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 855785095276511268) (lf 12953559213) (lf 12953559213)) (lf 123709622460577) (lf 3342703)) (node (node (lf 121506572230805) (lf 8191029983444245594120) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026937276495052932) (lf 936856486981271620) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 109412288176133265261609002) (lf 136350985551916)) (node (node (lf 11208532131) (lf 999917873659625480) (lf 11208532131) (lf 11208532131)) (lf 14027448523) (lf 206716307144808) (lf 126456722931776))) (node (node (node (lf 94568470126724) (lf 134702523547656) (lf 94568470126724) (lf 94568470126724)) (node (lf 11879702695) (lf 999881587628425238) (lf 11879702695) (lf 11879702695)) (lf 990912328639266970) (lf 3195205)) (node (node (lf 12416458903) (lf 1103489672254357546) (lf 12416458903) (lf 12416458903)) (node (lf 175926223028272) (lf 7010555472807673069606) (lf 175926223028272) (lf 175926223028272)) (lf 15772442787) (lf 3375485)) (node (node (lf 4228128799) (lf 7674584199774221926408) (lf 4228128799) (lf 4228128799)) (node (lf 57729259987013) (lf 1071971072872398928) (lf 57729259987013) (lf 57729259987013)) (lf 13503516619794991923246) (lf 1572928)) (node (node (lf 1026915284114751620) (lf 972862191302819852) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 123709085573321) (lf 1810621) (lf 8486457146985404858440)))) (node (node (node (node (lf 1597587) (lf 126458870415456) (lf 1597587) (lf 1597587)) (node (lf 7046832137) (lf 1071933684510949388) (lf 7046832137) (lf 7046832137)) (lf 12544308434414017740820) (lf 3178761)) (node (node (lf 3288604689) (lf 1103472078591655956) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 7674593220167616217120) (lf 11879686289) (lf 11879686289)) (lf 8523604059) (lf 3473749)) (node (node (lf 972878685320413320) (lf 134704671539270) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 5570601027) (lf 891803992664358950) (lf 5570601027) (lf 5570601027)) (lf 61029808136231) (lf 139648446742556)) (node (node (lf 53330676293663) (lf 972874285662470152) (lf 53330676293663) (lf 53330676293663)) (node (lf 972891882211819716) (lf 936856481612562500) (lf 972891882211819716) (lf 972891882211819716)) (lf 1704112) (lf 119860995244116))) (node (node (node (lf 11074084997) (lf 9371972926716181774420) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 6494001592850987663380) (lf 24741897609229) (lf 24741897609229)) (lf 136904298930389) (lf 3326223)) (node (node (lf 1812111379) (lf 1103496268653133856) (lf 1812111379) (lf 1812111379)) (node (lf 12819259563) (lf 828753601907441700) (lf 12819259563) (lf 12819259563)) (lf 1585320401457348688) (lf 3457381)) (node (node (lf 981871590655615122) (lf 7305541231908302716936) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11953940559313576148996) (lf 972886382974910512) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 57731273498697) (lf 9371954881531346681884)) (node (node (lf 106113677893777) (lf 7305793433487435923464) (lf 106113677893777) (lf 106113677893777)) (node (lf 1053962173398212802) (lf 130856380121192) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1108019663920054450) (lf 139653278580836))) (node (node (node (lf 109960827576452) (lf 9150621011627589025888) (lf 109960827576452) (lf 109960827576452)) (node (lf 846773498580074636) (lf 6494001593950499291158) (lf 846773498580074636) (lf 846773498580074636)) (lf 104576584825608357357895706) (lf 3195179)) (node (node (lf 14295408787) (lf 1103475378334548006) (lf 14295408787) (lf 14295408787)) (node (lf 4362592303) (lf 118759605174308) (lf 4362592303) (lf 4362592303)) (lf 1013431976446263456) (lf 3424627)) (node (node (lf 121506840682637) (lf 7305604282303086018568) (lf 121506840682637) (lf 121506840682637)) (node (lf 6912794691) (lf 909835988728627270) (lf 6912794691) (lf 6912794691)) (lf 131407411765419) (lf 123156845821996)) (node (node (lf 11476983971) (lf 6051198665889813790732) (lf 11476983971) (lf 11476983971)) (lf 13893198023) (lf 136905708437720) (lf 9150539929242110165056))) (node (node (node (lf 1216014783430770704) (lf 1103503963624030216) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 12819226795) (lf 7231844337501482516506) (lf 12819226795) (lf 12819226795)) (lf 6241869909) (lf 3227975)) (node (node (lf 14564139159) (lf 134704671359024) (lf 14564139159) (lf 14564139159)) (node (lf 106115691421873) (lf 855785095410728998) (lf 106115691421873) (lf 106115691421873)) (lf 57731139018789) (lf 3473789)) (node (node (lf 6375596059) (lf 8781388844198808289288) (lf 6375596059) (lf 6375596059)) (node (lf 57729259986953) (lf 122058139566174) (lf 57729259986953) (lf 57729259986953)) (lf 16040943823) (lf 139650862661696)) (node (node (lf 6912532515) (lf 7231844329804901122060) (lf 6912532515) (lf 6912532515)) (lf 123709085524113) (lf 1720444884832075870) (lf 9150593976835685220424)))) (node (node (node (node (lf 872488965) (lf 128658162139236) (lf 872488965) (lf 872488965)) (node (lf 10994736874783114616866) (lf 7231817312605183361044) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 121510599237829) (lf 3326217)) (node (node (lf 10805715085) (lf 134704671129620) (lf 10805715085) (lf 10805715085)) (node (lf 1466531) (lf 936849888300892192) (lf 1466531) (lf 1466531)) (lf 140202833862863) (lf 3490135)) (node (node (lf 1270064574955225115) (lf 134704671621200) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 13624713411) (lf 1071975469710950438) (lf 13624713411) (lf 13624713411)) (lf 13208364209916567142438) (lf 9150485866255372320796)) (node (node (lf 10625756950164884652048) (lf 882806691161735176) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 972891882211803272) (lf 999906876395864132) (lf 972891882211803272) (lf 972891882211803272)) (lf 811059) (lf 136353669906516))) (node (node (node (lf 13221601413) (lf 8412724223781565628506) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511147) (lf 747678908983590932) (lf 103915728511147) (lf 103915728511147)) (lf 16711885013) (lf 3195163)) (node (node (lf 12013707411) (lf 1103475378200330276) (lf 12013707411) (lf 12013707411)) (node (lf 104466222563498) (lf 972868789983297572) (lf 104466222563498) (lf 104466222563498)) (lf 123710025212113) (lf 3457383)) (node (node (lf 15944730714125) (lf 6124985639985762959368) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377215173) (lf 1071953475720249392) (lf 125908377215173) (lf 125908377215173)) (lf 7047274569) (lf 105564659515436)) (node (node (lf 15100813457) (lf 7453376393276635529224) (lf 15100813457) (lf 15100813457)) (lf 6376005711) (lf 2040053) (lf 8265042170506912530496))) (node (node (node (lf 1206988891270283277) (lf 9372063005305799114848) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 7449485359) (lf 882806692101259286) (lf 7449485359) (lf 7449485359)) (lf 121510733373595) (lf 3359031)) (node (node (lf 14295408773) (lf 101166210834470) (lf 14295408773) (lf 14295408773)) (node (lf 17114341567) (lf 882795693897973796) (lf 17114341567) (lf 17114341567)) (lf 7181475939) (lf 3408249)) (node (node (lf 8117288054694580748428) (lf 7231844327605877866504) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127007486189767) (lf 108864000032838) (lf 127007486189767) (lf 127007486189767)) (lf 129207784521898) (lf 136350985551916)) (node (node (lf 8338730055520019054755) (lf 7305577262904345001996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 16040714439) (lf 1040507) (lf 9371972915721065496640))) (node (node (node (lf 1433759) (lf 1103469879031496716) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 828753601236353050) (lf 16040583343) (lf 16040583343)) (lf 6241820701) (lf 3195211)) (node (node (lf 12416360585) (lf 134703329247300) (lf 12416360585) (lf 12416360585)) (node (lf 106115691323553) (lf 936849888703545382) (lf 106115691323553) (lf 106115691323553)) (lf 107598678058756990325784612) (lf 3383707)) (node (node (lf 10805829787) (lf 7231871349203642138632) (lf 10805829787) (lf 10805829787)) (node (lf 57729796874249) (lf 972886383914434622) (lf 57729796874249) (lf 57729796874249)) (lf 16040911023) (lf 125357748158536)) (node (node (lf 15436406946) (lf 738667311682322444) (lf 15436406946) (lf 15436406946)) (lf 696403) (lf 140204310388927) (lf 9371972920119112007752)))) (node (node (node (node (lf 1409392645) (lf 136354877866086) (lf 1409392645) (lf 1409392645)) (node (lf 129204227498147) (lf 6125039689778361270292) (lf 129204227498147) (lf 129204227498147)) (lf 9003002018649834406036) (lf 3260685)) (node (node (lf 11879456905) (lf 134702523662358) (lf 11879456905) (lf 11879456905)) (node (lf 4228177943) (lf 7305793446681575456800) (lf 4228177943) (lf 4228177943)) (lf 1144037465621479630) (lf 3318163)) (node (node (lf 120407194837147) (lf 134705073422430) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161600707) (lf 101166479114282) (lf 14161600707) (lf 14161600707)) (lf 135805726941351) (lf 125354795368476)) (node (node (lf 106113677910173) (lf 118759604944904) (lf 106113677910173) (lf 106113677910173)) (node (lf 12175328519692063694914) (lf 118760544206918) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 2007251) (lf 128657491050586))) (node (node (node (lf 7231862348606289805445) (lf 9371972930014716657754) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460059277) (lf 7674737328758622568468) (lf 103915460059277) (lf 103915460059277)) (lf 16711885001) (lf 3490077)) (node (node (lf 14161207443) (lf 1103489671851704356) (lf 14161207443) (lf 14161207443)) (node (lf 104465551409306) (lf 828759099465662500) (lf 104465551409306) (lf 104465551409306)) (lf 123710025113761) (lf 3457387)) (node (node (lf 88521223397517) (lf 8191020976244990836744) (lf 88521223397517) (lf 88521223397517)) (node (lf 1026937276696404162) (lf 118760007991358) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 8121032777) (lf 123156845821996)) (node (node (lf 1335331) (lf 891787499989942280) (lf 1335331) (lf 1335331)) (lf 7449731147) (lf 16712130791) (lf 116561118134336))) (node (node (node (lf 774704907479523460) (lf 9371999957110039068772) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4228243495) (lf 7674737329858134196246) (lf 4228243495) (lf 4228243495)) (lf 120410684874907) (lf 3440961)) (node (node (lf 10671546515) (lf 134704671277094) (lf 10671546515) (lf 10671546515)) (node (lf 17114325151) (lf 999889284209819684) (lf 17114325151) (lf 17114325151)) (lf 15369789635) (lf 3506553)) (node (node (lf 8117414157133615890572) (lf 6125057697579801018376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 126457663258823) (lf 111063023288394) (lf 126457663258823) (lf 126457663258823)) (lf 1957999) (lf 9371954890327439704108)) (node (node (lf 125905692565667) (lf 6125012663782550487052) (lf 125905692565667) (lf 125905692565667)) (lf 12396644407632502259728) (lf 893021) (lf 126457259802696))) (node (node (node (lf 1187857) (lf 134702523580428) (lf 1187857) (lf 1187857)) (node (lf 4362477615) (lf 999900282681540634) (lf 4362477615) (lf 4362477615)) (lf 15101305045) (lf 3178833)) (node (node (lf 14563942537) (lf 134705074077790) (lf 14563942537) (lf 14563942537)) (node (lf 869299194305118384) (lf 1071957877524906022) (lf 869299194305118384) (lf 869299194305118384)) (lf 134155788370116) (lf 3539327)) (node (node (lf 10671579287) (lf 8191102041038283653128) (lf 10671579287) (lf 10671579287)) (node (lf 110514274869385) (lf 999917877283504190) (lf 110514274869385) (lf 110514274869385)) (lf 140203773485263) (lf 1736788)) (node (node (lf 2617548809) (lf 747674510937079820) (lf 2617548809) (lf 2617548809)) (lf 14295916739) (lf 140204243271870) (lf 119860995244116))))))
set_option maxRecDepth 524288 in
private def p25217 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33160e681ea89470f5c2514c9786160d4a645c3c906c131f60158060986f0fb42c746978bf609dc170459988521a5c2cc4be5806a1bde04d80608de702c40b186190de318d408946ef8136018a375c31506891ba62f0814f8cc60ba20a6c14d029e17a218dc31b063216ba372c16f0c491b8e1dc83e08db71bb435284ae8da702941fa460d8bae183231dc25b0c751b3e0468c968d930edc63e46c78b6e2f92362c3b519151b0e2eb8c36887316dc21c45498bb215222a3c5d90a8d15162ec8544889f176c227444b8bb6112a27bc5b309ed13e62d984f8881f16d420744118b6a1042206c5b5081917be2eb85ee889b176c226440b8b6a102a2f8c5d70be113ee2d984fa89e716cc27944f58b6613d235ac6db0d9d1ab636d86b48cb31b6c32c46a78db61ab233ac6eb0dd1001636980048c671b4c31946258dc61892302c6e30c09199637186748cc7199433146a58d4e1a9234bc6a70d2d1a4635386908ce71a9c339463f8d4e18fa35fc6c90d7d1ade36486b68d5f1b2435746b98dee1ae2359c6f70d65196e32d86c68d13196c344469f8d3e1b12323c6c30c8d181e37286068ccf1b9433345e18de61782376c6f10bc11ba637485e08da31bbc2f046098dda17822ccc6d10b31001630480048c0f181c00246058c0a001265fc163197d31ae2ed8c6a8be7175c2f945018b72140220fc5bb083d14162dc85048a0716e428144258b761092210c5bb084110762dd841c884716ec21145d18b6e1742661c5bf18292fa618e8be897af00bc5eb4cc184ee193a65fc0af0266044a65ec4e50025055e163824682ab055c2f381548c7705b431d811297bf12fc5ef4cbb8cfe0f8a141c255050518ee31d8218997305f425346518ada180a31dc6510c7532de30c86358dc618d265ac00f068d32ce0c18ca4996302d40094caf82f201f2656c011068d32ae0388075095132a61388582889300bc027444588921114365462b8796162a037c62b00dd31360418c4c994f029c1e4807c994b029c1e5807c9897312c02a4ca385ca0652650c66b0c1d20ee422848d1075327e33f83e48cef1b9433b4c9d84ca01f264dc28f00f93266133807c992f0dcc1ef471185ca1c4264ac3cb0951324e1ec84a899230f1c1d54c8f802e0152316c06f0c5a1a7c3628568991b0ecc1898c8b86da0d4a644c38107e918be317806e990f12b45ea4c858c261a0a312c62500dd1b3637586cd0b31320e18a841906813206146830298ff00741ba804698fb12b41f24c3f800a01bc61f860698f709ac2c146698da619a263cc1c9049519c632d86709897312c0374c778392078a313c62700dd31060378c4102252f5603783e517aa189263ac26b0b0d31ce62f82ec98e302040288c6f808e31b6309861c98d711b41fd8489089931a6244884c8ca31b0c3284c67851a078a632c6890cb6188a631c3c9062a0d62630c09904860a4a628c0990486314262fc6d90cbd317613381f28b93172462dc5e10dae1bac374464b8d92192a62cc26718711a8e35184b08d371bac34d4c578abe162236cc6db0db131561f684d08d1b1bac34645f3891a17ca629c52d177d1bd637b86f5183d193e1e6807c842f085c0378c3f0c9d1936371864c97831914309c6d30c25186e372861a8d9716642f08bc10d95183630685f298a300d402f4c4f8dca193a626c163026a01bc0298c4b8c4a1b8c30c46298c5201ba337c6d30cdd31261e3807c8cab01bc31682830c17182c32a4c478ac21d0a61dc06f1876183a622c27303e5310e361863a8c6f1b9431b466b8dc619aa620c637187f1b94313467b8c761b0c33d4c3d8c82065a35dc071052507b637586ba83cb079400481ec98771b8c3124c39838e07ca61bc5f11776171a61ac31506b930ce0058c318022078a5e4c031179130be2f8860d8dea1834373c6e70bc130b62b985fe83a707440e985ae8ba710dc2db82a50ba5173e2db84330b9d30ae05281bc985301ec2534c27839a004a32bc6f70cad309621f8c14984706441744c218962063406a8158983f175c2f94c1d87b6161a60dc34d17411b3e3678598983316f42ff46998dee1a6260bc0a3052530562db85ce982710a434586958dee1a52608c2b905760a5c1144c0f85220a2403e4c0d83aa09c41144c0b84da08a2604c5c7180f12bc351c6d90db61a8a27fc5b909fd0a8616882a0980b16d41fb840a9807001c00783409803072c0e482bc97ff0ae415e8bfd83922fee137822897f30b5c15c4bd3863a2f4a5fbc3cf063a0eba5fac8090a76200a5f9c9c106d626ea5f8c2c305792fbe038807509412fb616385e897d7178435686db0dd907360e581cd0b5d2fa61e7835897cf16f424f4be58b9e16fc1b04be38b0e163c1358be187b201f25efc3cb17bb05f425045d587660f8a21cc4390ba92f6e2db85d497b301dc0de4bd7813e013a5eac6e30cfd2f4e1e783a697a313142f44bcf896e17a25e6c31717892f2e1e4837b09470c541ad449f894601e424f4bc981420e240274bc787920e0c1ad4bc5878e0e9a5e1c3c907060d625e0c6f70dcd2efe2d885c909ea2ef636b86ab8dd61aaa1f3c3e707de01f25ddc6d517731bdc37a4bb7818604ba5dac5a90b4a14a429185cb84ea07ca200c5b10b950ffe1ff8401002507ee0e7826d03f52ece23685db09120fec225421183e208422e3c5b10b8d) (q (ReplayFast.packedGroup 6 0x4ba72ecaf904062c9a72dc36d16c139665c48375173d395e4878e5586d20dbc5c94e5383fe2c52728cb1504062cd2727c36f06da2ea2726c6f50b8d32ee3128cba9c9707fc5664e4997320ddc5cf49b186ce26c2723c4d70ab213d2722c4db0a0126464c889808ce719cc36f452b9a7e183a293c52b0b46149a721c16514d529c61b48b4693e309040f149e588c204ba4a5c1391c8524d649a8a71026e27c249ac13902662792499c5b90bd1249e189839a924b249449a8923026a24ca492c925124e04dc4a54925827204cc4924e4380a6337e66f80ca9c8338e44cc4e3f8526163a717c2c51c5d38f600e8047065e199c30844fb8aba13ea71dc2c7051a0c1a71cc36d06e62d0a71bc36d06d6272a650c30b19412ace4bc8ab304122ba25d8c1fd03fe263a196c66706592e962de8c1496372e9458c8b0d0a122c6a5d2cbb11746142c5d24bb18a1a143c5d84e3585a2307c719c2e71c63198c37f499183fa2642717c47d024a0562716c5e909060d02584c20716112586102896092ab254c10289549517081c1078a8a9c5708d41494ab585ae0b041814a3988fa17a249cca391272081c5174967956a081c4b34e29840607fc55f4e2783fe2712712c4db0a5137962f28de49c3b0b0c15c4cb7810e05bc09b844700a632dc70e4e2389061072710c3d706b52a5654a82031521387e18b83a69c3b02bc09b81149c37074c0f9467d873a159c34f867c9c330c942d74e1788ba2f4a70ac03b06860d1c20c83949c2702fc0704e11812a013a707c5af1c1b0f4c2a583250751382e36886bf0a89382616085e89c0f15cc2e085fc99170e4c64583969c0b0cac279c4d709e5380e24084cc9c0305ec6d84d838656360a6ffc4db09fd363e28084ff007a363a225c46d0916112a6fec3330676004a65ac00719690ba616882e89b0b10c46c24dfb806e019a6fcc97315e20da45794df795c62bd42a18afe9beb07c457e4df3963e28241168b2a985b170461644fb83ba13ea6f8c5bd0ba137be2df85d09b6736cc2584ded8d22102a6f5c4a10c0528862b58588942b288450a813513a937a650e8135139d379e26b84f49bcb34c41264d599ab2151a636c017008e31b46474de3835a056a6c4cd89081537862b6858a93e704dc4f94ddd84ce3772617c5d70ab615846174ddf8b5e075415e4ddd838e07d26edc6ef059601820e0c1c10c09376605182fd0525375e1de86249bab083c57e4dd3813208e40314dd18146373e0bd807c9b9b028c6e5c17d00f937265a4837316c1371e1eb835e9b8b09942a882289b87282400f8a3c8deb1bd436a4dc1977a171a27cc4d709f136fe2d88c5a9b7b005c0294dbb888e0e6a329c65b0ca536e60b580b1022536de13482929b6b32141f04db38d4a1bb26d8c26f00f936be01e80129b5b070c11782149b570f0c28483529b5305fc05d80e09b2b0f3c6ca4da78132018a6d2c43d17b5368e26a84f4881b0fdc2064da18d661aa26cfc48d0be612c435286fc9b3b11fc2f44d9b88fe10726ccc26f05c1365e1fe841c9b2b0c741ad4d938b6e0d2616585e8867f0cfc00583489b2300f41a44d8f862e0d026c6cc151b17168c2804d898d221bb26c3c46d0961361623d83fd083d360e34686ab09e616542054d8187fa108a6bfc48d096135f605184c902fa2f8a6bdc6d10d7e152218cc5a90a0213fc01e8319068135e61108bf09aef0b142f44d7589ba15426b9c5a10bd135c60d983009adf11f46b54d6d8d1a123435084ae9ad704942314d69866e13fa227c48b089d359e3488d658dbe10026b1c4e109be004a6b0c3fd08c1326e1438c9a9abf0b0c2f44c5f8af601f20d8cc5f05d106860d881a100f9357621884c89ab7035420f4d598d7e1b426abc2210aa5355607d81589aa713742804d5184420ada6a7c28d0b1535362b685fe9a9709c46a4c1c90451316e62d84009a8f17e415c413d832204f234ecc6b0d3a351636c84009a870f2c1f9807c9a83135c2a44d3f877e189269ec09700f934ee00381e29a730c541be835899d3065467480509a6f00dc0304d35807207a210cc0a5043134ce09c80509a6316e40f44d2f89c61542696c48102bd328600e836906a632840234d2b892e01f25dbc45b176d34a621d84ce9a4f014467481969a4b021c01180549a4700dc0314cbd89ce32f2690c4430941347e1e584a69a3b003c05b80b906c2146628c851d0b5d346e24185e886430c8418f85ae9883096c6204d1986360d0217dc2fb0bd1345e1e4835a9a2b0e041af4d138af217f2688cc430c3e014a687c3b70c49340e00b8d029a1b061403e4d0b85f217a2684c01706e633e2683c0471a0b185c34483e49a0704d40294d0189ba13fa67fc56d0aa933f6135829299f3336c023464d80f60fd208cc4430231086625f81bc8007096c31a864d19f2000c10c4cfb80660182679c099006a33ca67cc16d022533de16a807c99eb09a40c48ca499e7090c0314cf183123392677c56f00f933b605980e0998306146604ceb832e014c674c61b0c85339e1ea836099cb09dc5f04ce387aa0d7a670c4dd0aad337e319861c99bb0c541ea835899b7184430d8052990700ec6414cd987920d6266bc3c907e933560a885e899a7026c0a9806099a30c541a04ccf80220d0a666c5b70bd130f63128c3c999704c406d4cc9862a0d82663c03500c1) (ReplayFast.packedGroup 6 0xc9418b8e728a8b3bec009445588aa1c6423a880088ab11cc23b871c83db1bfc161845508d633341cc86bd1e5e151440388090f7e1c64161846b199a177c23a88011e4a16842dc82b710060b3426b81ed17e91516161846b199a177c23984770e3a1c8c39287131e4a16842dc82b70e3e0b3426b840103db1b5c37081ed0cc61514173855f04f2162c123824b07e6331a35ec6ff08aa0e6410982c308d63334381880710121c64161846b199a11d44008f250b72200c6a086bd0db22fd65fa85c68e070b0c2358ccd08e611dc38e87230e4a3c942dc871f1a82351435e445585861bfc22a8f330e06333422b82bb057a16ac14b8f351e6e393c64d807d1e56092a79bcf331e5e0b8279ac07100f20ea4005831700c2093476dc4ff03d11c0e3bf82c308aa1bfc79987031d4a0b7c79a8edb0e0d3cd623c8ee900fa326c1f9824b1a7a133276dc70308aa0b0c775876705863a94166878b1db61e0a78ec52d0b8d1c0e3c487031e4a16e42ec85b50f16316c6b2c5590f091c0e3c182c308aa1bfc7978d651e3a1c0a799c07300f60a1c1d4824b1e63002c0304f2f851a091c125803500c23cae04d858e9e3b1c9438784010daa2ee46bfc2d10be535963b3878b0f1a35940c886a51afd3bc62ac881885d709e41754e0f8abe3072639c7850f0e158470544558dfe0b0c76f85b91e4a3c747078eeb1abe115422b878b1c0e07ec63982a71c0e37d43904c739de209e43c18c730ecd3bc62dc821d04363b9c1d4800f064a3cac77885a71c3a110415382df0bee01f4070858b014a02840864f1d9dbe087478e4f2d87523ca61e383d30b0d3c767948f1d046a14041928e0d07520f1c2c34f2b9bfa13fc282832503c2004a794cf291c8a003c11a8ee707513ca626d850109fe0784793c31700253c9623c8d5e98e706446394ee7878e3b9a791c405025a118a775c2d71dd6180422b8f218b4e2fe278fc3c707513c762c78589078e32a2707c5b70b7a3b1c66685fd055e11547074edf8732084c76f87889e370c741e783a89e3316b470e4edf9af61e1237fc47d024a3b7a0a7c14f0dfd3a9675286009e2f05dc0bd82ba9e2b157c7054f138b72357a788c2a702093c3e2ec84d70ab23c365f584f49c17176426b85591c153c2e2dd8d5e9e1301e41704cb1883a107c18b8cb09e0f0c5c21b841c9e0b16c42d987ac9e0702840274c7398e610026a0c5591a813c0616885f09da3067403e46cd8bb213643668ed09dff0c9477ec31709fd3bee0ea81c90a013be60bf80bb025d3bde26d85bf0a452ca6168876495272c9454984ad1651393e2de8d1297e72fcc7274ef5977217ca774cee91a2520c63f48c1b10613bce01e81e89de316bc15786009ddf14e47264dc99b92267a776c00b03d13bae3008ee98b3617a2773c3d30b1533b6676810c9dcb0a2c12746f58dea1002288c34d0a213b8e0e485029dc30cac6024edf88c6167c6af4edd9a8a197a76dc1911db306c42004ed783c2140a35ac6b50d791e5e2d885b50f2d3b560bb807c9da7175c2e44ed18dae171a767c2710b193b36084838b020935ee2d98d7a8277064409d4ecb809e0412764c2710b113b1e2de86009d8b02d406d4ec39166247c25689189837158460d4ec1859a0c0a6bdc5d90ab2135c6bd4ebf8bae316a732c8b1095a246a693c2a711f919f61df867c99d7020c6934c4182da310254ac08319d52a2e5458a949beb14d46fa4d2b830634aa68ec3d71a3939261ed8e489cb3008473249b186de26c272ace551cb138162ac8e049d7b021c0294dd184d23742699c01f1a65113e236844e9a13021c68446c981221b22638c01718e13ac623e8eb09d3f11ec74f4ebb83a207da745c3b31d153a1e0c18e869d07060c73b4e6981323a0a708c01f1cd113e62ac84f8983f0b4460f469783121a5a206c4730819376e04d8dda843305f410c4c8f8102323a5fcc2c117f1334e0158e10976f060c5db4c0d8066334a2a6c54d18193ae67558eb500c53ade1d583a907fa0c5c2114d6b87560ea41918d6a9d6b00240058eb3845201ec1d44eb1824a1192757c1251d5b118c2d682bc9d5701cc03a822900220ea2754c3d904e201f2753c3d51a713a962d382b69d4710b42644ea18366380a74fc1251d19368e29881dd0aba368a74ec26703f13a6e006800703d13a660e381f69d2f16ac2944ced99da043a58fc3d9031217ec2524a738072036a4f9cb5f16e2150c58f442b87ee10aa4f3c9e713e629ca74ac47f083d3a4e05380a3099d39261b68b8697e739245f94e91857a08d45ff4e4f939239267278e4899cb02546724c7d812a31f2747c1c903cd3a361fe84629d170c341cd4e8985c20b0415e4c0b839e302a014c02906e213bc1974e8787a2117425247018e020774384434989020d22742c221048d3a0e11c803700bd3a0623783f9081539fe2f78e7d97761002675c01f19d539ee0cb8e619cc2192273cc56b0a4d08de11b82929cef11740974e75898217a2739c1e30a0539c62dd85b7088139be09c8ce9810633a2736c4070b5d279e09c813313cd2e2e2d28c148cc30bb425986a50cc12e1e5c3837306ea2e725c3cb8706ee2e2a735c375120939a609c808300a5399e06586330c7132de0138cb699d704e4675494b803e020c4a549b186d626c2732c23100a9398e1308c4a9cc31a241f14e5f858a))) (q (q (ReplayFast.packedGroup 6 0x316a227c6950da91116222878288973b1c7ba84a0888b113c6c483f9058a11143cf87af091a1a9c3a087ab0ab60a940d5844b06021e4416685b50c19112e24185d2888b0fe4365879f058a1c8c3c087890bae16cc26b844508951e7e22785b70f3d1b2e6c4878c8d330a6436c45d38ba616942a3444f87f21e141fc8d89089e377c39186cb08da16cc42986750df21e342458c1e888b11b437386990cea1be42f98c6b1ef21112365c853058a1f34245846d0b661f2426b83fb0c1a3ce43658f79859a044414a82b89bbf113c3c0454781aa10dc20f446589ae151a227cd89024a0b147bb85ad057a11942278d988e27377c36c446588fa049438984649eef11f409282c51ade119c2278f4497d717645f5478f88e611b43c7451383e2144a7bacc1907b23b1a7b9c3d109413dc61fc87849d6f119c06a8eb69b1336243bf8f6f886e2e926c4cf4b07f21e14391878908e61dc419585d907ee36223a8c32b0ee11c8e39187509edb0c841b04f0f8b663c3a70dc2751c353dae27f803d03c53d2e21f8ba487f30b141fc847d199a3d2a7b4c401177617c23cfc47d1c110fe63c18f0708de0fe43bf46d180f20fd21fcc7810f3e16d47a382c507f21b9c19486990da204446354f67869a2e7a7b2c07b04e237aa707c3d909411a8635086f91c1d3d8e1e883aa889b1a642264d6d9ada3012707c48d1c1d3d8621f8bfa9ebf37f427f4f5d8a0213fc7adc03d186330c41a04d99857a366415c4407801a00442034d55820235527acc2811c691e563ca85d918b53d5e239877e9eab01d42534f4b9ea23d2a7a9c6750df217ba79ac2d71e693d4623e8ede9e9f0f441d44f4d8f3e316a7a5cf4b0f151ffe2bc83e90b0d11be23787fe9e973c1c3c18f430f3e1e5c7a38c5a9e930ca46ff4c07980e10027a3c8170f1136b600480110681306e2bc84a090a717646d6483585020b9a419c7ef10ae214c60d884e9063110441a883110652aae5d48aab095a2eb2111cf3f056d075e0eb822300f91e7e2ed85d90f3d3d161e884a69e8711b43c04f4185723cfe14b829900253cf627081d69e6b0ae42d38f349e433c847954f3b85ae0c0279cc5db0dce1a646354f3784ca08a279ac2d718220aec799c2710bfd3cbe15b854d0b5d3cae16b86009e170c5c1d447579046156c3ab4f0789063b7e16289329c6706bc1814e059c6617c2368c4ff1c0a141231fc48f0bdd165629485250a930f5c1ac444f80ee0624608444b88da176437386990da21afc245844f089604442ca85490c1a084c31f4e0b839a078a6d6c5d70bb621121fcc5db07f112be24684ae9af70c9427f4d6b862e0eb26aec03300bd32c621b8bfb854a2f6a396c5d71b7d04ee3c48edf03da0ff423d813b1e0e3cb2394c17519751bb6376883d08e21cb2376c46d08ea1ca236cc2bd17f60ae2353c79b08da1e82351c5a70571194e57b8203133917262d885c88c7f0b3415d413b82763b7a304c5ab056d13e63518400827713e409d456988f6382227cc1ed08f616ec70442eb862e00ec1a1413b83da11ec09d8f0b1ad504f65f4852682771e2c09d81ed07fa11ec2318e9f19623bd209dc13b03da3a7c383413b9e5607b41fe847b08c61c8c2d881110bb20e6465886090dda1b64353863f0f061d9c0c8813d02761e140638e0b1af6108c75b825d06520ec478e82eb09f215a43298dac996335741d48011001610c46584d5d878e3572795c1ed08f63c2a794c72508ea2042792c80d08ea1c7a78ac19105d13bd63c184750e0d3bae23d83fd1bdb00f401c84228fff37b43ff4ee39dc608a26f6c46d10011ac62ae867489e713cc6f686b097d72fac2794ee389c23b8a707c5ef1c1e12ba1fcc3f91b1111be237847310153ba62cd859d0a4507b60f68edf9e520eaa764c3ed1a513ae621f8bda9b6712342f74c5382560b7c23185a50c01178626a8c52896710041668ef50da90bae2af85d70dda1a942f08663096636cc1ed85ed05d61632176c19105d931d663a858e98f731ec2c74eb5891a1832702c5ab17fd36262da8d889acb16b415f4c478a7238123aacc470e9115162de85fc83db07b42a28d651ad61d543bf4d6b8bbe1bfa3aac5450eaa1c1c23e82c51dd235aa3aac54503da1d52759c55f0b0d1d563aa87889acb0b0477547559c0e0e643aa84770b6a1e2c3c285bd1e2a17f23aac7230bb211dc2da86750dae1e1c78e87848a8b1d542a2877f1aca3abe23b87068eab1d543bf4e7387b638662af858a80cf00d40334de38abe09e42c64d6588fa0b1475747558eaa1e226a2c3231c3135067228c738a4e31642c646ff8dfe0ea2391c5590e451d560f68755185f3cb42efc0110016177a37fc07b00ea1bfa40bc55b0e75201e05382928eab151478d81ed07321d542f3845705760af416685a70b56359440b85d90b6a1ebc3a08675185e1be43d488070be12fd61f68586902f16d43c68c731c16201e2af85228eab1e141cc8f1b0b6a1e346398e0b0abe161c2938589078e029c1d48c99064604ac23145458a8a1dfa389ceb91ad60b14092815b00f601e460881ab05c11af6162812508c6167c2f4454583da3ae42a2846b08e611dc38387130f0515160f686bd0a8a3b7a3a8c8170aba1d52391c55b0ea11c4e16281251bc51c0e11482651d911bfe1498ee68d7b00340078eb28a8b3ad42a280110bbf) (ReplayFast.packedGroup 6 0x16ba0aec3c707e9052627081df0a0101667838f9d1e26016426d8d8f1f2237fc7ce8e4503c20d0418a81df0dfa052424082cb054e05741258f870b1e086c0d480a11bce07cc29485a7057211040a3810e82bb0b2c147823518b214a429385a70aea3ccc74840598d423e740a482cb0816093c0f0824b03f6016437e85b91aee11040ae81250566209424f87cb107a2ccc5898aa904063df44e346a189023e742058ebf1f5d102e7ce86a1046a369c0ef81e108160b2c27f84df1ec51a86282840b80b23e7416585b908162f5c0f08f431f6e0d0418a82351b4e0ca4412844110221f8c5f983db0b0a35b4418440b9f3a16e46af848108d63e7419480590b723afc41288090a0216ac2d184df1a3200c41fb844106ba1f8c2058bf30d1a16143508832932b2bbc0ff899482bb05740ad8b9501e2397202cc0591dbd07b6270850080b33f0c240847d1f3a08ac0a481311d7e3f140f68441093e28145ae8b4916d2008c02c830d077a186420086650dae0e6c34d844714fa050454c816918d633aa7b1cf3f0026048474841ed9ec607b27e4c01302423d027e2cf9d1d7e3f0c240822b029204c47e284df062a11045028b530a023ebc5b58bd7133e3f1e1b78c709f8b3e740a482cb0682078412681fb00623f0c2408441133e2b3c0ff8af89ca72b7472989c89f871bf415346db891a1b6a7e0c17b1b313efe02781069f7b10c42654d8581aa36127ddc5b91aed3ee62b585528e9f122c3a74fb7901211cc4084fb59f3e162a069c0d3007d3d360c482b8972b056c079815c97232e442f68b948247048c7a64fb38bbe0ea27cfc07b1f3d3e767ce8ede9f63099413585528da301c43684faf9f0e3eb63af85889f1f13742808fa31f1d1aee03b86ba9f571d7c67e4f9d88fa12041fc8d531f3a3ea663b8fa789ba3e8a7cfc07505251bf62dc82c91e861bf275ec0231d791bf62dc86fd1c113dae2d581cb1ed51bf60d586fc9a77003469d46fd85923e7c14683030f1a0a34166846b1f4a163c1ed8811095f17cc37e86a5095d3e9620086d51772315c2f84f9f87f2137423e8f9f1f3a31dc7d1c03d09fd3e8618b8ee7074d3b4e2d88ed29f3f05241648ead1aa60fe27cec4dd0aa6155c2b785df074d3ab6146824e86470c8c1d34da789ba3ab241ec48f091a20f20a4cda70292017427f85050b56137c270823d17e204840094ddf8b5a16ac6ef4e5d9cba267a0a4c5b9058a3d0c1fc84dd0a0600d40f18c01029217a27cdc27303e93e6613b85829ca339444e44e2d813238b2554caa916fe0b945994f9786ce26ea7c9c47d1f252db659f8b690bda2db27c9c40502463e4c7cacf4f08cd3e4e23e84630246004a413c3fb07ee209a08fc11f08c53e462b58d749c530064023467d8a8619f24c3c98712c638a45574e2d8ebe162a6d3c0371c5a369c7c84bab974638dc5d5499986d60ddc4cc4f919c5a3e0c2c74f8f89ba155c63b85009f1b10c42684f83806e1bba3afc07300ea160a366c5b10d991d763af84890eb9261e7c189869d5b3ab42a94f8b87960fd2716ce2d0486016c16585b91e863e1e7c3858e965b2cb44d58203160d3e2613a81f49f0f0fd41e685889f0b0d0426f85009c5b00dc7164f83841207f44b94e2d859616e428084df1c593e064d18b2b04062bf208dc11b019a06760ce81549eff06740c5498795ca38a44c340b9816e02e42d74f7d8352013a768c1a91da13dee77e8ae5040e261a7bcc183094d3dde23e84609d5b0b2c75642a183e20a827b8c34d16a9213e0f8884e9e9b10142314efd840a083c4b94ebf8596137411085531d5b3afc77e812508fa3ab434bc69705753bf626e82210aa6155c1e98efd074d3d0e24085e89e7311040834f33859604740a4807d04d6092a75fc22109ba155c2a983d304420b2c75b8cf7057604742b8807c99ef0b4c67b4eb78596016c145824a9d3f0f541ca4e7d824a119a6f3c07300e20b820d0c4c909a2125c0d04ddf864e3cfa6c4c3f91aef12046bb4c5b84d20b82610c2d105cd200e21d8c548f9310f460a47ab887a330a3c7c37710c91b9e2408ccc889b1134373414f85a2053c7804759858a0b7c08e82b88e8b0cac3f1473d85ba15ec2ff46cb892e180a2e9c43d1749111616e8f33056d0fe67b887590f1211141fc86cb058a1cf47a185d28e7b200c39e45d387f21f24365444587f21b2c2ec878f08890fe62e983f90b5a04947bb8d6f093611f475b45d38ba61e0a353c5b30f55192634486488ba71a9c36585b30ba61d142ae846d0bb6316a2e9c6a70ba61b2a401c48308da1224200869d0dbe04443528c208ba7156423685db0ba51eae2ae8ebe8ec7120c70447139cfa17ca353c3f90d961a9c39e8f430f911a9e09282c5057216ec1fe8e9f1eee17e4389460d8ab21832222c5b10ab2316a1fcc6a7088a0fe44064445888a1a9c1fc880308e61eac3b185d91b111eae22283f90d4e200c23987aa9b1316c43918c5a8f571eac2d885d90ab6316a222c6a707f211143d64bbd98ca0f7a3e6c09307c11f262ae85b31e991e9e2b98e070b121e9667a85868f3f199430c47598eb21e9439f87958ab2077429d860c8d4f1a9c3c14759888a1e9a353c3f90e461a9c36584730f1217642e946cb888a1e2a353c44510121b2c7ab86a68d9715742ac87588d4f16cc3ca460d8b8e2ef46f345d38b66)) (q (ReplayFast.packedGroup 6 0x45a49ecb890cf70dc45cc411796860dc45a840039e9a2fcc00189b906e226bc08b863b887a127a08bcf4d0b1e161c63a856f0ad637344ac8443038a045c4bc8ddd20e225942048419094e24f40b08187030600944a1894f016204cc7338114838b161c2b7858f085e125464d863b1c1a24ba08bcf4d0b1e161c63a856f137237344ac8117199a3de40e2463b9f1e0cfa0e2c541129e19ec706854f130a07144978419094e24f40c480af026618ec4d2492f9b1e0cfa33dc467094e16942d480710ba2155c1528236822f150420b84b50c6226dc1d9849f088611f4229833f129e354c0b1803d18a20d044978309026a0e7c33d81168007161c63a858f0ad616dc5c38377000617a420b9071161118c622890068007161c2b78c750b1e37341bb8aa3170e3d342a085e7087a27c420484190826129c24f8a3f030e06240c1801914be2dd42338a83015a153c0998b210196000c31849f1867e354c01e8dad0b1e27c46a950719bba354c0fa8b9b801200441a249c393860dbc5cd4fe389b615cc70385c11fc6148a837c37b09fd41b624081ad10052866162815a93cf279c50c4c55885a315260fc42d1d29289e5138c1e9fc737fc7f18586945f081c1078a2e9bd307cc2924a698b4e16ac2914a1d86de2e1a508cde9142127a64f48a69026e2872835ce750b1d41a62d382be955b081c107820d1559419e69a815493d7020463649d7826e27aa49ac93513ad41961538e30a0c70b0c1254e978b4e3a5a830c47908cd25865d281031be1257e4b0895ea0bf04d40cb505d85820aea623c539188d1c9e23a84730e4d416e1619059043a088a82cc013025a3d0282bc4dd001e088414c8d5719c22fc41e9812d074d3b5e19e8ed6a0ab08841618e8520a70934828c09900c1413e23a8674a09b21c448c836d1221412e3a88784a093071c79d5047995e042a822c45d17b90cb61968610a0870f441ec8550a0830a9c480473f8f42077439f503f8486079281ec5b9005e07a40e481e50bca334c5eb824aa077353c1fc50398366132a81bc08d1e6540d62db877a97d715645f550338b761dfa375c5b90b761baa818c07907962f8a817c5e31af940b655d85869afb0fb461b8d7d18a940ae1f8858ea05315dc2c4502799a6041a812c5e320470fbc0db84d09eeb19dc1cd4f4d8ada3cbe2c390190b113c867f88e9d0b1131ae0be81771e41306616b8f751d8e30641608c6a9b4f0ad45db8f2e98d7369c6354d6d80b6093a667c5bb0596346a576c21d17e12b0e0048cce95770f646b6499183063d324b6cabb132225b255dcabb040607fc5614abb957608245764199895a0662810c08b04a601ba80fc01100120b14111501d8b76406e23d85e8a033151467a8c18a02f122c2f75013886210926e0c5e7049520c60158830988f37046234fb980761072609cc0507ee304a536c4e31f7127868098a6d13c1405624184229a5f15ac6975013827227824efc1390266277a808c3c906bd38c655f8ad3165607f457e4abf957e082c1008ae4957f2afc1028aae94df31ec3004a279c620ba2509c5b508ee19d24f7c42f1829278e4f18137026627ba4f1c9e3027229ba4ebca1313ad27b64f689d0943f336450dc00b009d28664ec8a1b026a289a509ca25026a28624f6ca13026a287a4f0c9ed02662782536c13714d91eb60ee87aca01f00bc705500d840627fa00dc01b008d402e00b805094871374521500981620452521cfb119492906521836d1481401e1e88e1ea00b05940ca5003888604ba800c25f0c49318e1bd8c629fff0c4c1dd83529ffb005c0234ffb878e3c2a7c6c47f1f193fe60038ff89f2f00f400983351f2d3fe600783429db700bc76d426d839e09b40f94ff7879e0c741b04ff5814e0e0c0274ff388f2124c2314ff184ea07e26c3c4891b0d3fbe1d983e09f2f00f40f546bf89c6149227acee70ade154226bc4d70d5e1afc7cb84f499030b1c6404fed807a3c9a7c2cf85080102ee7a080bb00253fae2238a769fd3143c2858b569fcf074c0fb4fe5803202bc09980890a3f045428f80469fc70dec66e42f185e217a27f0c38d01423f7e25d8f8a9fbb026c1e3806100160e9a7edc4dd0aa53f662b685889faf15b42a94fd588f63a3228bc1f10a2d3f4e2718d569a8f169c2d281251ade0b146a34b03960614345c04fd18b4e169423185e705713f3e0928fcd858a0ae26adc4831ab53f2e2a783a89f8b357c1fc4bc187ee10a20cac089032a2f040234fc386d22e3a7dbc43515f13e762138afa9b43368428a4f9788ca076410982469aeb15b46ba4f91851a16227c2c6d71efb1a346024d5185863542304cd57044218227b1c3371bfd3cee2908f889cfb11f473e45478906151a232c55908c933960c48ce49d0b0b0c7424e59810a3962699c0831a65048e23e81229b2f11ec6cb4f3386e6007402346b18b661ac2142c28b050a01f23d3c7a718593b9601d83409dbf12642664e5d814a193a222c5ff04e2111415d80c1025d39562188e94836306c42e34c5f8af2317a6d3c2ff1adb09ac6e64c7b85b60b6403e41bb83760c0a635c2c11e7512c60c8847509612e5663d85869693016c7724b339caa26cc7cb89c890ab21542448844955315dc2c648338b4a169c0624831812a018a37ec4df066a13fa350cf850a09147e31b86108817059c67441a98a3e) (ReplayFast.packedGroup 6 0x3fbc46143bf8486231411c8913050e19c434486c911920f441df887311950efe221845d077e2292439c3a717a60eac0088309118229b40fa83b506a619f628688b4877f058c2dd80471fca183c44786350066036c0988115118e02c4072889a82b708ac1468287042e14ac00e89130bc617942dd83bf110e21e41b982351402011c30b86890d92222433e83d91fde22141d3844308ba21d40ad81631fca29cc439467d8dc622321dfc91304561bac00e867d077e231233ec01d0b76011c6388611026204e430d8a731a4a2252295c01d115222bc630837310ee0efe6378d24842f16142ce859b042e149429183bf0702316446343bf87920d640088c5c842f1bac2c285b90b3a16dc143852b1bba07d40fd88cb119a00440df88b70aa6085c68b88c10a1219f210bc585119a097411583e91e3e326c46181610a860efc10b452b8dd61614143828d1612318411a8a010a56345c517887b8b7216dc46d867d8ff214ec3f9452b8b0a16743758b21161208d42a9828d050e3184500822b07d20ea464d81610a56242c490888b122a238400e83bf1cc514ae295820711c514ae295820711b2233c46e825d061a19f2295c50b10f6233c46e8ffd04ba14aa590c5850b7216742cd85bb050e0cfc1bd852315aa07d47798b099196081c45a4ad58b7216ec0048cac922716dc14682a712260a1c00685b91d3607cc45d81ff11a92ab66da804695170f5c2c34a638b6e349a489c28f000e298c027828d0b3a166c2db8913151614a41c28d269517003462e49f982062472489c287051a0a3c53189130b0e003c4fc8a8387ae0d824fcc287051a0a3c53189131506040c07680f913f22a1647f889f084e23e2541c287051a0a3c0038a631226013c2dc85bb196a0e3a489c007009e00342ce859b0b0a0e0c1c6852303ea16e474d88c7150628ba46dc8db0a16143448948db91c6142446d4a838402237a531c28d14bd29861c0886c94bf16dc1538866947f037c06249f98b42167c5f18187030603124dbcc6507c11bae14689b713f21bac51f4a4d83f637741264a3f8b6e0a9c51788f911ee23ec1b78bc910cd1bae4fc83630b3a166c2db8287051a28fc2c282a711ee1bac5e580091bd128fe4fc89b706c616e42dd833f120d27e614689f906ea28ba4fcc28d145e16dc1468367054e23e44fc8866945f16dc8204a018022002c6f249f986c626dc1478a1f122e040c47d49b7936e0dc41b9891d10e2040c48049f1806e1baa4dbc3630b7216ec19f890b06ee21a4484810311ed198623a8660930b16fc35fc56b0d7d25c64b18ad312db2bf40ff89a292c725b4103820112c525b6557820d12e5257e74e826d14d925565f88181056d254e0d284ce92a31314369492d92a2254c49682051255254e103820f13f12546500900d126125267bd8f80846f3d342db8003046e2f3c4a74939951625544ae49379ed607923fdc201040e25ba3fbc7b90f772a1410389508f7308341008952846f000c11b8c151e9a12ec4a746f992721be44a08203146d1be65178205126d0be64b687f70f7508de0018f4d0b4e168c4a789651a8606240c182bf00063d344a784bb17b6168c4b283f30df20be411b46f98df216fc0fd80031e9a253c2d189651a8606240c384bb097e0fcc08384490f72293456a829f156d1ee60018f4d129e12ec2d189651a86061c37c84bf020e2f246808183204e05542f385b71abe279c38046f98bce16dc6af87b900063d344a784bb17b60a942c4854f0abe16fc0fd8ce301ee3e3c19f81e516661be23dcc0031e9a1fec3dc89488ff70f2c60a89ef0da226123dcc0031e9a253c2178f4d0006253c2d189651a8612542df85a50bce16dc20e8bcd0aa2155c2af85851c12179c2db8d5f0f711fde4b6820b041a08044b847bb955a257a3dcc5e7083a107c01d81fb179a2f2463b8f8f0df225b43dc853d0f511ee629b896c8df31ee437c87fb136e1fda3dcc7bb0f7226de298896c8df33c0437c86ab0ef21ddc6d1873892cb3ec42b88588929f0f2c36884a6929316dc2f4901d08fe2f9a4a2c991094d0716233854f057d000e0018770822f250c2c740038b1e253c4a185870b1e15ac6718003022e10dc2c3856b19c6000c0e28189128a25941b7836b134e163c63a894f20e20a7c4bd41c598ea161c2b7858f0ad6338c0018117129e01f47a681c4928b27c42c3856b19c6000c4a4836f06d625124a4c9f10b0e15ac6718003136e0db44a449f18b1e161c2b58ce30006045c4a7856f18ea3d340c381c500f925962c3856f0b1e15ac6718003022e253c4db836d1e9a27c44d58cf1031225924f8c5870ad6338c00189b706da31d414f81f9130126de2c3856b136e2f8c678818716fa298c14f8f21162126de2c785870ad6338c00181170ade253c7a6807112cb0a3c4b241c599560714253494f8b0e15ac6718003129e26c44da8b8f06d227124dac36d06ca26d24a7c58f0b0e15ac6718003022e040c4a78b6506ca2d324a7c36706d62d1a08bcbf3013e013c018811706ce0dac5c6411797520d945c940038006161c2b7858f022e2fcc4df8b871e9a253c64d8965930a259401e8d53067d261621784a692cb0cfc6188d52929f000c2c3856b18ea061c0c48a6103f22c3c14f8b78822f000c5cf810316ad000e2c78003022e250e04f893d8062013a08bc93d0206)))) (q (q (ReplayFast.packedGroup 6 0x59c7264bc78586093a5dfd02d0b1d2e3e26386d2970f09b40fc8273056d2d0e0f88531160d2c860e98f88963f303c45b4b1183ca31e40f44b09997a155a56cc38b067d2af60088594943306242fd8abd14320f6409284a895ab05940cb4abd88fa120458f4ab986420d62452c23511492a161de8dba94c732a47cc82b694bf0b1c80e4a1b816a04ba37bc0330ded2856190835c94030f4c70f4857907a215a4c1c495023d25ee0118083026a344408a4967893e062461645438442150a3fdcfa71aa51eee3dd8b1d15c207fc4e647bb8ff6260c1068abc8f7328043dc87bb12d612b44b3496b9572081c4b547b98f720834100897f095a25ea500ca0115122b7c2568ad89403280450a81ff152212b458c4a1592ba12b44e54a019c4e2c424f0c56b1fa5276e146858e93b315c467745938b262efa4eac2cb02b1274e0db8d2893a3397c15b49cf87a2372a41cc48d107125560c18f7292470b246b84921851a0bfa48ac3bf06e626ea489c5a31ad1240e1658121057a08f40aa48e5858a239247cc2271bfa3402472cd6f1cfa26447a248e38a76213246ec189094d2366110855680bf026c02f48cf858a16ec68d48c3876e05d431248bd84ee373a44fc08f113d22de1648302915b02446874891806e3c9a43fc4bd1121147e456851f10fd22b64e988ad13b522c61328e2a915b147c4918207041a22b44e848af83a607d2456cc59139d22960178c7690eb028443a489f84ae18a244dc3d304d6211244bc3b506ca325a44ac4dd0a05224e0b48dd68c9f029c327487f90fe276a448c3d12089223e1e8845d074d22361e584bb094122262fd8caa910f01d41ac451b9c3a08a20d4c51b035122162fe85a30aa1218e0b488628c9f09ac32743af870a2fa208cc54f02320eba441c183057d22061c08be890ff083c491487d830a038243dc0a3195d21de1d9830d073921d61c18a1b178d21ce172819a90c70edc6434845813e01f23bbc16704aa1892378c25b0c511bae1e685fb0976129a31ec31b1b5d18ae6908e8a8a870b0c126452381260f92290c37f1279147e4ec810313a9118e22e8bf687c301f462f862b1a250efe1df89b306da2e321dfc36506d2270212cc9e11429090e107820915b908561618954823f11f408f4025810e0ecc4db805080030004012821510c6090c080886c848700044338215804a085407e81031161085601288ab01fe23f2012c001051a297c01280f914c50096146800114be16dc153822b1122009443f8d330c3a19bc10a858517921bac517890311ee147c1c188f9042f0c2c6d54215851a16dc15388910456009443f800114be23ec10a889f01da298a10acd330c461a2409c801f010616dc15385bb02ca33ac2558a6308820e141b188f903870ed41f04025851a16dc15388910002297c14782390486334c01588e51176070c0128a6301da0e341c2838b113e085447d88f911ee059405688f501220ed4185825b187d0856081804f070a161c6788a8482b703dc44b414b9786002c7fa413f87ae3cec290801106c1000600085b7051a0a9c106890080031bac0ad808d027e000414382150296220c79986170d120f841d883b71b9a22220a5c13f10e6052a10ac15b04560234636415b8dd604fc0a58235140200042ce815b110e16142a982151e3e221210ac585111a08d42ce8553111621f42cd82870a86085465385231bba21ec1f48c9a842b22342f1859b0b3e05dc0bd817d10ea118c2ff8881111217b4223884482b708ac4f5414b827e08ac43c80810dd631b209fc243042a0efc09f836306e627c445f413f877e08540ad824300020a1c10b8131027e052c452888f003202bc1ed858707ae011c69e860f02c21bc210bc3bf042a056c1218239116e000448985bb050e19b444780190c7a002401b88bf042e0f5c55d8f3b1a7a232445a804702c20edc12c8c3a842f22dc2ce8553119a3c6c1dc88c3061a085a31ec28f00c10efe10a83db02b6090c0008041051e23041b6863d11960efc1c8851e8cdb00cc06d451f8b7240d429d8776877f0db412183bf118634dc098813f02962aec452888f119202bc00c844702de147a31ecc1d04290efe01b85b90b760efa10bcfef0a861a0433b839c842b090c11c88b7050e08ac462858516421bac466825d042a08e42d085e5042d056e1218239116e00042d085e5051e0a1c115806b011a2314375815b042a085e4aa8ca6842b22fc2c288cd119616742cd88c10a460c2c6d58b090cda07d462781bf0429056e2dc85bb006e018419f83e91da10006143828d0002022404088a918c221da000c6eb02b6085c2dc85bb050e0a3400088c5120e318411a803d14020d1a000c15b122616ec11580010c7a21cc456888318e204c409c8a73112521ce11a8a010b7216ec338c03d068d18f62dd88a9117e21e463881310272223c295c03b01b500060ad85b90b76090c45f803700020efe18b83468003056c12188bf006e08e445b88a91226178c2dc85bb0b3e0a1c46183b30a56011c0008019111e036c0a18131114a119c620833f15aa0d1c0b188bd10060c541df863d0c5e045412e8447119a2c7c46443bf918219c41df452b8c1e185c33586890d9223244638ea715aa23041dfcc8d1196141c28681f51169056e10b8287051a08ac00e852b02b6090c4628373008e184c30b8683077e) (q (ReplayFast.packedGroup 6 0x11d439f509d8a761caa84dc53b106d20ee247883aa133326c2c7509787d20fc403e4ed18ad6161a054ced100fa326c05450958aea161a841c53b105d0fbe1f6843b07de161c4a990828faf14ec3eb5093896e161a848c3150a91423e253818308cd42361e585869493091c524824aa117000435d50898982161a7dccfb9083d421e74983f30b1d122e236848b180d42166138422a10715dc03e43578aea0d5c2935081831201f227cc46d09f10f9e23c84d1099612541f3507f8b521492750c49108c23a841d083a31e3d217e2eb85d910bd378e2468e7e8c130b0c30447dd9e02378c61042439392394c1218c5d16691c5638a87dca0fb33dc1115075886211fc26544d78ab2135a839c48f0fd5289e2458a26a07709b409e4bdd85ae35347958a3917ba060c6408de4a017092c0e68a489fe715b46a686510b4e168c83982b89c670b0463647f38a6a1fca35cc56d0b0d1aa635486b908c9355680585fc97b301cc5ec41bb893232940dd8c5e994b0a4465246cb85220a240d38c5f0d9601f267fc5850c05248e16b88b71c66248c0cf8d47195b317c2ff492385ae22dc719819f18be28e46f586030b460f2c27a903a83430b5c16081b30902248c1818291051206846aa811d194b303c62f86ca94730b5c51c8f2a983717fc2d38fe4834332b40d084991949068624081a080cb02640324bf18ada355c11085ab0b4633fc5f889550bf928e660d85fe89f3122427c471588ee1c522a5c56d092641d42a586510b4a3f5c1598ff2910b15b42c38fd9110a154467a85a31a99271616189c48feb0c6423047e9858a28e23a2c7e90e8a1fd22a5c479092616a42d184610a9641d283dcc2309620b342438650a0f313747eb5077886e30527e9c5d90f1115f62be8fd2a0eb124c2fe507392aa154260cc2a5183141c66078fd895b7029c64c4ad187b6301a4e3cadb138e07fc5894a6796320a7c5334a87950e2b442568acc9d2b0d240314d8188a63a92548c4790bd12a2623d8d8093df27bc21785a51d291fde3fb8a8912ba07fc548505f927204e449650458162110c08a504182b2376c0aa50398596091a7e1c55f1775359e6b3847718093a8e0b481969ae711fc7514c5588fe13225bfc20912f929765bf8a5c973b11fc62a49c59ae635e242cc2b50b5d1fe64e288590a7a1fe24e2c5370a621fd24dac9b5138a3f0c5ce4e1b8b56169c2d685291c3629a2724c399176526d672489b5137d28462dd80b9082a309a4f4c4e1038e14024eeca1113d204e409989dc94ff178c2644887941204e454e437f862a0dfc443467b86ce19ea22ccb93173e0d945d4432388b20f441914805895a2012503ca9b140e04d453f503585860ada76dc1c71db607da632c3b307be319402a502d88fe10925bfcb7f084e2dda813cead08414036202840300253b6e80681c7005e07a426d8eda8cab0b9432a502587720f92806cbc9038e31640f982750b19402e30084cb190e1322721c8d907a6355a524c03503d1291e523816302d62922523ce43148d139e273821f0aa5401e1618ffd8442092a4e8c9d1057d3f2e1e98fca9feb04b420280c4900b0ecc0488893193d1f7e3ef880506562052426c48f10993f9616b8fc985820ada5ddc40117763c027e2c13b1ac12b26564820115e11d260ee8748819b03340aa4fa780620d1a7c9cb711fd22bf27c0c80908ee1c927bdc5ff157618027bcc2530c513c9e79381491bf93dce1108fda9ecb169c2d585249ebf157439d4f4d9c8a09042c74d7d8bce10ec6be4beb8b662faa7a2c09d08911cce29d87329e7713642894f35854e04225e3ce5f178d3c9e79384fe9e67003c00580da9e4f358c0f0850494af05247af4a4b980614aa277ca5b149613bc52b4ef38f421c240c8876884b7097c12d8ae2908f07ec0fa82751fb5113e05e887c88530fec24485c7089e10a241ec83d108d3ab606780d70025373e0b18dce992f11ec64b4c87814a321a73ec1631fc91bae0c486ea936b0dac4da4e33859238ca3e6c3b90f9938ae0068e2a96930b245a44e2780ee389a50ac2031ba9249e1dd89268fdb0e043f649d38b3a28521f7c3ef13a5399e0408ffc82af0a340ab4e63887640926b0c47b1ac1397e04d8d36888b0b7422241d7852e075a720c2c51f9113ce2ac84f29c57001c7c94e2785b23d926f4c2c71d5937961608f3498a7127462946bd88fa1af23f6c3c9171d1fae3f6848d0fd537761608f409b8307940f481c91b81375e04b8d3692ab11744aa4c278072309a6e7c08320bd372e116900a9b7700dc18b834285df0bbc2f4462d84e2153c6a4421786ce085a2f6c1750bda18b248ac3e90aea0d5c6a043bf877e24545c44daf9c822d4250ac5a30b562852139c27303f12c46588824e8cc306443304d9d88fa3f122a3c4371716151a28bc5370a2d35c62468cea9adf14f41a684d503e214526adc1f51bba07b2693c5890b0e3164692cc630a4d3486148902a9a37126c6894d11851a2c447564d0f8b7e3bdc7128e4504ea30e2054c04d00b602a2677c39719920e52675c191144d145e1a68516996b10c46ad4cad890240e264bcd971ff63582646c4d50a25321e1e688bc98df180c2c2830298db16ec6ce4c4f8a6e07c45874b9987b22e5248ac91517312486163892098633e6c0fd82b68007000c5ca4bf789a22f240834bcf82d2) (ReplayFast.packedGroup 6 0x12ce0dd819d029214fc05d8f2707d2171415381a903ee16241438c9b096613ae630811a896714145e48970835305242dc84db1bfe39148378bc91c362ed46938585035225220cec53f07d20fc405d81bb033a0fbe0d58cf71901067640a853f07d206ec0ce8c9b0b0a0fbc62c8f6505d90fbe0dd85c5054e14fc33a83810706267c1068ace833b14fc1f883e9037602ec2c4857700fa0fbc165811d180229240f4823d007206721f7c5c5054e06ec05d82cb048e09b455f418587de36fa05dc1bb0a7e02ec038807507e2426205dc53f037613b4793800700c2061403d84eb03f201e43ff83e913b60b841d885c5054e02ec2558be3087628145b08af916d22cfc043825f0e5102ee0c285f309da12cc0dd853f0ffe0fa44ed85c5215e0a9c793800f000e01ec03c82e1017608d411140bb9e4e003c00381490a0a416c7a080bb14363b322f9c53f030a0fa42c744ed8a7e061440a84eb87d24252216c12b21550fbe276881a830b06ec29f818514d20fbc21684ea8be30b7c09344eb8a7e06ec53584b3858606ea1f7c3ef030910b61f68499034a34a21f7c7a710290bb664d8235042906160dd853f030a3c9c17683ef085a10043708663024e0b347cc84b30e6a42f4611876e896712cc2c441278586003c00382231e82086c093807c896714fc0dd84010daa2ee436b868d1e4e003c0038f3f0586326c25981270a0a11547a08329180a0b342f9882887df14fc0dd818505da39142758c3717ea35f41f78c9b046a060c34b44eb830a39146ff83290a7e06ec793800f000e01842e282ed054e11541618f3f0966092c136821b219a01f406f81271c3a22f485d44b38586326c0938e9088e711cc3cc42ed9e4e003c00382c7051a3e44030824b195240a467b81271bb9061640a81bb0a7e17145cc82a7030a0fb461b8bf5087640bc1f78c9b02fa061c79a810d1e66012c7d380db1a3a0e3a0c2c1bb0586061464d807d0436331a0c2c85f173212cc29f81bb0b8a100436a8bb9054e0614176855f0be217bc16684871b6604ec31f8c5d21350bb633a858d05da0e0c593820f133d12ce20086d70e66420c5098d6709d61eba176c675070216320c2c53f03760b0c5cc85c5054e307c33a8b9d06aa0bb484e88e30fae06040c2817b14fa043454c81350096018450242ed84f2100437086630b8a0a9c17684b30faf1f5c0c18b6c983f06ec13c84010daa2ee42af8c1f11c617c42f7848f059a121c84d813b18bb04ac78c8468983f100437086631bc60bb25cec1bb0a7e19d41c085868faf2e747b28e1c85db1ccc17687d6973b09b462e800904452e660dd82c31f4a1e32535cf271266003c1d48a6b090929a664d881d98be1622393c5a11c3519d6534852704da0852216c3ed172906ee0dd90c70a7e10b440b8814885b14fc8638675037610b485c90a2885b0fb46b9842d173a1ffc6778499013a03c462f807d183e16342d282691ef506ee29f86750e4e06ec3ff83ed218e36220ddc53f0cea06ec393c72717322072850c29905be049c15f4a6b880a1274094846893db24d428689d793da277c4eb8a6a8e4f14fc393906d07f21c9e39390c70a7e19d43ff81bb07da362621d8cef0b1e31d435d884483770fb46be81b91a522fd42fd81ba8e4f431c39190a11fa614ec3934817890635a419b88170b5242fc6b14839891e20e25ccc5b91b1119d65cc85b91b1219d25ccd0c7102919d629f90c70cea0fb42c78bf51f560fb40dc8d2917322fd233ad0a30a7e207419b85051ad2138486390d308d619d2869c81703c5428e86390a30ce91a6609686989feb0a647fa481da18e115433ac5350cea2072868cbc90a09428629d90a09eaf3d5c3c150cf86aa0e3a83fc5271e3641fa863d0c70a7e41b4867507f88c2169483f50cf87f2431a866c4db0a4e41bc2c645ed878a17b2865c5770a4d41f6160907ca19310d46cb50c78a7e43147b190c71d5f3abc3bf50c78cea1e22862c53b0f093f4e7e98dbe90bf14ec42f4e5d8da2397233ac5b1080219d436b4923851a248a663ccc7048d430e04b824a936326c47c34fbd9c6a1df23f0c47f1c111d363a6855b0fc1287623f8d5e937311fc2dd8bec9363026c12549af943a26c44d78371137126664cc899d06de2d4251fc1771f791cbe0938a3e88ef34ec09744739f0a11dc239872e9a4b34942c3453f8a7e1dc27d2cf9113b642c414685771f4a0c0c0d18e5c882716e427e8412a1830b2c4994ce79506339c2fe50b7806a00e40af4e2589b6389418a85948e6b14d439a50859d5a395217dc2fb0999205e003833d216e1bf42dc84ff0b52168c84246758bb2205c33a4bc7978e141285fc0d120293b3e11482651d9d42f629a8850a1730cdc21a90b8a1773b3406384010dae1a34208877e905314d44144413882616ba615c6d11855331e663824a9f4b0b341798fa4a1731bf427f85a909c2409a85bc5050a0242d619e8d629ed716ac7b58500a167122442850b19c763e444ed8c87124142be03a8079037942b62ac881ca157403423441e78022002c0f350a9879a16141f88ed50605429629d90a4a14f06e440148158a762052426c53310b520de4268836a14b14d442d48158a6a2052851c53b1e49428629a88488fe714ec29f87f29e070424086802d1e0540a6607902900f93d560388f549a230b1c688509f8e02))) (q (q (ReplayFast.packedGroup 6 0xfbe5fe83ee8d531aa47234a41842a04ba2c0cc7d17ca1cca2bfc5810afe01f2512c1f10a6236846d14a2380e60a1c1378cc690af077442b4a17814e0fd210cc219177d284e1a68c4e940b038408349e38202040c41b49dd87fe39524cbce9f19dd0f9e21d899707cd1d1640487448ceb07d47cd867493af2f142c349c38bea3582272c5530aaa13941d349c1a0aa00cc2a1431b863639b24dac9d90aa50f9e03e81a507cd26ce7788822935729044a041d59356075436c89af143526ae15e89ab143526be03b82291355260e4c1807c935b0adc17089ab856e060415e499f9b2a128c2a849999b8e40442c34533901214cc3ef49978876179c811496d97020d9c5bb4403824a11f420183a508cd25a603d8f08926b2e145bd836f13592146285850916010c9e2d285a3064d210e2eb8f528cf7210c428467393860ddc71b89bc86f30de433985c688b3116433d8b8d06d62e22492c9ab16fa0db45bc482da0a6091a404c809105a0cac40c480986562022481cf2d08d1202e23a880a90af16cc786483f98d220fa421c8390912210a428c83910a120f642b84891079238e2518bf2917b0cac40047f98ff22492456caa706da2a9242fcbf319a21f5a41bd05f0df1147e49a892506d2278c28f8837026a285a41bca2306d228923ebc7d7106e0dc41b989c8906f27041ba8ba8905315ac697903b14d9205663d8c6e8ff327740ff89d68fd71fac4b947f38fe6142c2868b588fe72bcc2848afe8fe32d4c72d899e8fd72bcc1b68af68faf2e4c5c6837713651e863d08bb112d2080c56047a195d62dfc55b47998bee170a1dfc33f077d1dde16c83e08edf41cc3f584890fe11cd6044819a8e6726bc4da472f93321cba38dcdaf0e3629c44ce472f93462d941b68b568e3b338c6e385448d671acc345471b9c720d944cb46cd96b22bfc2868b708c7f0ff431f831708cd11c6238871c8ceb09d42ff4297852e1e22306ccd3049d144e66989728963156c2e4447389b2158428940a9a12e02a222acc9b1ada01f21f7cd4b0c050a762408932852f0fbc2588297004a11cc2e2829d054e1b3214ec77f1d5e171c36b868d08aa0a72239c3ef1f760a5a22acf4918090fbe1f784b1004a17642e284550c1a11cc220871a8c1b00943064473852e0fbc2588767004a17140a482a716d619d43978dff1fc60ca41c3837d08e63f0c639472f8b8a0a9c0fb8df50f0d19d67228ad30a0a07dc1c5896c87df12c414b80250b8a0fbc02c8fe3053b171c36a86950dba1adc3bf8771053a1e1a1f7c29709623d5c33a80250b8e1b7c35286d70d1a17642e48f470f061dfc3c0840d180a3c9c6c380c7065206341f785048ceb176433a869788fa24ca33ac025059618367a385c8896312c421880250b8a1c6a258c767004a171c36f86a50c1a1c1c3c184b1090e12247e287808c1b3c1c14bc60d004a0a5c3c28eaf0ce90a5e3c286970c1a41b414b87708d2f1e1430680250bb215647ab85c88c1b171415380250d2e1cbc01285c70dae17642d883f90c1a1c8c3d0904f0e1118362ec85590c1a427c2e4472f8b7628743c28025199e3bd433ac5d90ce91ca635d8f9f182e2114676471b854e2daa366c43b16d51a5e2188b6a8be317642f846758ab2172231fc3fd1f2a3f5206cc5d90b91034606c80d11ac517ce0f8876a8857077439b429d87ee1364366834d0a2a0a7421545f18ab6413a214c34d0851035e06b871a8bbb0a6439745938fe61fe2049c093204914fe0408dca833302440cc44ed80ea40c2275c00f1c5512ce1598da688df17646ac444580ee111220ac2671ab50fbe14c890286af17742c94355811e1dda16ec169115906660b48198852f311c3bf41d18e0e11c43c041bb972e2e8c1b489ca833b16bc18d84151dc9061616f82dd00f9035e236871c807f33d42fe40258a7e009485c803f1029034e19b8504807f0094467803f004a06ec29f8f6301a6035c62c835705da0a5c0c281e881af06ec069828f058600fc01285bb0a7e035c2ba85e919360674030824d043a10d40e8841b219e3ab20e8c43507fe108419881a99e7e1cbc009419d8a7e009401f8185867210d4025839681af00fc2c340d38b1e00fe29f83e907e200940dd80d3119e00fa069d02919ee068c640403f837614fc1f480250b8a0a9c06982870b0a326c33a81d106aa0e0463183831eca08541768239043a00fc1ff9026807f035c01f40d385860fa41f88f63198e086c10e818503d200bc01c80d2830b0fc41f4824f0dee31f4069c435208e043a05dc48d106d009605d81bb0a7e06744ed80d31e4e0524003800f004a01ec03c87ff05c23902012c0bb0a7e06ec0698f27004a067414c8b950eb24262069c815004b06ec0ce89db017614fc0128f27122a39142c7828709d6326a012c1a90aea06ec1f78c9b0aee06744ed80bb059604740128c61046a300478b9066804b06ec0ce89db0f4e171405d83ef000235dc29f81a90aea326c6ce849f075611bc08e855f10be0a9c01282cd1ba23da44718185150d0096165813104560d8c7e682bb1c3608e41aa8f3f002a034c5ae8b61004a2812069c37d070a034a0e8c26d03e6074410a43ef833a163a0d4c587033b02ec0dd853f07e20fa41f7853f037606742e282a7035212cc29f81bb1e4e0fa41f884ed0be229a2276c53f07d20fc40dd8f99024d) (ReplayFast.packedGroup 6 0x101c0e6480b90360b443e240bb817620fa190c32119cd1f7654f836f12ad1f6e1bb836b13491f662c290188fa725ac56f89cb03fe2c623e7cfc11c391e564b58b828f232c144d4820717051d8e5c584208e0f26bc09786d88c9b01cc32646db8b0e3eac2c746b199c6371c2fe46ab8a9e160a273c7bd0f9e1f4c3ec84e70fb519ce808835f1b8e3ed21ffc5a91dae0ffa325d0c3198d178635d8f9f0951175e3398baa8b930ff42dd8eeb1c1515f64e98c3509fd15c685a80d08abb16d43c8454b93b2161a27ac5d70db5017e01a805e89cf0d342468c1288db13a43ef40d781ae11b440541b380ee01e42c141a7854e28ca02dc05b004a06c4274854b034e3e440d9855f13b2067c64082cd1ed22da2164c3d507ae180a10fc0111dd9016e02d80d903b2171c36b86ab1c8e1e2202dc4e90362152c14680d916a6016c0d98f87043e15bc67b421f9a9e0fa467b41b384423ada02dce9b05920a3424081b3069242dc2cf859d1a62344427a801109ce087c02d85711612260c1d3454b89d2150e0f280d88a5b157442b44f793fe143c505448b96f2143c5834357844226b20d8c4e9036108461958e8083630d5c3b38211036214b43ca82d10e0d06c61088357036108461ab8297042214b429c878715321dc2108c357052e074410889e103c908463b385c70dc2198c36a8bb90dba192c36b86ab052e07440ec87870a9613547af84f709160fb43ee878d042209e46f0448b8ee20cac3bf903314390d5e29d85431dea07440ec83570b8e1b5c35586b11c8e1cec3c487630a863bd40e881d906ae171c36b86b10e761aac72387890daa2ee436e86b70f0e135427b828d09161e346f08be5200d122e245828d0f0e11c42af8ab30c11122e14687830ee20cac245877f14be1e022a1c53b0b9215f40e881d90b8e1b5c3558e470f122a642a187711d5e360c3bf45c98a9615f60e881d90ab21e242be8b610f0d15f62968f1d09aa3d7c4dc877f0dae1b7435586b709ee0cac3b883ed1a9e157c238454b83a207642f087868a8726e40f241d1853a1e142a188150a76036414b8eaf1dea07442e386e10cc615f42a5878c8afb0b4441a89c10e75150e06c82970b8a213415385c90a863a142be8c7d1d3a25c22e4c53b0e763d7c2e4486388862f4a426c78d01b2205429d82970b8e3b4c3708f5f0cc6308413c8e84902b03643b347958f0e1e9c3c647078e261e0a0d8c2970ece1e0c38381910b8e06c436f86e105a21a94331907b0f1909be03b826f13691c8e3b88539109917b626a8a2488e314c4646446d88da11c2259c2ad0965135e13185ec85b7024443141a182c625ea06cc4d7034e03640d0828d16922d4c16d8c5f1f2106860d084d7034e03641fc815709ad068626b81a7034203620d3c02502af22147ec856d05120a442c38c4905b617fc32885a719662fe206cc4d701b2055c6f482d7043632046358d3d0af229a46a740d9834e036439184d68b9307742e4472385ae0b047f987890f2a1cea06cc29d034e135c16b82c11e4a3fcc39180d8834f135c52082c105ae37946168ac105120a446528d2b00f231ac3018ea5034e2bac40a8f37099e34a408187711b8e1ccc23f8dac95830b5c16081b90605290626b82d70ca2125c24c90709307120475089829383088482a8ac11382001c0058a8916e216ac5208d7896e3236472183a696d3429401287638ad63e4226bcb690a761d8c26b8b688917405c739848a89af171c36e8b710f120b1c1468c5709ad2dc61468e8496d30a743c245c986ae17223b1c29d218a1d8a5b0ca9910511d8e3c6829d16d22d843c285bb0b62175c2e386d71ebe1e0c82787630e0d2d863c6829d16d23d5c5b0878496d31e34719829d0b8e1b5c3558b690e761e1427d8b6d0902429a5b6c7510efd2da65b487411ebe3abc7694b698b8e1b5c2eb87851d5e1ac2212cbc901ee10925b0cf5f1da52d7612b8cba96a706ac45b4b2781423e1a324c6490d912ace16682d505a63da484b8e18917b22f440641a78602069c6074aa787b2161a514c3a30275248e09580ef0315225600481f68d2f0b2c34b47e1810e319231fc47b025a18fa3d1c4dd0aae28047ed47a195822252068c5a901a24052214c33d00250a76214829d0f46354c14b89231c8a1e840ab47a39aa60a741fc8428853b10a414e82c9154d1e867c889db0eeb0f3465440d981b21e22214c4290efe354c51487750b8e1b7435b8e4503da07dc5538f470f120a346f48c7d0f0e261c3d0847302021e3416b8c808eeb354c5148aa708523abc2e386d70d1a1b7435b87891c8a1dd43c38f3b0abe301419485030b460b5c2ff4775945210a47578ed30f1910a60698a29154e2c9c3ba8e4514be1dc43c384290f011dd63f08b27154e0b1c3ba8e451bd2055c14687a319a609b40f887a11266105c281834d13a62aca593c73b14521f843c185c70dae2a9c5938b5296b3105c6854b539dea16c438385f11da61e243c68b3f85820b5c7f94b279aa63d1a580c5b91c112bae6528edf093233fa3f0caa70b721f82563c5e7049d2b0682a80370a852afe0c1807c954f354c14b4a33821e042c0bc80e09453354c012493b946624ec0ff8a28953315ac5fa4995932a2b1a4b5c96b041a08044bf498f931e2a1e1038aea94fb1ccc538c3910ee129ae6ca8e210aa929a61e683cb0c05)) (q (ReplayFast.packedGroup 6 0x2bbc4b9801715ca0dc403f8e670c22186c4c64a6b92e6005c572895b15ee0edc1b8807f0fc20f7c116867f15c61b944618a7705662bba521c95b15ee2bec1db82dd14830dc44ad8af700fe327a1b8c37115f128fe5188a2115e90dc64ad8af700ea28fc57e83711a722bc251fc95b15ee2bcc1b58afc946f03b45284a339c2203e4518495992b22b9202ac22b00a928b61b78afc94530dd457e4a25997e29da510c131026a29dc05a8e768c5b18b45714a1d82d2059c57d86eb15dd282e21380e514a1275e6ea8ae4938b399c4b9498d80aa08b41598ae292b7029c57280a112b328544b9495394ee25066d48a508b9727a42e54899913217a2471c125138922c6516894103fe28da456c7a31a01217e16b828d058e276c7c883cd19ee3e6404d8ffc908f086c12544a3a12e276a203c25305b50efe0448c3c85fb0efc3b840e785fa133c26484070902039c0e88f4518aa128c01e885e8947101c26784c90902039c0e88f450fad0bf6203877081cf039c3c584cf0946163c17e8bda9067238c3eb44a38992179c63a90870b1e30545d285a7116226b2073c4a30f16101c62a833f099e330c63a858f17b62e9417e80e701fa26643eb895305c22974594877c894736342038e450b1e14144a184a308732fcc3f14407899e132424088331bae06dc4a981b9080e179c21c834b186e33f41ca8c9b01fa15d45268b6b159e080457c4439899e06dc0dc8439099e132424088331bae254c20385e7049e326c1eb8575072a293407e8b5715e60804565443999fa30da203c953186e3a4c13584cf080e10e407e88470729101e4a984cf037220cc61b8e93099211e42f38c5514fe09ac60b88b12132317c2ba803d05c2170c20381e90666088a423c3d700f920ce61b826b099e0e3c1eb81b912a6426460b479f861a2a143cf80528f5b0f2c84047a18b5216ac062455d8b6615720e5c1cb0f420dbc1b5895a8f432a8c1bb89588e8f339450c46318886127a0d7cb1f035e01f22cac9a50a01152e0f288cb08af1eb43a343ad9d7e1e821d3c4db0b7e165461c807b04ea0d6477b41779bfe3a9c687411f823e248209ec42714c904a621b8cc2823f0a9c0da8c80816702cc77f811f075a0e9c03a80790a95047e059858f1dfe02fc3fc811f1d0e115c094817718b218c42b58a6d027a3c8c47c463187520f4c83f4177823e115c2dc8e09023e04940bb445f83c2077c009417782523bfc0bb837b83c2416a0bbc1770252047c22b845f017e1fe474385b91e4604ac539813b126e28a426e8fb1108a16bc6c78c171b52041c21f85c282ef04a408f845708be02fc3fc8e871dfe02cc2dc8eeb1e7e3c8c7048d63002613fc6b485af027607244a18a6b02ee107c3b8872f0b9a0a9a0e5c8ad12b905de20c8bf30ee104a605985011c1a161a08fc11f0a02047c27f8eff016600f42c38fcb01bd047e77f85a909ba3d3c48140df9e7e0afa05fc0b30b0e38341e984ff1c3e0c5c7e580bf1b1e16e46be8a90817f161c1e98c750b1e02fc0518bbf1daa3f5205fc58f0a0216e4548824108f2133422e80b9926e0afa059c3c71382137468086311c3e02cc1f6847907e624bc4b28fd5147e3122059c3c7138213746a98d011c3e0c5c01e80df017226341c38c151ad20e2405f80b3002614ac0e58fce817f36a46808d53007a13746ee8f3f0b7216bc05f81a6817326344e08d01070e037c60a8d530c620f1c70f83f109ba35a41c480b9023e3fd47f6411f9a02354c05c84dd0b7207340e4845f136a062c08581a3054d02e601e831709ba16e405c8013184e14ac0e4845f1efe26d206fc98d07e2270426e8d691a020e1c1c48d53078e387c31887f90b4a211c06f800d039226d408f852b1fa205dc0bf810681bf0dec73c8387078e387c7f6812912ca425c06f818b1066170c0798bda825304a44e5c965212d211e62c81c71442211a4c6c9c11aa6193461c898c931f24e441b86f9125a007c66f8d32931b27046808317078e16e426e8d531c3e24bc1fe86311faa272c1ac8e7907ea029c05087f90b8610dc728898f040a083c4be4979931a275c4df820512f1275e1078203161d2636598898d040e2ba24e5c5af039a03047f649c19e3e3fec6bd463189ba18c43fc8d1f12ca350a318c3c71a02387c22e8d530c620c5c26e83230ff216e40be8187092a1b441c48387138216242b58fcb139641a460a4989965a2624107820715cd26264c4820512e9272e2e181cd1fda02e408349c19a02354c01e84dd0b7216142f48553047708ec77d81e28ff32704328856d07a234042c385891c3e1274521470d8ff21c324e0ceff1381192e64082c70c9527061d48f4f07a6180a4dcc9b909fe137c26e8f1f072126e66808f1a935f02441f249a1877618a2215c42b0ed113c62788b929337016c14b494d93362684223894c908307c442049a987d2152a3eec7dd110926960f285b91aee3ea41fc49838fae345c59947dd8a9e275a0f5c7dd06ce0dd44ac403f8ada22147ec86b9014e0f1c0f589831fae168c01f8d4c9307327424e82df0ca107ae44286b9078e3f64053856d178a1394008800b0bbe32740f582df03a20b147f9497b9af216ac46c496b81aa0b140d68d2c92af035480948578a62135428a484d89c6154c11a81e4907f0ecc367481b86ca070a40ac01d008e40dc0448a8e880f) (ReplayFast.packedGroup 6 0x2b9404e897306e20c8c6384253817a2bec0b7817312a5066605e8afb02d2256c57b84ad00fe065c060c0bd15f6256c57b83710c91024e4ad8af7017a2bec1db80570132025c5728a8d0126113c57782e503320d54320409392b62bdc05e8afb012e2a34256809500fe294456a86450c26024a05ec05706e2256c57b807f06122a3422d80bd15e20c144b98815003a183c30886150c6a186c32380c114ee0a0c75e8195032e27ec255809917de2b9422182e5022a2bbc058825285070b6c06e40c1817a2bc41b8895b06120c144b988150c1e1994141805715ee01c4060812f1d060dfa16dc0bd15e20dc44ad8309060a25cc40a860f0cca0a0c546805715ee01c409a82db14ee2bd4060812f08863a2a182c283017a0c24546805700e202544fd8305026a04e453b8a31018204bc01680db01f2365a182c0bd15e2256c57b809513f6027c572805706122a3422d83711d7a186431186350d121f3457f8305089e0ac44448a51208a29da182c09f05060c241b8804d0a450a0e05e8af106122a341b8895b15ee04c41418a770a32027c04a8ae513f6008c75e86230d121f3457f874715de0c1417282550f6a31341da8af9070a2bca28cc28314ee04c405e8af100ae0c24546845b06e2256c57b807f12e6205400e8d090c1e18540ca89fb0c6a191c04c819715ca12ac1728bef15de110c227811501622942141c131017a2bc44ad8af7050625cc68480dc850704c405e8af106122a341b8895b15ee01fc04f809515ca27ec75e83230c42188c30586890f9a2bfc3a38aef05ca0a0a05ec05706122a3422d895b15ee01fc05e8973013e02540188ae513f62be47538af3076a146431680f91462055400f832300a218641aa862515de095c50c8afe8c5b0c2454680bd12e600c404a89fb15f214641c5809f00ae0dc4291844f0562294453b86f31465148e5728a8d15de0c143884519826204d409c8a7714621064762445b82ce05945778253889e294205ec309008202f4129810c85b704e416d44079cfa29da129c05700820c245468ea715e6094c04c8ae5017a29440b2895b15ee0ed403f845b0c263de45718407055e2bba22dc0410125101e0208309151a3a9c579825301322b944ad8af7076a0d543078092817b015c03880bd01c10c261848af100ea01cc6e68ae500e234f44fd809d12e60dc473386110c36005c02b85a70b5a01fc46a89eb1cb2014c1158323155e04c453b803d198a04dc79f83351e6628c2184c07500e6373457280711a7a27ec04e897300ae169c2d6837112b62bdc03f88d5080e29dc68489eb026e08ac1188a31155e02dc01c8c27198a0c242748e3c880f01c403980751a7a27ec6e68ae5013a25cc1b8832313d50dfe221837e8647015c2d585a70b5a2354116832286ff3a2c57a432390b22b8a049c97306e2399c04989fa80af015c57c42db944228c211fca1b14ed015e02b809f12b6163a02bc23f13f6015c579897312b62bdc1da837100fe36d4733425393f625cc00b895b15ee0ed41b8807f07ca187433c868307be12ac5f7844300fe01c47088053124e28fa11fc09512e602644eb405780ae03764fd8095012702644a4405780ae3a9c1b8895b15ee01fc0498ae50146027c5468973047e1b8c57f80dd1fee06867f78af481bb2bc44ad8af700ae0dc403f807111aa14641918af507660f7c2558bef0886116c53b8e1303420374528423f87ca1a0a049c05712b6235403a827901260e144a4409399c62ae428e858c80af256c57b8afb00ae12b4546809d0146256202bc95b15ee2bec1b8837f15e608fc4fd8057151a0274051897315ca005c0498af514d609ec3f04093813a25cc0518ae50126256c57b83b706e201fc1ef8681130e186c647822b045a18b202bc95b15ee0dc416d809312b62bdc1db898d12e6027c572825504a62bbc571887b0d0219dc30d805715ea0c4c54288c280af01fc039854f1cb22abc6a4822b0566285402b43e586e20f92049caff01262b9404f897301462a341b8895b15ee1b2434183e58c26399a049c95b15ee0dc412b809305b61a0c5468613013a271211fc37f15e62bec1b8895b15ee026404b8ae5151a08fc1f28aff04ae0b6a1f2caf50626025c546809915ca02544b9895b15ee2bec1b8855f080e0f945784407803a20fc3418681100a3bf410486690cee094c19786a910ed0f9604b8a8d01322b944ad8af706e20f942038ae287cb00dc04c809500e6261c11e8d491f1e3a3a11fc95b15ee0edc1b8807f07ca025c546895b15ee1a0c337867f01322b9404a897312b62bdc03a88d504aa095c1298aef15fe2b8c2a783a91d560c246a2823f0d8a17dc2838a6286ff2bec291837f15ea0c7452189fb01322902521cafb0a460dfc57a831d131a25cc04f8a4195ca095c1298aff1f962b8a4c6c95b15ee0edc1b8807f1a0a263250ac13514ed26361b88e6686ff256c57b83b706e221ec34186810c2619dc1bf8ae50132027c4e289fa86ff256c57b825504a62bbc571898d15e228541bf8972931b3a2c22388c3856629da43dc37112b62bdc03f83de8a47256c57b8afb076e21ec4fd8099012e2b942918a8d12b62bdc33fc2dd0cfd148e1b8895b0a462bda43dc95b15ee2bec1db837100fe21ec528817317a921ee4ad8af715f60edc03f807500e6290c546809d10f6290437288c314ee))))) (q (q (q (ReplayFast.packedGroup 6 0x2b52036caf915e212ac57b80bd097a2bec1db806d01fe25ca05ecaf915e212ac57b8a8d017a25cc05b8af508762fa205ec38517d228dc57b8af50766024425580231462059454a89fb18fa04c47308ad4816f40dc642883e80670604577402395f2050c06e802319062bc2011c02301f225cc0a289fb002e020425580b715ee131c26084bb151a2bec0b4815115ea0ef4186813514ee02f439a8033061219e2019caf5006623541cd839d0886286c0c08aef05ca2b942c28df7055a17a205ec081017904d609a879e82a3050c06e8be8816f03740a180f912e602dc1d9823e828b015c0198cfa828703e44b98af302862bdc3f583b5016e2bc40468033004612ac02b8d3713f634147334143804612ec57d8a0b15e5037621d8022816f008c255806c8067235401180b713f6015c0198e94816f008c09880b715e206644b98151151a037457b8153028503761298a77028a02dc578802309022be420c838701b909ee571853f15c9094e0a88a8d033225cc05b8af1004612ac6e786450c26399c1b1815315f2008c20c84bb1dca2bec072831514a206862138af282a712042688e031d4e1faa0a8c1990262008c01480f5898e2be2014c97315ee2bf400b837700510376499833e816f03740408083016e25ca06ec02315f2094c52880f9026212ac4b98d0915ee131c5468ad5017b0c2432240299cce020466d402380462a3407a8af880472bf4014815313f6037409881a115e205441b1802315e60c2c57c80f912e6399c638860f045619ac6d58aff0b0a02f4572402393f6020c011813106c60e0c67c897282a703740a9802881bb015c67d80dd12e6066607c8af881bb27ec0cc815106c6399c307800f15fa19ac020802901ba0f1c0d08af1129225c44dc858507522bfc42682171fee2bca0ccc041033229cc4b840dd81ba094e0728af882a7303446a8cd481bb294457a8af9005205441c08af3077603e44b98afd03422bc42138afb01ba04c40a982398796015c044816518fe183c31a862504a201f40c18db914ed0376014815107022bcc1dd80f915fa0d8c116860f0cd63ffc3f986eb15de03d4546835501b908b64b98e67129225c462889fa834300a40a8838715f100a60148af88287024473386110c3636f2058c97300371b240b480910d061a1433f86130c8e399c00d873513f609fc5578c5115c901b681b86170d121b3a014caf702a20d8c07a80f901ca2a344b98a5102862bcc1be8af115fa40dc307866501622bec0368a7700522522058d0370c2e1a2425683b70d9d01b61ea8955030618ac57a4029a06e1844333860f003a2bcc0b2809100ae235446988d7016201b416e862515f60ee41d98aff15ea33c468e831d15de0a6c0d08607037e004c01c8029155d068618783110b3101b681b86170d12007402b825100da068457789af095a2bec1ea90808343015c167825b200a04c409a89fb047235720a1c0f5151a0394528816501f225cc57b809102a20d8c1da842715f6050c53b81c30c3a18a41168ae50342340c4fd422d80ae227c12a8aff19e22bba0d0c0f90341070e4b986130385050e4b9815106c625540c18af5045a184c73389fb129225c40a18c50845b015c34189a104a201f41ec82528387399c4fd8949034333cc4b8415195f205440a9c0f5151905460a8805715f2066479980e514a2054c66c828315e5054e57c80f912e609ec5788af7045a2bc457b90370c2e1a2404481c315e62fa40d0415195f203e44b982db04f62bc4098815315ee054468489fa82a70b6c57c80f912e60224191815182a2054c666432384f62bc457c80f912e60074098805713f6014c30e86131cce335c6fc43098c2631fc57e42db95f20664220427b95f206640728a51088209ec57982db084e2bec182c587046e37c41ec8def17290b6e02b82839f163e7213dc199007633420ccc19915f1094e3718afe847f2fa457a422d86e603e44b94199886a1064578819915ee10241168af301f22fa44b98af506e6007481b830d065908b620c8af103322bdc2048365061603e44b9801d065a40da0ccc0571f6e335c7c58af315f6282c57c40f1804a207a06ec58515c903066318af2817b08b41188ae3134a2aba05bc0f1151902666e8858c812f021c4db8052812b03a4528409387720edc57f8abb15f5015e06e80bd15f6024c546816912b62bdc25683b706e201fc1ef86850c8e065c04a8a3101262a3402b8071026204d411f409592b62bdc05e8afb01262a3425683b706e201fc00f8139177a014a049c09d0146252202bc4430126025453b809713f604d409b8a8d1462027405180570072261a02bc0570886024c04a8a77012e27ec09b8a31016e02f47ea8cca812f02f402b8443012a3f5453b80930262025c5468133146202dc336409592b62bdc05e8afb076e015c1588aef056a05d457180c113f6025404c809712e62b945469021095a0b9432387348183015c1588aef056a2b8c05e8afb02ea256c57b83b700fe0304572809f12e60f9437840c180ae0ad457182b115de096c05e8afb02ea256c57b807f045a06644b9809d151a12b406088728333256c57b80bd15f60edc03f80171895024e4ad8af7017a2bec1db807f012627ec0cc8a8d013a028c4b98ae515f2094c0748a5104f640241418a7684f7005c621861f00de09ec02842838146) (q (ReplayFast.packedGroup 6 0x2bd40118a31088e39f44b980ed012b294421380c08127008c51881310272397c4fd4069826234da019caf915f600cc0348093013200a404a87ea81332bec03480571fbd025666989fa8127024c57d4029804628c409c80288107020c044851313f5024e3b88069812610ec034409386c6006c57a803315e60c4c1dd80231462015c1c3838b15ee25cc57e80910032011c0e1860f0c7219ac1a987f319e22bbc0b386f115c63aa40c18a2480d3006c57a803315e60eec0118a3100ae2bc403483cb071a25cc57e8089194231fc3f9860f143a1894128807d0306061c53b8a51026608e2034c03315e2006c57a8af701222bcc57e806914ee060c40d86830d0219bc33b88971d161fcc2218e0e80d32bdc04880231462206c09980af004e1a0c31980c88067063400d8af500ae3a9c578803315ee02440348363070a25cc81b806d8c2e1a247f7406980ae00cc0368ce31bde01a2045d08f093d01a61ea8359063e002c02b802300663a9c2208a89202a1284030818313f60964014403387aa12ec644401b804628c457c8069151a006c4fd81390052220400d89fb00d22a340118a31027200a40198af8805703b44b9401b80d22a340898af101162bdc048801b079e0f445798afb012a0d940b484ad032e04c463e80b08037006c0458af700d22a3457c80231462024c0158af317a62fa470b8443070a29dc73e89728057006c57c88d5013225cc63e8831059600ac25a85e8805702644b98831045631f4098802b01162bdc1da801b00d22a3404880231462255453b89d5015e058c23e84a1075606245778c4115c6153c6e98aff15ca098c32a409981162bdc0898af1003601a45468023146240dc3078635013212ac4aa8a248133022c57b811315e240dc30a8647076a006c0348a8d0122008c5188057017a01f4128809914ee117444784a90756002c192857f1aae018a04cc16302660efa00dc069151a022c57b809102262bc457d8169095a02540cb813118fa25cc1b9801a812b044c5788af90c8a184c81b8973012a0ebc579409582262bc43228613206e25cc09a8afa8127044c578836306ca2fa4579408b80d22a3457c8881006501a60898af115f2015c46a80f513f6024c1e387ed171e2bcc1c6897315fa025403b825101322bfc3f9821707863284034808a81330f1c4ec814d1e620ea2045c9730cde18a40458ae519e6258a04acaf901260f1c3f68af300ae273c657814515f5024e0898af115f2015c57b811512e6023481b860f0c6a048c04a8af3079e0c74049807d139e3b540b0817b15f629dc57783b70dca098c12d811915fd024e57c8af7022a025457983cf1fee03a4528811315e225cc81b861300ee2bdc4b9808d00ae026457781711552024c64e86f115c5026613b8098812b2be404a83b515f2044c578811512e640dc309808d00ae109c57d84bd12aa273c53b825102d618a2091c023146202b404a411581fe2be207acaf90226045407f80f4822b2be40748a5110fe2bec08a81a111022be208acaf901d2294443f8afb02e6015c57b8029010e04c421383b715e60f3c5f48ed506c60e141288c3b0459044e57c80231462048c4fd811515e6044c0148139026e2a3453b80e914a2109c43f8afa82272be408a83c7070e044a091c31715f200dc0b78123086a0d1a091c03700ae018469181491122048c70f847d0285048e0bc8af902de0d8c1c38af702da045457981c30d820ed457e803700ae01841e883d315f6048c57f87f30a4e35ac41c85410ac9050e02b8d23006e050c0304179806e015c0308d2311aa0d220b7c03700ae01846918317199e0d020b6c03700ae2be41c5804e82870b2c46a85e880a7008c518817902fe101c546402995f200a457b8087004628c400f814315e60e145f48af50766014c30c86230cca1a241f1816d01fe3a9c54684ad15f505b6255838517d22bd457b8af11d16110c0b68afb095a03fc546416d99c60f544b384a082872bdc0118a31003e0ed40a18af106ca025a0a1c02900ae0e2c49e411586fa2fa2089c033171e2a3207ac023146229dc09b8973015e2bc46848af715f222046fc8e670c1e184431a861b0226008c518813700ae05bc0b68afb15de0f447008dd104f500ce57983c700ae235408a803312e60e347f083f515f603d44fd802b00c60d2463e4033822a2bcc0118a310112050c30786150cd6191c0198131027227ec7ee845d15f6109c4a0403380ae08fc5788afd042e2bfc2c28a1d03322b946248151006508fe1e38057062e0e1c44783f515f612ac75141438112008c518801915e628b40234115831a008c5188a77015e04cc0b1814312e60064044823f0c8a190c3098637008e04540a98df8847f06340a189730112008c518801914ee058c09983c700ae065c25583f506c6011c309823e828729dc1e3802300ae0e341fa84c1028627ec015904100c108fe0118a310c7232fa0ccc26b04ee2b940a88aee82a7110c5e64151811e328a07ac4ab02a203d454641518782008c518805702d2020c09c8c3d04a231240bf8145884e29420a1c023146212ac57c84c7151a373c3218637197d04d62138a3715f103762c78bd70a0101b602b806d0a4201b418a84ab15ee008c51889730032023406e835907622bf41bb8d0681bb0df457c40bd804628c40c3817d030629445468a770266) (ReplayFast.packedGroup 6 0x1e40c18189093202f40868b951c8a3d3411a82ba821b062405c80e7190205b205ec5b901ce06241a480b91902061c03880bd186e163c25d8bc708920a9c08640bd81ce02e40a7816f017a0624640414f892e12645d28c9b111a163a05ec0bf02de01e405e81b302d6162205ec0bd1985039e073814f02e61e9c66185e102f312ec2c7417381ce02fc0a785d30bc205bc0d98588829f053c3c54163992632542c540e782e62fd407380b90b72424c2c4816f0b0e061c25d816282e7039c65580bf192633c40c181b31c8a04d482e40e78932039c2c785890af6350a0a7c0bf052e053c25b858f21260f6414e80bf026a0a446078cf1030641720a7cb01029d05be6558c9517c505b625b85b90bd20b0c35d416b8b72161c7979093097617a464a8d8d04821aea0b1cd0b1e05053e05f8296829b201c2c340e7892e126460740b98b7202e426384c30b1e31d40738d5f182d039e05c84c70b1e130c25e85b905f502e605c84bf177d02e6073814f0172321c07384c50b72053c05c82f1029a421c2c482411b6d053e2dc8bd081cf039c2c340b9834a06b405f85e709920fb40b1814d0b72357c09a8477017105360a6843d1b1905360a7858702d6053c0dc81b7029a039c07f81010b72357c67e81ed1c8a3e244c3416b82d606940db81ad1c8a02fc25e84b902e60f640118ea900fa09d414e8f130eae3ecc499855f090e324c0b68bb705563cf40b787971f02210c4124173829e161a0b7cd97066a42120b6cd6520c105ae0a781a5036e317c2c3414f898e12fc262814f1b1635520b1cc9713821fd20a7c0bf053a391441288230372207c3e58561031a053a05fc7fb02c6137427f80bf08f23e8426e88d91f1d02fe26e8d530b7217a405f823b0aad02fe0b185890b1e0fcc4ec84dd12ca13fc61b80bf125e3e843d681811d19058e26e85b91f62058c0b58bf509fe15bc50083e7152105ae0b184dd09fe02fc4978c6d05523f6c2b785851ba23e320b1cd5309ba155c11a8f8e829b130c25c80e6828b003434c4143854e00ca09bc7f31f2504d60e4870282471d243d7411988ae22ea08ac7010e7e0644215411399ee3f22019c0190066207a07ac9250fb62dd41b789a68193137446c81df03c2415c1d28012818307c400c40bd89b613fc69c8d0e816f00f41a184330ce102c65e480dc815f0d3438b4099945628d40ff893e812b3e7c35d8c9c812716a427e8422812337fc7228d0f007a3342046c28d190206d40d1881c8113425c84c406d88fa238a035c28105a23812034c48103a1015e17c8b2100a7014c02b89cd04122b8202bc20f041625ba029cb371326083456240419f920b54097402b805600ce7f486cc80530734280401b83061e84009401995f200a41b1802b12e6006400d8af507020df457b803315e100a60208af7003200a454687ed15f101060208af1005625cc1b987708083006418a83590a9230d400c802b18c62bdc4a48aff00320f5457d802b12e602342838029151a010426b8aee80830bdc7038968803300a4546801901d22be200cc019005700a408a8a8c80470f642fd8f98803325cc5288af3084e2bec57c8a2d004628c400c801b15ea2bcc1dd802b15ee02345564033a06e0234036402b80522a3425e817d15e6006c57a805717be347c2218afd124e19e462f866f0fe63ffa014c03300562bdc256809100362bd41de8169197600ac01489fb00d22bc4020803315ee12b4048801b15ea0ef40b4806b14a20224029909115fe095c12e8ae515c639a40988e7a80a700ac5798053012a1faa029c61300562bdc04880231462014c7148972811300ac0198af7095a024400d8af50d061752035c06b15ca01a45788041005600a44fd803315ee12b4048801b15ea0ef40b483e30d0e1a1434f8647084e065c0cd8af915e604c417182cf1a7230d47348aef07ae25a42838aff1bee17ac2b2406b80d22bc4020803300562bdc256809100362bd41de816916ba2bfc213909115e501a6020802b005227ec0198af7095a006c57a80b70a250106019802b15ee12b400d8af500d22bcc0208af1016e25cc1c28af880d301a4578804180822be2034c01b15ea00cc0158af7095a02dc04c404186c600ac01489fb00662bdc256809102d2015c1c581c30c8a01a40cb402b806605a400d8af5004628c40158af1004e010457c806b06c60e341c0897315e6022402380838c262682035c03302d2008c518806b010627ec2448a94810700ac019809315e6020c09a8df8810701040118a3100562bc4013803302d2006c57a80831342184c057406b80362bd40158af1061a00cc1de8f7500d502be023809980a625ca049c05711aa33640058cd700c2376c7a1406b8082006c57a8033077a05a404186268083015c02089730132014c50f8af280a704d4019404180562bc4514802b008209440118af10066063402b806b15e60f2403e8053020901ae035801b15ea0ef41a58ca1084e29440498ae50b0a1fcc57e405380362bd40bf8feb00a502661c68af8812b03b457c409380ae095412b8aef19822bfa015c02b179225cc57e836f018100ae0498af9013229dc04a817f0056006c57a8033077a05a40118a3100ae006404480470c1e185433586651126191c128819700fa0f341e48aff15e60c4c7ff84890ac60e7a04ac0950065026657c80330036))) (q (q (ReplayFast.packedGroup 6 0xdc430184690af23b5212dc5c104b600642de892103ca03641bbc1f1103d0dc624d8dcc86a70bfc18086cb06a50d5e0f8884886ab2104244884e86a7170412d8019060206340f885bd0b82207c3c184f90f390d1e5b7850d16a90d0e7958a3905822642196c3cb157d0c962dc85e920f235d415487f886130104162812507f2100c26e816f0b2a0c22191c83d1636207a18fc0590e1d0c7637e8b70862f010405f84848627114409d431185aa128a187c041090901b621e8bfa807f016c188803f08021b5c189874b0d36266c0d8805b00da0c3c3e043138622016c3e1430f8d3a0c3c5d943118a760c4401f873b17e2266a188c78d0b8e1b545dc8d7f0f050c3e088839912f50c2679f82bc835f13a40f2403f8362233c01f878d1eae1a9a01fc05b045600fc14b419f833e06ba17dc7250f96064440842f18e2e1ef43fe8ceb0fdd0b76805824685b7033c08342cf98f2093a060c2a70182207a165c28d0c950ab60098f3f15d90a6e26a85310a59067e0cf88b6850705f45f0410d973e2c2c10389ba81cf039c0868929040e27d2086c20d0219014e3dd8e9d00a50a061368e9d048d09fe2db85bd064109ce0fd8ebb04e63f2213dcbf3186a1f5a135c24f005e370212ec46b083a3d5a12dc2731d3a0bfa12ccdd11ef5094e678830281af035c0128253091a0964769855b10750966247875a84a7214c012875d09622152128ce4b13390906143857b0b11078e0f1823f808207220f5cb3f07f105b60f5816c84771744858816a82a3059c0a842398906255a116c0fb13c507562d581d4842f0d8c299420b820610920ffc2cb08a907b61688eee83c737fc7228d0f062a0e9a0e6c2350b121dd42c741c99f22276c1e686d310be32020e1c417067d06de1618356834b14dc28841a1902e01620cdc2c3050e211a064c0c9075906662b5898512be16220cbccc31bfe343c1be8315074e39120bfc2c7051a26c44ed417b89ee283a0b9c369121505b65528aa106d22572087ce490aa102fe19b8d00817315e462f849d14dd010605c804108f2200c087804108f2053c2308493008211e42dc80bf00161bf43508d5f186502fe02084790b72357c05c8041021e11e40a7846102da12ec1f98197092a12440bf8d4306b241846d48fbb017e05ec0b98b331dca2fda0b9c74d029e16e40b94197889243420bfc5cb15b616220b9c461090e382486587e50e2a1ed40b982790b12157c2f788430df616d42c8865905421f9a0bdc16d008211e40a7810f08c2125425d849106b2418424385b9152202e46cd8fb9058204b45e48d63002633b428081c7054e330c0bd85890abe05fc3da87e51eb21ce20bfc17f0f0e17bc37d86ad0a2d05ee13c817302f605fe509882082f738d43b341739f7a1ed20b6c04108f2053c0878461092202e405f8b951c8a37fc01e8f8d0681043e77f810e829f0ff418c410f808211e405c80bf1e9e3c7c26640bd99ee0a5a020c14f021e010421885a309fe36b40b78199017905ae2d18f5c817b01042d184ff021e10c40a7816f068214042dc80bd0b1242242f48241186502f60878431087a053c02085a30a0213fc601816f1b5a169c0b580b9017a170402c81e314e605b408240bd821e10c40a780410b46140427f8c0302de36b42d3843d02d602e42dc879903c60d2453981051df23872020c14f021e10c402084ff02de36b40cb810f02e6010427f810f0862053c0b78341062a300c6d68501063210f40b580bd017216e40bd86010b5e0164539810503c602fc2dc80e10e4e357c0d9908882f7010427f810f0862053c2808319029e300c0b580b90b723eec5398105089e16ba020c10f0862053c27080410d4205ec24090c103c505ee270814f021e01040b5817b017205fc77c8105033305cc0cbc4310d4216e40f18c67058e41aa0bdc10f0862053c02086a109c202e407d817b017e0a5c087843d0f1505fe0878431029e010435085b90b56346426d89d3017e10f40b580b902fe0a5c3bd85810a3e1c920bfc5ab0d42138426f831900260314077817b9c76078a020c4e10b56043c21e816b017202fc00380410a0a078401c8fbb02f605fc1608bfe82ff02fc05c816b021e10f42d584e1000e010428281e100723eec0bd870302d602e415f887d1e2105ee77c81050e0e0b0415340418b7235dc087843d09b600f414e803709be053c2188ee5000e13842d5816b017202fc0bf8de90e0601040bd417f821e10f426d803d053a00dc26f814f08623b94270816b0172065c0bf8104832f043c0b9c43d054d043e087816f0b463054087816f017a053c00584db0172132c004847f0902133c0b58173053a141472f8ee5020e05fe77c817b83ee1c320b9c10f02de02f42d580b90996179c0038009090202fc0f0870682df3e8c280410f829e02f405c84cb08fe1204267908702d61a840b784ff021e05bc27f80bd0172132c23f814f180636b435090870902305452585a703c63efc0b6cef910fa3872087cdad03c6292c083810f02da0a9a0b7c0b9029e05ac05e84cb08fe1a8426f84db06ba13f4599877082db3e446608c8082d7053c05e80b90b7205ac28085050b56168c01890751a3105ae0a78bd7005e163c1f9804e829f02f405c8ec8821b080449540e793ee27fc0ff8930817b039c05e816f092e326c2c4858f07e6317a05ec0e7017e) (ReplayFast.packedGroup 6 0x37ec2de863d0fee039c17c809d01a2284c39040d1832204e44d585370f8d020e3b8807f808e1e9c068406380821e0a024c0490066011c14b80351ed61e9c00d80410b7234ec61984fd06360cd416483608093011c05c819d008214042d185ff0c0215ec5f7829305f1011e60c8035045a1ffc6908047070e31d403e803300fe04ac6f24047845a34843ff80350676018c0198fb30f4e33240a880b9033a33bc16b8047004a207c08685090a1a2c5c4be85850091011e08689c9162a2e045d38a0d0092097c00b8081181e011c0b08082845b006c0a880330082110411680250ef508b601a80b9033a006c116415198321e9c01a80b9033a006c019804106c611041b18151045b3d6c7294151804a14dc40f406586fe01f462f858904d217fa01ac7a70a0a30cc27f85a319ce34ec6b1803506fe02e40ce801b00660104032836316661ccc2208a171be20fe40a8406580ca141427f8d3b0b4600cc09a8f6b045a180444189d0845b13fc2d1804100660dfc2dc85050b520d4c69d8d63006a0fe439e80b9033a0b7c12c90970459096628284ff0b461e9c6198ce7017229c2032c505006604d47b58fe500c908b650b86d3106e1c12032c259006613fc2d1837f1f661e9c2828c3319ce34ec6b180350b7216a41a980b9033a01040688065142e1b4c6f88c1505b23d440a8c22d12f20d34390406f82ce09540a8864700dd0b6641b87e90e09096627f85a30f4e14146198ce7017229f20c3c7330ee102e605c84ff0b46096205ccf6b179231d42c7809f052600cc0c38bc90b1e31d42c3809f05263dac02080b9068509662dc850509fe16a480741a7820630520a6c14d0b1106764f487a703ed03467a580331e420302032c033052e0104014801b08820c643d386b1006616e406885ff0af6317c0ce80650b1d067636980a10ee2110459987e903390346014844100ae01cc06885890b1e008c36980a11eee1dec599819d9806038418b40d1900e0196422843880af36dc7c3402980e21aec7c3401ba1720b6401985b90dfa006c1fe825915120cf431f8d630052004a00dc0650b1e01047c380a10b1215cc2af82d90b72006c28085a900ad006e032858f00823e1c05082d9068e006c2dc8d3b126e034427e8413033a069a068c065126e34ec0208f8700e200cc27f85a909c203446b18ded025e179c36c40c1852e0302032c2d90dfa01947b1833719ce037421a838e81bb161405385ff0bfa09a43d6406581ba019416c82598dfa3ab4270825881bb035406e42598a02284427f40dd919e019602082d906fe285c1a380330dfa0d6412c837100ca0e2c3f186fd05b20dfc0208a170b0e31d43978bd701ba211428284e10a9a4284214438b853a00945eb872f16ae2d9451e8a091b860ed404bc887012d096616c825906ff15e48468d1286e3006c1538347a0ee0b662e0803300360a5c2d18d6900821bf4280835d05b20cd62e085bd103e0a9c74c8137003217d41aa834685b3168c6b485c10dfa0d74280816f09fe16f4019801b052e207c31f8013038e0a9c37f89c3026d006e019801b0b4e061e2d18501026a3f92067c50100822f5c59380dc803716e42b482d705b201041b88335067a16e42ff86010af212840c38e0b0a0213846b180cf00350dc619b80410b5a053c1a142d98b7215a416c43538072382a16cc04100660b6477183530af23f942d38bdc86a700cc02082d91dc60b5c60d43258f5a2f8a019c0331aea177c83c87dd08f60c92019c04106a62cfc01943538ada3cbc26e8041088213fc1c386b8806715b479782a720f21e9c0fd8d751fee00cc26e85c5054e3f647d8872885b301dc03d82d90af637aa197c1e503a10c5e2958f38861b29b46a9859285033a64140430387b232e217fc2c1126e0ada17ec96911b909ce1c880ff071d09ae6b786b31dc108c67fd8b9483d70c5c49941db99a609aa084c2b302a9032e1fa8f8b1c9d02763279018810f31ac55a407f8ffe01042dc8e0903d612144898bdc80930124101820f162901265438b34800b001407c8b6a800b0014024809d153a027c595807f19a628246e18a3d010e221c699861d0c3e18cc32381511682076c52d8109015a059456a8273019612ac17184091bce37c422041db81da2daa043cb2b141208ac1188df318ee2b4a002c00516de021c0ed8b56810f2dac0028b6f009e00b451e893d169a002c6698a0901fe221c1ac8be91786021c5af8b65196e2a02002ccd3009e00b40028a3d05fa221a002c04f00160bfc002835916ad00160028b651fc22daa17fc3d507962d5c0028b6485fb03fc5b541db96d603b42138a5a800b24f45a6830b009e00b451e844915a600546698a091d7a0d9430e866916d60cbc07684ef03b602b4002408787622d3450483cf07ae0f541e48b5f16de2d9418680871d7a1864332839d13e60acc5a08175200209b400c427399a603e45048dc31cde28f212dc981137e143c4e640d98582096c06c830305220bfc3018c5f12460364640830305220bfc301858518be194412d85a704e60bf41f78fc885fb168c28086030af219442e085a50256062c23480eb1fee3c2c1cb82fc85ff126c24e8c0e84e7166c80d40d98d4616f412d81b50346170462f86030202166c229893317da079406c881f08ae09cc0f88ab684b7169418082ff01460d4c12d82890ff2)) (q (ReplayFast.packedGroup 6 0x266103829f128d01fe58682071379018e29b877080bb0b0c0b78501039a088a028c091002e02244b48f991bce25a402083f50b0d01260a481f702de13fc1618149188a09b415b8223062a1c9a00bc01509fe0ccc0b785010276022416181490122005c024837b085a288c170404980a2005e00a80170a020b0c27f833302de3cfc7938121057a08f410d811b122a02a200bc01509fe0ccc0b7850101120b0c00b8f271e7e04840e682bc802f005427f83331ad205bc09d8089058605240488041002e25a46f383611a6e066c170842d1e7e012405e4053825a42aa028c0151ad202aa00bc4ff066635a40b78501058616e47a0837b1e4e3cfc02480c30b8616ba00ac0890b56136c0669035039a033402e85ab002a02bc70e8f27025a034c024878a802b02242d584db019a017403180910b46137c2dc85a9206a086c45780af00fe174460a810306ba38740e68505020203ec21b8041045601243508faf019204ac00a8c9b0fee039c00b8795013204e40284017821a005c246877c802f1fdc3dc83cd002e014a086c48d0f61005e0738537013a22c409c8016815f024414b407f81220d741618041103e01fc0f085051e520ca4018833d006e139c220824f04f2271c0a18bf307b61984057810c828712343fe407f903e0d7482d883d054e3dc4178405d8b56033481a821b1c3a0b0c26d84df0b46134c2d48089029201042dc822b02622394720811d024200540f0805d1e4e15c428281ff115e093c1ae8059199a3b9401883b1028201fc3c1805182860ec43fb80e70f72059c0c98051079a186402982630c49050e3fb840b01cd01fe02082790a0a0ca47ab8059012208ac0a1807f029e1e5449d87f701ce05a4737414f85ce3df432e41439eae2004602868f0d261adc33182e70fa21edc04e81a4819b022404889690b56136c2d185b91eda033205eca6300e202f46188322819b136c04482c30b56298c2d1809100822e542c4828f082a326c05e86d1184a050a044c2c30292024402085b90482357c14b814f02fe16ac2d184df09b630c41bf817502c2180416f81850112326c2c78e5d0136093c125845f056603346678f6f0e4a0a9c50383550031033602080cd09090586161804102c105fe0a78091052e01040bf82df031e17e41bf84a0831f024414b814f02fe0b7c0b784ff0a0216e412082c302920104703818f06fe17f40c8858507c2022404d824b055e16bc1ff8d188323381c27f804101220a5c0a7850102fe063c1bf82df2131063e19a85f71796161a0bfc4ff0a0209040488041185a05fc30186010af2332419a417f858605bc27f850100822fbc0bd8f4105760ccc11a8f8682f70cb40c18be2829f053c2dc8d5f0b56168c0bd8e1d08a618020bdc5a302ea346c26d84df0b521a5c16f80231936240c2c7812d08be2f1a0bac5890bfe1e942fe414f848205240f984ff029e15cc692414f89fe140412081490b72357c34b81f3058640741898091045603045d28f4b0b7a37c44b080ef029e292c68d85af02023cbc0ba817b08d2291c24e802319360aec49c89890df208f44ef892d1a66007c674861905ca18d453a8db9149d05ee15882b51b0105d60f8878682c32644250411f85862f648578ed50f9d032672f8e2d1a6d02ae02085b9090a357a048c0c903c616e4163811f1f220a344ed808d019201645e3823d0bd20f342e58041012208ac0e4848512a20fd46ff84090dfa106c050845f0156263a0a8c2711dce1aaa08fc15101933c9c69089db1f22001c00783cd20fa02347c889db079a3484048828d058e09c40648cf7033d032613880410b7217a40f584851ec6160a048c2c70d2e047c5118311008205fc858811f05ea3e4434b8a5f008202440b08e451bd2032466985a9080a140c43e831682c3023408f82b31f220b1c52f804103c2077c80680c909b615d46c782af128a11a2064c08d023e0acc14680c908d23b9c2a78f9881930324011411f858e1a5c1658c81011a010408f8f270166276c7c8840504e242a41818468823f047c048ca5f012208fa08fc28d0082047c7c3408d85ae02320a8c04102fd03d63c487430ab617147e980410f063d5c23a870b00360682068cccf003502e626e90570442338452b8d8e80071dac5eb804104f21de405c83db0006207c1538441052e37243f884dd133d000e1ed8bd700821de42be872f17e604040e580030bae12b43c14003954e000a05cc7830cc21c2a040cb0f084e295200bc585100e285c58d817b04b608ac1d88175002e020402886190c4a40041318b1c813b2144245408393323c84020808308fa127c3c8867b0ede14dc07a848b0b0a24d2041d0c1100e1b6c26e80b30aad01fe14687bf029207dc098822b0a0a1a846c68031002a18ec3dc87f701ce16140c9818f00a2014c30c862504c2098c5588975041a2c1a024c2c3061e3332023c0b31f1d00d603f8041008e00d41948f6b033a1e9c00d8f5700921a3460281f100320a9c13f8f4b14261dca024c07f00920b340238f6b033a1e9c32e81f100320a9c13f8f4b14261ce441a876480ff01241668047008200d419487a700363d5c03f865d0ed620d43a1407f8d1a30143c94049808200cc3d3819d008e0124617807f0afa00d400d802906323dac6d68703056e179c23080c107f2086405c85b90106018c6018dad1496) (ReplayFast.packedGroup 6 0x16dc058830d004a115c43c88c519a61e3a057c065045600743b885b90b6e02bc05e80c9061a16140128ee908ae318c0a580d2819308ac00e80650ee2222c6698f8310e2242c1b4891119b2002c37740bd803a1dc42dc85b72022164c488888b19a63e0c0b98870815f007405385b90b6e025405e8585003a16742cd8ee90a4a2fa40e78dc480cb08ac00e85b90b6e019413280c9015e201c2c28ee9017b164c2a180bc819308ac03280b104ca178c2dc85e50b76232c05e82330092048c480872d1bb23d5c26888b3095603ec5e78a95113102c600e85b90b3a166c2db85931da23cdc6058abc815f099400e8cd917d240440088d2f0451019600e85b90b760cfc032801d0b7216dc2dd87450456150c0644065917e08bc473401d803a0a44066401d815e00742dc859d0b3616dc03280b10002079422b88c112be14a408040b1815e02c2032c0af0162039c057801d0b7216742cd85a10b6e00040f284571182019403c81010a52302c08941018b6e207c790867c80cb02bc07385e3214e16dc2dc82890b36303c03290970236161c42585750a62207a073c0af003a16dc84580b100023e7c67e8c991dd2236c40f40b1800202f2057c0af003a02c421d902e81631e0c058832901ce01242ce85e507220e3c1398103120222ac47d8025095a3ec447f811911ba01f4180908a81cf16ec02485b9007e3d5c1ed8c07091a1eba058c5bb009216e401f84010dae1a347ab80b1020220bc073848d15a104062dd8f571f09039e2dd80490b7200fc4178eb31bc502be2dc85bb0092007404f80a71cc63d541c88f57065200fc20086d70d1a02bc0588f85105e378c29a855f1dd220aa058c5bb1eae301440040af814e028c03a80710b7228bc761828b01ce1cfc465401d819a178c853801d0bc616e42cd85b70b3e02c4000810f181e079422b81a31152257c35f88b5015e3fdc42786b9118a022c25688c8816316e40008542803b0d8c2f185e50b3e02c4024802512022474080843b070a0e041be80fb01de22cc438891912162264451801d206e059430a8647145e0b8c0ca873502663b0c45383d508c6022a058c5e30b3616842f280b10522429c09c811b00ca0b5c4c88600823716e400081e50b6e115c090811a827316dc40841218b42179424688c909da251208dc5b70f6502c6058809f014e16e42db80010b0e079422b80bd027e22d41038864816302c484585a10bca01f464e8269056d02c6845807b016104662ce9042821f01e403a89a881cf16e414281e481b316e42db81e50231034e4328375117d033600080c9a11616dc15385b903ca22ec22b842b0092316c09182d111e9030e05181bc817b16e42db854a8163329c54540af8b7200040f285b70b0a150c40f8457116a232c28588cc81570dcc48540a98a7a1dc2024c049010615b40ba409982060012041c033008200cc041859b1aee01fe0d887848093012414b4033810600fc03f8049052e1e0c019879b0ed2100436f86e10d4a198c6a3907b0e1101fe02482970066012414b84010dae1a6c40685a30ada043a019c07f0065023626a84d910b9020e2de878a810315b47b9803280ff2fc4001405185ae31ac0da8cad05ae036416b81b5035606e4635815700fe169c7f28bf91c4e04bc03e800d14d20144114407f85ae0b0479585ff088a0a0a02ec5db08990126024809100b9018601287891e7603d202ec0350091014662f8d4e809302342a14047800a1cba00bc5951159003e0078f61032e005401a801700820bf40598f8f008d003e00a8035002e010411b800f009216fc4a786da8093003c00b8237002a00d40208c1502ee011e36d8d1f00ee06cc0a6400f854a005c11b8015006a01042e88def060a16942d18be7079613fc11d847b001d005e00b8cb1002a3d84152816b0ba1005e0208015002e00d40cb8049008e3e7c0284047802e005435d803518b6011a028ca171729012600b80150d7600d462d843f184a02cc6c685a70b463e3c69d816f09fe04d46fe8d8d1866407c06f82b70bce014200bc015006a16240cb858f079a01047b5801700920fe47cc81b30ebe04ec53182bf0bce014421f8f8680a3363460a8d3b0b4a2792024c0150b12163c1e68035032e005c0208ce109ba354c6808bcd1a762f2435e80b3190e21f40248bfb182a041c6f38057122629ca024c437087e363a00bcca90a9e3e3a00ac0170b72357c00a800308f60c7200bc4dd0005005605c8002801f08c404540038112000c00780150b56012200ac2c3029201044c889451a3e0f541ec8d411861003e0018089058605240208f55093e00547938007001e0a64275806120b226440cd8324802b010416180890006005400b8e970a4e0f644a24017800601040448f551f16005c03c8be2802f01047aa8f8b17290056161804107aa25142d385ab05323c9c27f8e250af9000e04482c30122010400a850109fe005c02480031c4a169c2df8051062a0d642a48cd900f6163411a89ac80a30a9c00c82970a4e15d41768051129208147a28bc9164a2c8c549836b0fdd014600289488007005400b804909fe140409d808905860244020822b0afa014402e86fd039a02c47d782bb050e36a403f800303e2020458c40038082000c75880830cf6299a03fcc61008204ec031800302623ac4041867b00fe02644fe8fc712fd)))) (q (q (ReplayFast.packedGroup 6 0x2ae0208023804600fe055803e81b711843c040d99faa1e02034c7810e9e1d7201fc1b1035e0364034803e81b30b1401b40178612005a06bc36706de25dc102898a81ab042412540d396962d142238a7881a303440d0400180020b72066c001064103260008d9c8173000431e4061800212ca02dc0011fcd01660008f4280af000473a40478002382201ec00103a500de00085e8803b00042d7401b807a0a5c01b801b003a00dc2e2803d0006009402480410b62171c36b86dd0d6e1e0c3c480f500ae17c4023405788e60c7a023c75500c100f601b801b053a011c01e8341017230ca023cd01006d006e01b85c500b6006c02c80411ed6015c26d88291c8a37fc0b78297004a34ec7cb8c77038e033c7128d250a3a15dc2ba8f0b008e01c47aa8d61025e3a2417f404780021dc47c383f5008e2d645f94057806e1bf42e2805b003601640208771053a015c14b802506ba032406684490b4613f439985c91f16035c0dd40cd806e016c00d829d00ae0a5c0648135004a010427f8f8705fe000417982ef082e2daa064c2911f59015e000801b09ba34040b78c770f4611ec7048f8f016601046f3805680b7005401bc0370ee2008c05780c9007e12ac0d881310a722eec0f683c500b50326024878c8157000405540bd9c5e1e0202dc2d10b8e1b84331873b05d20b9c5e7808f04fa30f201bc023007e06c401b8d850ee2008c02d87bf065600fc01b81b10a72171c36b868d035a0fdc20780c71c5d00de3b880230a72016c3c080370f7e084434886df0b8d00de01181b101aa00da057c001004602ae0d88349007d00de011803f0362016c14b8cb512d608e42d48dbb006e155c11389dc8047016c01187c5026201243d782d108023b6437a8f690daa1b840b483c51772198c610808f04ae35fc61e405b80b61e12040c00109ba05bc6a98c331f1e34ec3f480db0746340426e816f0682020405980ab1bce36da055c4dd12ca3404815858f1a1a0e1c1c4810a81171c6c3b8401789ba005a032c0011abd008e0d887c50092008c0d887ae804702ac13c8589052e06c4168802300ca022c76e8f15015609e42e2856b0b2630dc42440ab9dba3082045c1b10e6220a454c87130e55019601182d1052e171c3618e4d0dc2198c1738257078a15041748169011e159c32d862e804714d42e386d50cae1b7435b82d11c9a07c415082a30b2e109c28a401d9bfe39140488f5a8003034c0118065000202f40818edb015602bc1c1801c800302f40118001011602ac00085b90bca16dc06488c7003a115c1368246819302f40118383015d007646f891d0b3a166c2db890f0a52007205ec02300021794064860d0179032681e8022817b008c0328103118e02ac2dc85b708ad02ae032802301fa02ac05e80c70192008c026806501d6040c00085e50b6e094c79a40c98156121c024855f0b72032473f80250ad61c8a064c06513f2008a05ec065017a008a055c065004602ac05ec10302b6008a055c0ab0046178c2f280c702be334c0328023020602ac2f185e5018e05640578023070636a4450890f084e246a055c023015602bc1c68065017a01242af8023000216e42f285b7036203ac3d78f351d823da205ec0f7004502ae0558065017a032408180228193245c7328782817b008c05083cd07e902ae03280230bc6040c26540658046000403288fd01170e342c7406580ca16dc2dd844111f901962dc85b70b7602bc1f6877112020cfc47b8217101215ac0124023804616842f282b9017a019405783ed07e20f2c01180010bc616e42ce859b0bca16dc2cf818911ba1ddc6d884a1136a01242338f1f00220a9c52480d8804702f4011845d07a2060c032800112aa058c1f68de10755008e0118065017a00042c7858907e209c419640238bca1684045859d0b3602ac29480bd0aae034c01182b68163143407840ab8002162403280af07e202f41e585a104ea02ac05881cf03f60cb42b5851a816302f405783cb00ca0fc405585a10bca0ada045c00101160194530858e811700042c4808b11e6083410388b920922342045c00101161622055c2772101022e10780ee80cb0194055886c80cb02f4032808b0156337448440ab817a00040bc8e70811702bc2dd85b90b6e1dc44048049017a019405583d50bc6167c5f484bb011501963b880bd090e16e42db85bb067e019472b80b106e60da4404890d09763d5c60488bc81631dc42dc85bb067e395c05e85b7016212ec22040ab8b7216ec19f80ab0ee102f606485b90b760cfc06480bd019a1dc41ba83690002039c2c4891101df080c10488e12092232a073c00111e5033600088eb041e242a064c0c9017a02bc00080cd01ce23c4107891e81cf0e0407780e7041e244421388a281cf000447684271139034e0008588819b247400088ef041e02f2064c0bd000223a41078900817b21b443780bd10c202bc0648381084e21aa064c5b70b76110406485bb0b6e11042dc833f10d21d141f5877107b60d2c68a8be91a5e00941bc40c98b7216ec1f68771067e019443840bd90ce03bc43640b1920a241c1b68868815f00042c7401d8a1a207a000c01d00021cea00ec5b90456079400e40ab92120dd448e406580ca39ac435406586ce0dbc434401d80ca08ac057801d0ee202c448c888b19a6413443889f1015502c600e87710b72) (q (ReplayFast.packedGroup 6 0x3f407580390892334c0ed824d0b0a00f41fa8f8b12d229743b88cc31e42003c001803f0fbe2e44410403f869a2e84585850b173d00f63b8846b096e1b9c01e89e70566297440587870a5e3d9a01ec0b30ee100e65ed80a1198630542d380f717921694161887500ca000c1f683e90096251401e8039007e298c2c48c5b03021774156403f8b46169c001826f036d00e660a85a3198621d45e4800f043e0c9c09d80391aad00f616185a7056e3544093821d01aa0c9c0094039800616140a88092806725b45b940258092003c3c24023804a003c3e2401b871e11643b84003800600cc2c3858f0af2326c16f801b093a028a00dc0330006161c03287a70036008c01c841714fa10d44cc4039800600cc2c385790b1e326c16f828f0abe31d435c808905861e9c041855d00be016c14a817b0576084c01c8058803700cc00185870af2163c64d82df051e157c63a86b901120b0c4ed87a7007a020c2ae805f00b6014414a817b0ba20aec00d8213007d00f6019800305861e9c14089db0d723dbc060403584f61dc2011c7a70af2008a019c0ab006600d201ccc150ba23d2c03080be802b14c400a40358e7a000c1bf858f00e21aec42280030f4e00e42d6803d00e201bc01a8a7d00c2019a038c0030b1e1cf435c8de51e560a440bd406f8f4e01bc1538091003101be3d38f4b0ce5019e0f282a712e100e63d380cd0e7a000c35c80391d9e3f942c78293013e00d40f287a70cea29f4030807f054e2b2c56980b1003101867b78f4b067d017e02d899118bd016e2fe860105be317a01cc01100121cf400187a703f200d401c8f2b1a26180416f858f108a016c1538c15086e30941a280be80b707944b84051834e0a9a01cc0350e7a02ac00186b907f2014416f82d70bf616340618f9f108a00e2028c0ab00061ae41fc85ff00a2004400482b700c23d02028c0030b1e00d439e82c105261aec04f8bbf0073004400687a7019a038453e8e1515863d2c788402399de20cc3b8400380061e9c79040038f4e02ac02882df00722fc4161800300461d6406488cf023a1b4414a85a70aba0aec2ff82130abe3d2c02cc01b007f1e042ed8081002a023403786b508c9008e01c82c300a20b7c055803f0da2008c2c280dd0c06169c4c8402380ca0b0c05582df17e211ac00180710f4e1624663855f04260164763802280b3157c3d385f50b9e008e040801b1e0a0234011846e807f02ac02882df007201940418601093a121201cc039010e01640474039806a1e9c02880870b120b7c02c80670bce02ac7ec83f918a6016c05185f500e201dc196817d0102006c00a807f05f2352402f81e719ce037c01c8f0f13da00fa033cfd900ee019c6a482f8810f014416f85850c0605d42d3807100ee021a02cc05105be01c403b80590b0a05d430185a7010f0cb415f8bf90129016602882df00b216f460a8fe11d8d019e16f80771822060c752405980a202ac7ec82df00ee019c2f38c110306016475240678da20e0c1c482df00e201dc6298c9100b200cc300832d057e012c6ef4059810e01dc6a4906480a302ac02880330e7901463d380ab212e1dc4028806700b2022403280cb1f0e1624052809b0142157c8318ac70426076404b80b90102006c00a852f0d5102e60ec87710f4e02ac2de8c151d8e338c05c81c3019d02e605580c90895025e03280ab1f0e026c56381d920c6084c16182cf0b12157c05080a501121dc43d385f700920abc38e80b9012e033e067878881733fe405c40cf82da3bcc06886a881971f6402440679fb222140538c4880a30b5c0288ab514d2303a02cc06700b21f64047c00f03ca0be202cc0ab07f2425c3b887a70102006c01a8059002a14bc03f8f0e80cf02ac1fc90970142317c03e8f8b019629a42fe801b00ce0b3416b85a30bb2033c782808e81ab0c4c648403d807a19d205fc71d017d034606b8978817f040c53e40b38e321c7c1358720815f322c07340ab8ba60122051c0830c01023e02c8025011e1ba204bc23d03d200e406a4093849240e463e4015802a2062046c0150119024600a8376811f005417d4081802a207a03fc01508ad01be00a882680cf00543ab405b802a1bb202cc0151e51012600a878a807f00543924025802a1db2011c0151365006e00a8822802f0ff43c040158092009400d80151d7e005a00dc0af0046171400d854303ca0a9c01f81fb1c6100fe057801b0a8617140128015054e0794011803f0b5a169c02d8e30807f0b1415b89ad057a25a413b812509c9006e0578543004a005405786bb18b6006c1128f9f108a26944af85c5007e0a9c4058994803702bc35d8c5b1f3e00944af8015058a0164011803f0b8a0adc15d81e5054e16ac09280190aa6155c4da84a506ae161444d80a30f71005600d801500fd011e047806e80370cbc02385c5054e009426e801b03a213fc05f8d3b11f202043d14047804a006c690810f1f1e33dc0594023804600942718e4514da05bc4f08c76804b0a5c0118091004600942e280d10046009400d833721920a5c1608023004a006c14e833709fe3dac0ea8092804b008c14b809101560fe414b82c10046009400d804706c6348414e8067090a04d40a282ff14e60b4c67b82d5212e0ec42c782f305ee282451e8dc3012e2d92049cd3b0b46138404985c90bce1c1a073c9830ee1) (ReplayFast.packedGroup 6 0x122030c7ab009101760298bc0800b0014024405b86b6022a02cc489091e204a01cc0491ec2012400780390efe01241528def0006018401c806d0f063d5c02e8049000601b43c180391eae0a94602868f0d5e016c3c680590e75018601c8b6d0f0901763d487af091a01aa02dc0a909f5016671d8921031a0b346cf404d9bde0122020cc49002d00e66588048805b01a4024401b8036034a014c35d011500360fc81f700ee0034070401b929a016c030400780922e9460a85a70b4a2f6c24185e717f600a4003800501fa31d42c78039114a26b2003c049003630542d28029005a179c007800717b611fc2d384830082397c1f483f1162201341768038809b01245d28bfb023d006e0248c150b4a00a4003802d001e2f6c2df848308fe2fec4cc8ac3003607a403e8c2b007100a60248c150b7e169c5d2801f090611fc2f38bfb009a2664014801b1b3201f46d4900318560b6a026c049001e079400f848317f611fc5d2806f009a010402c8393002a2b7202cc04917f6013402083f107d230542df85a30b4e007c2f388630d8e004402c85891b8a36dc15b40598092003c0f28f210b0a0be2020c049182a16fc020404d809200140268c751c7d01062c3839507ae33ba00dc049000a045c00d403b9986012201cc02d000e00e472f90510b1d00e602485e7049e003c016841b08fe00e47fc8943020e01f436880e0807301242f38007005a330c416801f08fe000c20d846b17f60cc401c83e9021e25a42c38a8300760874009403b80920e540758c150b4e000c31880c5022200ec55587828077000c3188a5d0092003c661800317f6202c2d9853100b242b41fd805c8073179c1278007105a00b420d8c9b043a06a2016c41d1b3610847118007005a012401880230dee007c2f38bfb000600e46618631162229340578011043e03cc3fb803b00b21f4a01dc04917f63bcc298824280632f6c024402d809210845ed8c150b7e00b407b8396805b03dc01a40078092002c0038cc3067210840168c8a800f001c210802d0075001e0248fb9090611fc003841b006201fc02086d1140901fe018807d809230542df803480770124005803b1986039a011c00f0091005e00b802280e301dc614406196aa29ec2238b4e80b3123c859405780b2015c030899c80b301644d1406f88561cfc0918115144d01ae0298c1280c7181430c4041996230aa00ac04902520052011c01f01b50056011808100c6008c04083370029008e020806b070e008c037807100fa35c42a385310e1501f65fd85310f8d01c6298880e80df008c00185311041008e035838717f6003c02083db0a8e008c00187ae80471e0c792802305a212ba035c04100d3003c00180630152216c424848d19621f546b88f590e62333c3b0404187da010403180a90f51016602c8b6480cf0d943b8406186d61dc202fc3dd0ee1016e1b4877080b30db43b8404380861dc2022c0450ee1015e1b7877080a70d343b8405188ce1e02025c3a30f0100fe0958780807b0e843c04033825a1e02015c47d0f01007e23d8780800b01445e4802b0b0a3fc400f8033182a2f6c2d280f7084200f47ab8004807b003c01e8051007e00ac2af801f000602842c28ff1006630545ed80f71792169421083ed08921d4c02c87d500d6216a019c0a10065007e028802b1fe21614050801f00670e3408184491c61007e0508bdb01d601440158ff1003e00cc0258cf11605012e02b850d027a2eb2019c05110ea00ac7f8858500a5007e02888751fe22f6c07b8c1500960b340758585007a000c4188053003e143401980579626109c529401f869e0d4459a8a65162a2914506825502e207bc056801f010a30fa029cb9f165e0814585404b87da284c3b840338b4e16941e68d1f093e25140d981830bce0712015c051006600ac02b803d182a16945e483ed04ba0fa40508bdb01ee00fc0288875009603ac02d800f03ca169c0018945170e2c6c02f80bb0a62014a02fc5a31fea017c03e81d712ca004c09d832680a7014c02fc0770299014e2d1800300fa259409d832709aa2c6c0eb801300a6214c296806880b7003c60a85a30b4a000c2f385891e42053435d8fb11a3e2c6c09d846110a601a414d80ba80af0144019802b10ea1dc429b8f66805721d4050838d0206013c44a802a80a3330c0818dee806721d401f803d1792003c050800300a20fb43b8804f089210f4016902d0ea6015c01980590faa0b4442d40598ee214f423681dd15ad015e6db858880a300142358f57086e082c5ed4005807a2f2400783db000600143b8838d184a3ae42d280f7084215740288f5f104213d43c1400590ea00f45e4800f01420f6c0018363009e1124004802d03ee001408187630aba014429e878300ae048c56e405789ea13c456e4051801e1ea2002c363000a0064564820106ce2b2a01fcbfb020602841c6804f001237bc0fb8875001e112407f8bc907b6000c160830706021614166843d086e3d5c3b88099026e00fc25787b0807f22f4564403d807242c40818bfa80730b0c5e4800f014200e41c68103086e015c3b884491bde3c8401e88bd1592026201ecbc900720e340818def10ea3c8405084490586334c127858500063f8401e8137021900f63b8809916aa0d9c5a5403981422f6c07b8bc9182a16942108cc310ea0194161800f0006))) (q (q (ReplayFast.packedGroup 5 0x17ac1508295013500063048d570586088400780990b5216ac2d182ed0001003e74286091aae088405085ab04290026004800700d6107a002c0e30009003607b8004801701fc002400981e600160268005006200346d480e901ca03b403680230012055400c400992e240fc4a44005809a00c4010804900120014011800b001e079410f8093129200ac018802301460a3c0148d1702ba3e2c00d8141028e0412007c049000a008c4b8800b83f207dc03d864d00222b0c02d4005806201f40248009004203e407f8023067e1e0c0028003008a013c005835d000a003c00180bd0c6201645aa806716950116007805f026201d404f80891eaa0d7c54980b1017a01640238a9a801300c403e802300923d5c02680b30012000c3bf878300e602143a884110d162ee434a8d7f091a017402240858e1235c402140738f621ebc0f88053081a1acc42b40098166013402480c70012006600c808503e21e0c3d880451ae21c2a004c04903f207dc039809500123b2a059c021006102c659c8067167501be003841e807300e403740af80720532056c0390be501266d28048814b066402440a3816e0122050c03918b5026e01c81b6813300e44b44097807236da04ac03917b1024e6c98048812327bc024408f846e0122046c7c90091022e01c8f9e811300e46f34087984a0122042cdf10091020e5d2804881033054024407f8b9a012203cc5bf0091018e219804880af00e43df405580721d9a022c0390ed5010e01c8768805f00e439b4027885e0122010c43f0091003e0248eb9009200e403c80190042003c03d8075089226740138b5117d20f541eb8b5b16ce15141308969167a01fc329804500862c9469f8c610526186402a8a02804f008400780750892015a007c049001e01240108031086e364410f81e5168e0d641158b5101160c2c07680f919a603fc0178a591476280c54b81e9015a009c69981bf00c501fe018817102ce29640748a9680f301240108def1d310086024800f009200e4566802100fe2674018843d0e7e09441048019164a099c14980031eaa01e4091407f809200c421b80ed01f2334c07f8a5914762a5c0568ad9168e280c825894a80432b340108b2500fe092413681fd003101fe66982091339008602480310042280c669824504a2006413380371bde07d40e1801100510086024822b159a00c40108def051e0a1c03f80ed01f203fc4a1804f14b228ec54b8b470012002c0568d3303ea0d7430c801916a20c2c0e0407f809200c421b8251003207d40088b9b005101e62468b62808301e403a807b0796010203ec437009101b621e804880d72e2c02440698252) (ReplayFast.packedGroup 4 0x20c00b400f80c6001c03280810b4e020c85c800f03ca3c8417c401180c6001c00c8fb9083a0cc420f80b50026020400581530106168c03288cf200601dc0088017836602ba008c2270aad002e00880d9002e00cc01f8ff70016018c1c9833906620e5478f8cbd1395002e008801701b2007c00d80210016006400e807d0839007601182ea8017006420f800b142e00dc2c482ab1c1a007200dc011002e00f40258f2c80230044020801b004301f401a401b80c6265a008c019003e0044161801b00a23fdc0018f5500e22374010806307263ee41988f0b01be153c05740219fee0fd40c3808f1e15006e01f8003094d004600189450b4e004200cc5a5002301f4040400f8142022c64e82be801301f40044001800201e401d8061014a021c03e855d1eae003c00882d10f121e0c2ac8eb480233d5c02b875107ee1e2405484f2801f0004030803b00fa3d5c2af804305a21e0c60e84ae80031e1c00785610a0e17ac2af87890046010c0088bf50f0612340568f210a622c640388001015d004600785610f12157c01180430bd60044000802e8023014c2f6400f8ac21e24007822b05a2141c2af8f21015e162413282690aaa3fdc04e400f85a215842af87890b12161c13c80a705ce197c32c800f00461d042838f21012e2d0a007c589050e)) (q (ReplayFast.packedGroup 3 0x21c03c808d000a3d5c05480a50f122db45f5400580d20014004847f100600140118091004e00646cd8007158634d2003c0050016024400680091f1a009c00c8d9b002a2b740038baf1fe23942003c00508fe008c0558065000d002e23f802300123e3401380191b360054055806503ca161456e8baf000f000409140058032001403e800d00dd0016002800b0046000c467800700ca01f4016803903ca2b72003c07d000d001600c8063000e10741988005072a2a0c2c340058012018c0038019083e0204002841d0016054c04186310b4600441f8800f0316004c2ab82a9006d004e0088063000e0fc4007807700ca) (ReplayFast.packedGroup 0 0x2500061e34274800100aa001478086fb0d5a11c43c3400580f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25217 : (runProg 6 (evenMask 217) (s25217,get4 s25217 0) p25217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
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
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h44 h64 h76 h84 h90 h91 h93 h102 h107 h116 h118 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4269 u26 26) u38 38) u90 90) u102 102)
  have u67 := (R (R (R (R Z4270 u26 26) u38 38) u90 90) u102 102)
  have u5 := (R (R (R (R Z4271 u26 26) u38 38) u90 90) u102 102)
  have u69 := (R (R (R (R Z4272 u26 26) u38 38) u90 90) u102 102)
  have u27 := (R (R (R (R (R Z5316 u26 26) u38 38) u90 90) u91 91) u102 102)
  have u43 := (R (R (R (R (R Z5364 u26 26) u38 38) u90 90) u102 102) u107 107)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25217 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5710 u38 38) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z974 20),(R Z6990 u116 116),(R u20 Z974 20),(R u20 Z974 20)⟩,(R u121 Z2119 121),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 Z335 7),Z6066,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u20 Z1193 20),(R (R Z7360 u28 28) u116 116),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u126 Z2390 126),Z3690⟩,⟨⟨(R u76 Z591 76),(R (R Z6562 u28 28) u116 116),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1655 u128 128),Z7598,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R (R Z2608 u116 116) u118 118),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R u71 Z745 71),(R Z6816 u116 116),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1849,(R (R Z7792 u44 44) u116 116),Z1849,Z1849⟩,Z2866,(R (R (R (R Z5365 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5746 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1058 93),(R Z7072 u28 28),(R u93 Z1058 93),(R u93 Z1058 93)⟩,Z2186,Z3378⟩,⟨⟨(R u71 Z367 71),(R Z6218 u44 44),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z7466 u116 116),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,(R Z2449 u107 107),Z3759⟩,⟨⟨(R u93 Z631 93),(R Z6710 u116 116),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1701 65),Z7668,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2658,(R (R Z5007 u38 38) u102 102)⟩,⟨⟨Z788,(R Z6845 u28 28),Z788,Z788⟩,⟨Z1908,(R Z7829 u44 44),Z1908,Z1908⟩,(R u121 Z2953 121),(R (R Z5397 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,Z5830,Z141,Z141⟩,⟨Z1113,(R Z7156 u116 116),Z1113,Z1113⟩,(R Z2289 u107 107),Z3469⟩,⟨⟨(R u65 Z430 65),Z6374,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z7518 u44 44),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,Z2491,Z3821⟩,⟨⟨Z682,(R Z6746 u116 116),Z682,Z682⟩,⟨(R Z1760 u102 102),(R (R Z7739 u28 28) u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2719,(R (R Z5202 u26 26) u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z6874 u44 44),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1995 7),(R u121 Z3055 121),(R (R Z5600 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z5962,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u7 Z1148 7),(R Z7276 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2342 u125 125),Z3618⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R Z6442 u116 116),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R Z1604 u91 91),(R Z7566 u116 116),(R Z1604 u91 91),(R Z1604 u91 91)⟩,(R u121 Z2542 121),Z3864⟩,⟨⟨Z705,Z6795,Z705,Z705⟩,⟨(R (R Z1817 u67 67) u107 107),(R (R Z7759 u28 28) u44 44),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,Z2836,Z5298⟩,⟨⟨Z909,(R Z6922 u28 28),Z909,Z909⟩,(R (R Z2053 u38 38) u56 56),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z5659 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5715 u38 38) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z982 20),(R (R Z6999 u28 28) u116 116),(R u20 Z982 20),(R u20 Z982 20)⟩,Z2136,Z3321⟩,⟨⟨(R u7 Z339 7),Z6090,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1217 120),(R Z7409 u116 116),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u43 Z2402 43),Z3696⟩,⟨⟨(R u76 Z595 76),(R Z6614 u44 44),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1659,Z7613,Z1659,Z1659⟩,Z2619,(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R u71 Z751 71),Z6830,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1857,(R Z7799 u44 44),Z1857,Z1857⟩,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R (R (R Z5369 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5769,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1072 u69 69),Z7086,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R (R (R u43 Z2210 43) u44 44) u59 59),Z3385⟩,⟨⟨Z386,Z6294,Z386,Z386⟩,⟨(R u93 Z1475 93),(R Z7483 u44 44),(R u93 Z1475 93),(R u93 Z1475 93)⟩,(R Z2453 u107 107),Z3775⟩,⟨⟨Z638,Z6717,Z638,Z638⟩,⟨Z1712,(R Z7694 u28 28),Z1712,Z1712⟩,(R Z2663 u116 116),Z5034⟩,⟨⟨(R u76 Z795 76),Z6853,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1920 u69 69) u102 102),(R (R Z7844 u44 44) u116 116),(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,(R u121 Z2961 121),(R (R Z5403 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5838,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1125 u118 118),Z7189,(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2313,Z3475⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z6390,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u126 Z1542 126),(R Z7523 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2501 u128 128),Z3830⟩,⟨⟨Z687,(R Z6762 u116 116),Z687,Z687⟩,⟨(R Z1764 u102 102),(R (R Z7744 u28 28) u44 44),(R Z1764 u102 102),(R Z1764 u102 102)⟩,Z2744,(R (R Z5207 u26 26) u90 90)⟩,⟨⟨(R u65 Z843 65),(R (R Z6879 u44 44) u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2010 71),(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R Z5604 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5998,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),Z7293,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2347 u125 125),Z3635⟩,⟨⟨(R u76 Z579 76),(R Z6494 u28 28),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7581,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2560,Z3874⟩,⟨⟨(R u7 Z714 7),(R Z6802 u44 44),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1822,(R (R Z7763 u28 28) u44 44),Z1822,Z1822⟩,(R Z2850 u56 56),(R (R Z5346 u26 26) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6932,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u120 Z2062 120),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z5670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5736 u38 38) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z7054,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,(R Z2162 u44 44),Z3352⟩,⟨⟨(R u7 Z343 7),(R Z6130 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u120 Z1228 120),(R Z7421 u116 116),(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2429,Z3713⟩,⟨⟨Z599,(R Z6646 u116 116),Z599,Z599⟩,⟨(R u1 Z1669 1),(R Z7625 u116 116),(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R Z2634 u59 59),Z4979⟩,⟨⟨Z774,(R Z6837 u116 116),Z774,Z774⟩,⟨(R Z1867 u116 116),(R Z7812 u44 44),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u57 Z2937 57),(R (R Z5376 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5781,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,(R Z7097 u28 28),Z1088,Z1088⟩,(R u76 Z2281 76),Z3412⟩,⟨⟨(R u1 Z398 1),(R Z6334 u44 44),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1485 93),Z7492,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2477 u44 44) u64 64),Z3782⟩,⟨⟨Z652,(R Z6729 u116 116),Z652,Z652⟩,⟨Z1740,(R Z7716 u116 116),Z1740,Z1740⟩,(R u20 Z2670 20),Z5042⟩,⟨⟨Z799,Z6858,Z799,Z799⟩,⟨Z1977,(R Z7852 u116 116),Z1977,Z1977⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z5411 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5846,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1129,(R Z7217 u28 28),Z1129,Z1129⟩,Z2323,Z3522⟩,⟨⟨Z473,Z6406,Z473,Z473⟩,⟨(R u27 Z1560 27),(R Z7528 u28 28),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2506 u128 128),Z3840⟩,⟨⟨Z695,Z6779,Z695,Z695⟩,⟨(R u43 Z1782 43),(R Z7749 u28 28),(R u43 Z1782 43),(R u43 Z1782 43)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z5262 u38 38) u102 102)⟩,⟨⟨(R u65 Z851 65),Z6888,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2018 71),(R (R Z3119 u116 116) u128 128),Z5633⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6022 u116 116),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),Z7300,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u62 Z2358 62),Z3651⟩,⟨⟨(R u76 Z583 76),Z6522,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1635,(R Z7589 u28 28),Z1635,Z1635⟩,Z2579,Z3878⟩,⟨⟨(R u7 Z722 7),Z6807,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1830,(R (R Z7768 u28 28) u116 116),Z1830,Z1830⟩,(R u120 Z2855 120),(R (R (R (R Z5352 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u27 (R u20 Z926 20) 27),Z6939,(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,(R u120 Z2075 120),(R (R Z3233 u59 59) u64 64),Z5692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5741 u38 38) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1049 u5 5) u29 29),Z7061,(R (R Z1049 u5 5) u29 29),(R (R Z1049 u5 5) u29 29)⟩,Z2177,Z3372⟩,⟨⟨(R u71 Z363 71),(R Z6162 u116 116),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z7449 u28 28) u44 44),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2437,Z3733⟩,⟨⟨(R (R Z625 u5 5) u29 29),(R Z6682 u116 116),(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,⟨(R u65 Z1694 65),(R Z7630 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2651,(R (R Z5002 u38 38) u102 102)⟩,⟨⟨Z782,(R Z6841 u28 28),Z782,Z782⟩,⟨Z1871,(R Z7823 u44 44),Z1871,Z1871⟩,(R (R u57 Z2948 57) u59 59),(R (R Z5381 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5818,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,(R Z7126 u116 116),Z1105,Z1105⟩,Z2285,Z3445⟩,⟨⟨(R u65 Z422 65),Z6358,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u93 Z1496 93) u125 125),Z7498,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,Z2484,Z3801⟩,⟨⟨Z663,Z6737,Z663,Z663⟩,⟨Z1753,(R Z7733 u28 28),Z1753,Z1753⟩,Z2680,(R (R Z5196 u26 26) u90 90)⟩,⟨⟨(R u76 Z803 76),Z6864,(R u76 Z803 76),(R u76 Z803 76)⟩,(R u7 Z1987 7),(R u126 (R u121 Z2996 121) 126),Z5592⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z5855,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u7 Z1141 7),(R Z7252 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2332,Z3575⟩,⟨⟨Z484,Z6418,Z484,Z484⟩,⟨Z1588,(R Z7559 u116 116),Z1588,Z1588⟩,(R u57 Z2518 57),Z3860⟩,⟨⟨Z701,Z6786,Z701,Z701⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z7753 u28 28),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u62 Z2777 62),Z5273⟩,⟨⟨Z864,(R Z6897 u44 44),Z864,Z864⟩,(R u71 Z2023 71),(R u62 (R u57 Z3129 57) 62),Z5645⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6046,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R Z7354 u28 28),Z1182,Z1182⟩,(R u126 Z2377 126),Z3665⟩,⟨⟨(R u76 Z587 76),(R Z6542 u28 28),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1643,(R (R Z7593 u28 28) u44 44),Z1643,Z1643⟩,Z2585,Z3882⟩,⟨⟨(R u71 Z736 71),Z6811,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1843 u44 44),(R Z7780 u116 116),(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u120 Z2859 120),(R (R Z5358 u26 26) u90 90)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z6960,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,(R u57 Z2089 57),Z3256,Z5700⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5711 u38 38) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z976 20),(R Z6996 u28 28),(R u20 Z976 20),(R u20 Z976 20)⟩,(R u121 Z2126 121),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z336 7),Z6070,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1206 u56 56),Z7378,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u126 Z2393 126),Z3691⟩,⟨⟨(R u76 Z592 76),(R Z6566 u28 28),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1656 u128 128),(R Z7601 u44 44),(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R Z2611 u118 118),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R u71 Z746 71),Z6817,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1851,(R Z7794 u116 116),Z1851,Z1851⟩,Z2877,(R (R (R (R Z5366 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5748 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1060 93),Z7074,(R u93 Z1060 93),(R u93 Z1060 93)⟩,Z2187,Z3380⟩,⟨⟨(R u71 Z368 71),(R Z6226 u116 116),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z7469,(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩,(R Z2450 u107 107),Z3760⟩,⟨⟨Z632,Z6713,Z632,Z632⟩,⟨(R u65 Z1703 65),(R Z7690 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2660 u116 116),(R (R Z5008 u38 38) u102 102)⟩,⟨⟨(R u76 Z790 76),(R (R Z6846 u28 28) u116 116),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1911,(R Z7830 u116 116),Z1911,Z1911⟩,(R u121 Z2955 121),(R (R Z5398 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u20 Z157 20),Z5831,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1114,(R Z7165 u116 116),Z1114,Z1114⟩,Z2295,Z3470⟩,⟨⟨(R u65 Z431 65),Z6378,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z7520 u116 116),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,Z2493,Z3823⟩,⟨⟨Z683,Z6757,Z683,Z683⟩,⟨(R Z1761 u102 102),(R Z7741 u28 28),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2735,(R (R Z5203 u26 26) u90 90)⟩,⟨⟨(R u1 Z817 1),Z6875,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1996 7),(R (R Z3069 u91 91) u107 107),(R (R Z5601 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z5970,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u7 Z1149 7),(R Z7285 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2344 u125 125),Z3619⟩,⟨⟨(R u76 Z575 76),Z6446,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1606,(R Z7568 u28 28),Z1606,Z1606⟩,(R u121 Z2544 121),Z3866⟩,⟨⟨(R u7 Z707 7),(R Z6796 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1818,(R Z7760 u28 28),Z1818,Z1818⟩,Z2838,Z5299⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6924,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R (R Z2054 u38 38) u56 56),(R u126 Z3205 126),(R (R Z5661 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5725 u38 38) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z983 20),(R Z7020 u116 116),(R u20 Z983 20),(R u20 Z983 20)⟩,(R Z2157 u44 44),Z3326⟩,⟨⟨(R u7 Z340 7),(R Z6094 u116 116),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,Z7412,Z1222,Z1222⟩,Z2404,Z3707⟩,⟨⟨(R u76 Z596 76),(R Z6622 u116 116),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u1 Z1663 1),(R Z7614 u44 44),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2620,(R (R Z4947 u26 26) u90 90)⟩,⟨⟨Z754,Z6831,Z754,Z754⟩,⟨Z1859,(R Z7801 u116 116),Z1859,Z1859⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R (R (R Z5371 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5774,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,Z7092,Z1076,Z1076⟩,(R (R (R u43 Z2213 43) u44 44) u59 59),Z3386⟩,⟨⟨Z387,(R Z6310 u28 28),Z387,Z387⟩,⟨(R u93 Z1479 93),(R (R Z7484 u44 44) u116 116),(R u93 Z1479 93),(R u93 Z1479 93)⟩,Z2454,Z3776⟩,⟨⟨(R u93 Z641 93),Z6718,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1726,(R (R Z7695 u28 28) u116 116),Z1726,Z1726⟩,(R Z2664 u116 116),Z5036⟩,⟨⟨(R u76 Z796 76),(R Z6854 u116 116),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1921 u69 69) u102 102),(R Z7846 u116 116),(R (R Z1921 u69 69) u102 102),(R (R Z1921 u69 69) u102 102)⟩,(R u121 Z2962 121),(R (R Z5404 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5841,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1126 u118 118),(R Z7205 u28 28),(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2316,Z3512⟩,⟨⟨(R Z462 u12 12),(R Z6394 u116 116),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1546 126),(R Z7524 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2503 u128 128),Z3833⟩,⟨⟨Z689,Z6764,Z689,Z689⟩,⟨Z1765,(R Z7745 u28 28),Z1765,Z1765⟩,Z2757,(R (R Z5236 u38 38) u102 102)⟩,⟨⟨(R u65 Z845 65),(R Z6881 u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2012 71),(R (R (R (R Z3094 u28 28) u44 44) u59 59) u64 64),(R (R Z5606 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6002,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),Z7294,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2348,Z3642⟩,⟨⟨(R u76 Z580 76),Z6502,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z7584 u44 44),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2572,Z3875⟩,⟨⟨(R u7 Z716 7),Z6803,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1824,(R (R (R Z7764 u28 28) u44 44) u116 116),Z1824,Z1824⟩,(R u120 Z2852 120),(R (R Z5347 u26 26) u90 90)⟩,⟨⟨(R Z915 u90 90),Z6933,(R Z915 u90 90),(R Z915 u90 90)⟩,(R u120 Z2064 120),Z3211,Z5680⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5737 u38 38) u102 102),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1023,Z7055,Z1023,Z1023⟩,Z2164,Z3353⟩,⟨⟨(R u7 Z344 7),Z6138,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1229 u84 84),(R Z7434 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2430,Z3715⟩,⟨⟨(R (R Z620 u5 5) u29 29),Z6650,(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,⟨(R u1 Z1672 1),(R Z7627 u44 44),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2635 u59 59),(R (R Z4980 u38 38) u102 102)⟩,⟨⟨Z778,Z6838,Z778,Z778⟩,⟨(R Z1868 u116 116),(R (R Z7813 u44 44) u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u57 Z2942 57),(R (R Z5377 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5784,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,Z7098,Z1095,Z1095⟩,Z2282,Z3415⟩,⟨⟨(R u65 Z415 65),(R Z6342 u116 116),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1487 93),Z7494,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R Z2480 u44 44) u64 64),Z3784⟩,⟨⟨Z653,Z6732,Z653,Z653⟩,⟨Z1741,(R Z7727 u44 44),Z1741,Z1741⟩,Z2674,Z5046⟩,⟨⟨Z800,(R Z6859 u44 44),Z800,Z800⟩,(R u7 Z1981 7),(R u62 (R u57 Z2970 57) 62),(R (R Z5417 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z5848,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨(R u7 Z1132 7),(R Z7223 u44 44),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2325,Z3525⟩,⟨⟨(R u76 Z477 76),(R Z6409 u28 28),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u93 Z1581 93),(R (R Z7529 u28 28) u116 116),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2507,Z3854⟩,⟨⟨Z696,Z6780,Z696,Z696⟩,⟨(R Z1788 u3 3),(R (R Z7750 u28 28) u44 44),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z5263 u38 38) u102 102)⟩,⟨⟨(R u65 Z853 65),Z6890,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2019 71),(R Z3120 u128 128),Z5636⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6030,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R Z7303 u44 44),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u62 Z2360 62),Z3658⟩,⟨⟨(R u76 Z584 76),(R Z6526 u116 116),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1637,(R Z7590 u28 28),Z1637,Z1637⟩,Z2581,Z3879⟩,⟨⟨(R u7 Z723 7),(R Z6808 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1831,(R Z7772 u44 44),Z1831,Z1831⟩,(R u120 Z2856 120),(R (R Z5353 u26 26) u90 90)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z6942 u44 44),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,(R u120 Z2076 120),(R (R Z3234 u59 59) u64 64),Z5693⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5742 u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1051 93),(R Z7064 u44 44),(R u93 Z1051 93),(R u93 Z1051 93)⟩,Z2180,Z3373⟩,⟨⟨(R u71 Z364 71),Z6178,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u27 Z1353 27),(R Z7450 u28 28),(R u27 Z1353 27),(R u27 Z1353 27)⟩,Z2441,Z3735⟩,⟨⟨Z626,(R Z6690 u44 44),Z626,Z626⟩,⟨(R u65 Z1695 65),Z7631,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2652,(R (R Z5004 u38 38) u102 102)⟩,⟨⟨(R Z783 u12 12),(R Z6842 u28 28),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1893 u5 5) u38 38),Z7824,(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,(R u121 Z2949 121),(R (R Z5391 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5819,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1107,(R Z7132 u28 28),Z1107,Z1107⟩,(R u76 Z2286 76),Z3446⟩,⟨⟨(R u65 Z424 65),(R Z6362 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z7499 u116 116),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,Z2485,Z3803⟩,⟨⟨(R Z675 u30 30),Z6739,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1754,(R Z7734 u28 28),Z1754,Z1754⟩,(R u20 Z2681 20),(R (R (R (R Z5197 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z804,(R Z6865 u44 44),Z804,Z804⟩,(R u7 Z1990 7),(R u126 (R u121 Z2997 121) 126),Z5593⟩⟩,⟨⟨⟨Z287,Z5856,Z287,Z287⟩,⟨(R u7 Z1143 7),(R (R Z7255 u28 28) u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2334,Z3613⟩,⟨⟨(R Z491 u90 90),Z6422,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1589,(R Z7561 u44 44),Z1589,Z1589⟩,(R u121 Z2535 121),Z3861⟩,⟨⟨Z702,Z6788,Z702,Z702⟩,⟨(R Z1814 u67 67),(R Z7754 u28 28),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u62 Z2781 62),Z5285⟩,⟨⟨(R u20 Z868 20),(R Z6899 u116 116),(R u20 Z868 20),(R u20 Z868 20)⟩,Z2030,(R u62 (R u57 Z3130 57) 62),Z5652⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6050,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z1183 20),(R Z7355 u28 28),(R u20 Z1183 20),(R u20 Z1183 20)⟩,(R u126 Z2380 126),Z3666⟩,⟨⟨(R u76 Z588 76),(R Z6550 u28 28),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1646,(R Z7594 u28 28),Z1646,Z1646⟩,Z2586,Z3883⟩,⟨⟨(R u71 Z739 71),Z6813,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1845,Z7781,Z1845,Z1845⟩,(R u120 Z2860 120),(R (R Z5361 u26 26) u90 90)⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z6961 u28 28),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,(R u57 (R u43 Z2095 43) 57),Z3257,Z5701⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5712 u38 38) u102 102),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u20 Z977 20),(R (R Z6997 u28 28) u44 44),(R u20 Z977 20),(R u20 Z977 20)⟩,(R u121 Z2128 121),Z3317⟩,⟨⟨(R u7 Z337 7),Z6078,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,Z7398,Z1210,Z1210⟩,(R Z2396 u102 102),Z3692⟩,⟨⟨(R u76 Z593 76),Z6602,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1657 u128 128),Z7602,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R (R Z2612 u116 116) u118 118),(R (R Z4940 u26 26) u90 90)⟩,⟨⟨(R u71 Z748 71),Z6822,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1853,(R Z7796 u116 116),Z1853,Z1853⟩,(R u120 Z2914 120),(R (R (R (R Z5367 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5752 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1064 93),Z7075,(R u93 Z1064 93),(R u93 Z1064 93)⟩,Z2188,Z3382⟩,⟨⟨(R u71 Z369 71),Z6238,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u76 Z1439 76),(R Z7472 u116 116),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2451,Z3762⟩,⟨⟨(R u93 Z635 93),Z6715,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1704 65),(R Z7692 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2661 u116 116),(R (R Z5010 u38 38) u102 102)⟩,⟨⟨(R u76 Z791 76),Z6849,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1914,Z7831,Z1914,Z1914⟩,(R u121 Z2956 121),(R (R Z5399 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z5834,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1116,(R (R Z7168 u44 44) u116 116),Z1116,Z1116⟩,Z2304,Z3471⟩,⟨⟨Z436,Z6382,Z436,Z436⟩,⟨(R u126 (R u93 Z1536 93) 126),Z7521,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,Z2495,Z3824⟩,⟨⟨Z684,Z6759,Z684,Z684⟩,⟨Z1762,(R Z7742 u28 28),Z1762,Z1762⟩,Z2740,(R (R Z5204 u26 26) u90 90)⟩,⟨⟨(R u1 Z823 1),(R Z6876 u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1997 7),Z3071,(R (R Z5602 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z5974,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u71 Z1158 71),(R (R Z7288 u44 44) u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2345 u125 125),Z3620⟩,⟨⟨(R u76 Z576 76),(R Z6454 u28 28),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1614,(R Z7578 u28 28),Z1614,Z1614⟩,(R u121 Z2550 121),Z3868⟩,⟨⟨(R u7 Z710 7),Z6799,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1819,(R (R Z7761 u28 28) u116 116),Z1819,Z1819⟩,(R Z2846 u56 56),(R (R Z5340 u26 26) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6925,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R Z2055 u56 56),(R u126 Z3206 126),(R (R Z5662 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5732 u38 38) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z986 20),(R (R Z7032 u44 44) u116 116),(R u20 Z986 20),(R u20 Z986 20)⟩,(R Z2159 u44 44),Z3341⟩,⟨⟨(R u7 Z341 7),Z6098,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 Z1223 120),(R Z7413 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u43 Z2407 43),Z3708⟩,⟨⟨(R u76 Z597 76),Z6634,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u1 Z1666 1),Z7615,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2623,(R (R Z4950 u26 26) u90 90)⟩,⟨⟨Z758,Z6832,Z758,Z758⟩,⟨Z1862,(R Z7808 u44 44),Z1862,Z1862⟩,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R (R (R Z5372 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5777,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,(R Z7093 u116 116),Z1079,Z1079⟩,Z2279,Z3388⟩,⟨⟨(R u1 Z389 1),Z6318,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 Z1481 93),Z7490,(R u93 Z1481 93),(R u93 Z1481 93)⟩,Z2463,Z3778⟩,⟨⟨(R u93 Z644 93),Z6720,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1734 u38 38),(R Z7703 u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2668,Z5040⟩,⟨⟨(R u76 Z797 76),Z6855,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1922 u69 69) u102 102),(R (R Z7849 u44 44) u116 116),(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,(R u121 Z2963 121),(R (R Z5406 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z5842,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1127 u118 118),(R Z7211 u44 44),(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2318,Z3517⟩,⟨⟨(R u76 Z467 76),Z6398,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1553,(R Z7526 u28 28),Z1553,Z1553⟩,(R Z2504 u128 128),Z3835⟩,⟨⟨Z692,(R Z6769 u28 28),Z692,Z692⟩,⟨(R u43 Z1773 43),(R (R Z7746 u28 28) u116 116),(R u43 Z1773 43),(R u43 Z1773 43)⟩,Z2758,(R (R Z5247 u38 38) u102 102)⟩,⟨⟨(R u65 Z847 65),(R Z6883 u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2013 71),Z3107,(R (R Z5607 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z6014 u44 44),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R Z7297 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u62 Z2351 62),Z3644⟩,⟨⟨(R u76 Z581 76),Z6506,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7586 u116 116),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2573,Z3876⟩,⟨⟨(R u7 Z719 7),(R Z6804 u116 116),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1825,(R (R Z7765 u28 28) u44 44),Z1825,Z1825⟩,(R u120 Z2853 120),(R (R Z5350 u26 26) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6936 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u120 Z2073 120),Z3231,Z5686⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5738 u38 38) u102 102),Z35,Z35⟩,⟨(R (R Z1044 u5 5) u29 29),(R Z7058 u28 28),(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,Z2171,Z3355⟩,⟨⟨(R u71 Z361 71),Z6150,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,(R Z7442 u116 116),Z1235,Z1235⟩,Z2431,Z3716⟩,⟨⟨(R Z621 u5 5),(R Z6666 u116 116),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u65 Z1689 65),(R (R Z7628 u44 44) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2637 u59 59),(R (R Z4991 u38 38) u102 102)⟩,⟨⟨(R Z779 u12 12),(R Z6839 u28 28),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1869 u116 116),(R Z7814 u44 44),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u57 Z2945 57),(R (R Z5378 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5788,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,Z7104,Z1103,Z1103⟩,(R u76 Z2283 76),Z3441⟩,⟨⟨(R u65 Z418 65),Z6350,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1490 93),Z7496,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2481,Z3787⟩,⟨⟨Z654,Z6733,Z654,Z654⟩,⟨Z1746,(R (R Z7728 u44 44) u116 116),Z1746,Z1746⟩,(R u20 Z2675 20),Z5050⟩,⟨⟨(R u76 Z801 76),(R Z6861 u116 116),(R u76 Z801 76),(R u76 Z801 76)⟩,(R u7 Z1984 7),(R u62 (R u57 Z2971 57) 62),(R (R Z5587 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z5849,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨(R u7 Z1137 7),(R Z7225 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2326,Z3550⟩,⟨⟨(R u76 Z479 76),(R Z6410 u28 28),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u93 Z1582 93),(R Z7535 u44 44),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u57 Z2509 57),Z3858⟩,⟨⟨Z699,Z6782,Z699,Z699⟩,⟨Z1794,(R Z7751 u28 28),Z1794,Z1794⟩,(R (R Z2769 u118 118) u125 125),(R (R Z5264 u38 38) u102 102)⟩,⟨⟨(R u65 Z856 65),(R Z6891 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2021 71),(R (R Z3123 u116 116) u128 128),Z5638⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6038,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),Z7321,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u62 Z2364 62),Z3661⟩,⟨⟨(R u76 Z585 76),(R Z6534 u28 28),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1638,(R Z7591 u28 28),Z1638,Z1638⟩,Z2582,Z3880⟩,⟨⟨(R u7 Z725 7),Z6809,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1834,Z7777,Z1834,Z1834⟩,(R u120 Z2857 120),(R (R Z5356 u26 26) u90 90)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6946,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R Z2078 u102 102),Z3254,Z5696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5743 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1054 93),Z7068,(R u93 Z1054 93),(R u93 Z1054 93)⟩,Z2183,Z3375⟩,⟨⟨(R u71 Z365 71),Z6190,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u27 Z1355 27),(R (R Z7451 u28 28) u116 116),(R u27 Z1355 27),(R u27 Z1355 27)⟩,Z2443,Z3737⟩,⟨⟨(R u93 Z628 93),(R (R Z6694 u44 44) u116 116),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1698 65),(R Z7632 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2656,(R (R Z5005 u38 38) u102 102)⟩,⟨⟨(R u76 Z785 76),(R Z6843 u28 28),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1894 u5 5) u38 38),(R Z7825 u116 116),(R (R Z1894 u5 5) u38 38),(R (R Z1894 u5 5) u38 38)⟩,(R u121 Z2951 121),(R (R Z5392 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5821,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R (R Z7135 u28 28) u116 116),Z1108,Z1108⟩,(R u76 Z2287 76),Z3449⟩,⟨⟨(R u65 Z427 65),Z6366,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u93 Z1498 93) u125 125),Z7500,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,Z2487,Z3805⟩,⟨⟨(R Z676 u30 30),Z6741,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1758,(R Z7736 u28 28),Z1758,Z1758⟩,(R u20 Z2682 20),(R (R Z5200 u26 26) u90 90)⟩,⟨⟨Z808,Z6866,Z808,Z808⟩,(R u7 Z1992 7),(R u121 Z3045 121),Z5596⟩⟩,⟨⟨⟨Z290,Z5858,Z290,Z290⟩,⟨(R u7 Z1145 7),(R Z7261 u44 44),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2336,Z3615⟩,⟨⟨(R u43 (R u27 Z509 27) 43),Z6426,(R u43 (R u27 Z509 27) 43),(R u43 (R u27 Z509 27) 43)⟩,⟨(R u93 Z1594 93),(R (R Z7562 u44 44) u116 116),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u121 Z2538 121),Z3862⟩,⟨⟨Z703,(R Z6791 u116 116),Z703,Z703⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z7755 u28 28) u44 44),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u62 Z2790 62),Z5291⟩,⟨⟨(R u20 Z877 20),Z6918,(R u20 Z877 20),(R u20 Z877 20)⟩,Z2035,(R u62 Z3181 62),(R (R Z5653 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6054,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1184,(R (R Z7358 u28 28) u44 44),Z1184,Z1184⟩,(R u126 Z2384 126),Z3668⟩,⟨⟨(R u76 Z589 76),(R (R Z6554 u28 28) u44 44),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1649,(R (R Z7595 u28 28) u116 116),Z1649,Z1649⟩,Z2596,Z3885⟩,⟨⟨(R u71 Z740 71),(R Z6814 u44 44),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1846,(R Z7789 u116 116),Z1846,Z1846⟩,Z2862,(R (R Z5362 u26 26) u90 90)⟩,⟨⟨(R u20 Z971 20),Z6968,(R u20 Z971 20),(R u20 Z971 20)⟩,(R u121 Z2115 121),(R (R Z3258 u125 125) u128 128),Z5707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5713 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z980 20),(R Z6998 u28 28),(R u20 Z980 20),(R u20 Z980 20)⟩,(R Z2131 u107 107),Z3319⟩,⟨⟨(R u7 Z338 7),Z6082,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 Z1212 120),(R Z7401 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2401,Z3694⟩,⟨⟨(R u76 Z594 76),Z6610,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1658 u128 128),(R Z7603 u116 116),(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2613,(R (R (R (R Z4941 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u71 Z749 71),(R Z6829 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1855,Z7798,Z1855,Z1855⟩,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R (R (R Z5368 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5766,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1067 93),(R Z7078 u44 44),(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R u43 Z2207 43),Z3384⟩,⟨⟨(R u71 Z370 71),(R Z6286 u116 116),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z7481 u116 116),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,(R Z2452 u107 107),Z3763⟩,⟨⟨(R u93 Z637 93),Z6716,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1706,(R (R Z7693 u28 28) u44 44),Z1706,Z1706⟩,(R Z2662 u116 116),Z5015⟩,⟨⟨Z794,Z6851,Z794,Z794⟩,⟨(R (R Z1919 u69 69) u102 102),(R (R Z7838 u44 44) u116 116),(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,(R u121 Z2957 121),(R (R Z5401 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z5837,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R Z1124 u118 118),Z7175,(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2310,Z3472⟩,⟨⟨Z440,(R Z6386 u44 44),Z440,Z440⟩,⟨(R u126 Z1541 126),(R Z7522 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2498,Z3825⟩,⟨⟨Z685,Z6761,Z685,Z685⟩,⟨(R Z1763 u102 102),(R Z7743 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2741,(R (R Z5206 u26 26) u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z6878 u44 44),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2007 71),(R (R (R Z3092 u44 44) u59 59) u64 64),(R (R Z5603 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z5990 u28 28),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u71 Z1161 71),(R Z7290 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2346 u125 125),Z3633⟩,⟨⟨(R u76 Z578 76),Z6462,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7579,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2551 121),Z3873⟩,⟨⟨(R u7 Z713 7),Z6801,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1821,(R Z7762 u28 28),Z1821,Z1821⟩,(R Z2848 u56 56),(R (R (R (R Z5341 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R Z913 u84 84),(R Z6928 u44 44),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2061,(R u126 Z3209 126),Z5667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5733 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z989 20),(R Z7036 u116 116),(R u20 Z989 20),(R u20 Z989 20)⟩,(R Z2160 u44 44),Z3351⟩,⟨⟨(R u7 Z342 7),Z6114,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1224 120),Z7418,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u43 Z2413 43),Z3712⟩,⟨⟨(R u76 Z598 76),(R Z6638 u44 44),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u1 Z1668 1),(R Z7616 u116 116),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2632,(R (R Z4951 u26 26) u90 90)⟩,⟨⟨Z768,(R Z6835 u44 44),Z768,Z768⟩,⟨(R Z1865 u116 116),(R Z7810 u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R Z5374 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5778,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,Z7096,Z1082,Z1082⟩,Z2280,Z3390⟩,⟨⟨(R u1 Z392 1),Z6330,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u93 Z1484 93),(R Z7491 u28 28),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2475 u44 44) u64 64),Z3780⟩,⟨⟨(R Z647 u69 69),Z6724,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1735 u38 38),(R Z7714 u44 44),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2669,Z5041⟩,⟨⟨Z798,Z6856,Z798,Z798⟩,⟨(R Z1923 u69 69),(R (R Z7851 u44 44) u116 116),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R (R u121 Z2964 121) u125 125),(R (R Z5407 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z5845,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1128 u118 118),Z7216,(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2319,Z3519⟩,⟨⟨(R u76 Z470 76),Z6402,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u27 Z1558 27),(R (R Z7527 u28 28) u44 44),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2505 u128 128),Z3837⟩,⟨⟨Z693,Z6772,Z693,Z693⟩,⟨(R u43 Z1779 43),(R Z7748 u28 28),(R u43 Z1779 43),(R u43 Z1779 43)⟩,Z2761,(R (R Z5261 u38 38) u102 102)⟩,⟨⟨(R u65 Z849 65),Z6887,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2016 71),(R (R Z3118 u116 116) u128 128),Z5615⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6018,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u71 Z1169 71),Z7299,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u62 Z2354 62),Z3645⟩,⟨⟨(R u76 Z582 76),(R Z6518 u44 44),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1634,(R Z7588 u28 28),Z1634,Z1634⟩,Z2576,Z3877⟩,⟨⟨(R u7 Z720 7),Z6805,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1828,(R (R Z7766 u28 28) u116 116),Z1828,Z1828⟩,(R u120 Z2854 120),(R (R Z5351 u26 26) u90 90)⟩,⟨⟨(R u20 Z921 20),Z6938,(R u20 Z921 20),(R u20 Z921 20)⟩,Z2074,(R (R Z3232 u59 59) u64 64),Z5691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5739 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1046 u5 5),Z7060,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z2173,Z3359⟩,⟨⟨(R u71 Z362 71),(R Z6154 u44 44),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z7448 u28 28),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2435,Z3722⟩,⟨⟨(R (R Z623 u5 5) u29 29),(R Z6674 u44 44),(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,⟨(R u65 Z1692 65),(R Z7629 u44 44),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2638 u59 59),Z5000⟩,⟨⟨(R Z780 u12 12),(R Z6840 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1870 u116 116),(R Z7815 u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u57 Z2946 57),(R (R Z5380 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5817,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1104,(R Z7105 u116 116),Z1104,Z1104⟩,(R u76 Z2284 76),Z3443⟩,⟨⟨(R u65 Z421 65),Z6354,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z7497 u44 44),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,Z2482,Z3789⟩,⟨⟨Z657,Z6735,Z657,Z657⟩,⟨Z1752,(R Z7732 u116 116),Z1752,Z1752⟩,(R u20 Z2676 20),(R (R Z5195 u26 26) u90 90)⟩,⟨⟨(R u76 Z802 76),Z6863,(R u76 Z802 76),(R u76 Z802 76)⟩,(R u7 Z1986 7),(R u126 (R u121 Z2992 121) 126),Z5591⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),Z5852,(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,⟨(R u7 Z1139 7),(R Z7249 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2330,Z3572⟩,⟨⟨(R u76 Z481 76),(R Z6411 u28 28),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u93 Z1583 93),(R Z7544 u116 116),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u57 Z2512 57),Z3859⟩,⟨⟨Z700,Z6785,Z700,Z700⟩,⟨Z1797,(R (R Z7752 u28 28) u116 116),Z1797,Z1797⟩,(R (R Z2770 u118 118) u125 125),(R (R Z5266 u38 38) u102 102)⟩,⟨⟨Z859,Z6894,Z859,Z859⟩,(R u71 Z2022 71),(R u62 (R u57 Z3125 57) 62),Z5642⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6042,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R Z7322 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u62 Z2367 62),Z3663⟩,⟨⟨(R u76 Z586 76),(R Z6538 u28 28),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1640,(R Z7592 u28 28),Z1640,Z1640⟩,Z2584,Z3881⟩,⟨⟨(R u71 Z733 71),Z6810,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1837,(R Z7778 u44 44),Z1837,Z1837⟩,(R u120 Z2858 120),(R (R Z5357 u26 26) u90 90)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z6957 u116 116),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,(R u57 (R u43 Z2086 43) 57),Z3255,Z5697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5745 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1056,Z7069,Z1056,Z1056⟩,Z2185,Z3376⟩,⟨⟨(R u71 Z366 71),(R Z6194 u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u27 Z1358 27),Z7461,(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R Z2448 u107 107),Z3756⟩,⟨⟨Z629,(R Z6702 u116 116),Z629,Z629⟩,⟨(R u65 Z1700 65),(R (R Z7650 u28 28) u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2657,(R (R Z5006 u38 38) u102 102)⟩,⟨⟨Z787,(R (R Z6844 u28 28) u44 44),Z787,Z787⟩,⟨(R Z1897 u5 5),(R (R Z7828 u44 44) u116 116),(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R u121 Z2952 121),(R (R Z5393 u26 26) u90 90)⟩⟩,⟨⟨⟨Z87,Z5827,Z87,Z87⟩,⟨Z1110,Z7153,Z1110,Z1110⟩,(R u76 Z2288 76),Z3456⟩,⟨⟨(R u65 Z428 65),Z6370,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z7512 u28 28),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2489,Z3806⟩,⟨⟨Z680,Z6745,Z680,Z680⟩,⟨(R Z1759 u102 102),(R (R Z7737 u28 28) u44 44),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u20 Z2686 20),(R (R Z5201 u26 26) u90 90)⟩,⟨⟨Z811,(R Z6867 u116 116),Z811,Z811⟩,(R u7 Z1993 7),(R u121 Z3046 121),(R (R Z5598 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5859,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1146 7),Z7273,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2339,Z3616⟩,⟨⟨(R u76 Z520 76),(R Z6434 u44 44),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u93 Z1595 93),(R Z7564 u116 116),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u121 Z2541 121),Z3863⟩,⟨⟨Z704,Z6793,Z704,Z704⟩,⟨(R (R Z1816 u67 67) u107 107),(R (R Z7757 u28 28) u116 116),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,Z2825,Z5297⟩,⟨⟨Z897,Z6919,Z897,Z897⟩,(R Z2052 u38 38),(R u62 Z3191 62),(R (R Z5658 u38 38) u102 102)⟩⟩,⟨⟨⟨Z334,(R Z6062 u28 28),Z334,Z334⟩,⟨(R u20 Z1187 20),(R Z7359 u28 28),(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R u126 Z2386 126),Z3689⟩,⟨⟨(R u76 Z590 76),(R Z6558 u28 28),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1654 u128 128),(R Z7596 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R (R Z2607 u116 116) u118 118),Z3886⟩,⟨⟨(R u71 Z742 71),Z6815,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1848,(R Z7791 u44 44),Z1848,Z1848⟩,Z2865,(R (R (R (R Z5363 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u20 Z973 20),(R Z6969 u116 116),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u121 Z2117 121),(R (R Z3259 u125 125) u128 128),(R (R Z5709 u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25217 ok25217)
