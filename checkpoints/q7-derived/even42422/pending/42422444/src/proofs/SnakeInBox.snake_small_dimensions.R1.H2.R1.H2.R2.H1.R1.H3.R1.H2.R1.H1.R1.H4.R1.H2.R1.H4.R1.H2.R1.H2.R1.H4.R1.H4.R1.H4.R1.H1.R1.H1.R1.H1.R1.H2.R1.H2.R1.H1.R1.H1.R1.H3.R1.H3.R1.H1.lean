import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s20867 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9150485882748046737466) (lf 286725) (lf 286725)) (node (lf 169328146415636) (lf 8559964864919107715080) (lf 169328146415636) (lf 169328146415636)) (lf 2023641) (lf 3178765)) (node (node (lf 5435957257) (lf 134705744666728) (lf 5435957257) (lf 5435957257)) (node (lf 7084410014100092207262) (lf 1044936279760633894) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 14967070879) (lf 3342667)) (node (node (lf 10671579287) (lf 134706147213332) (lf 10671579287) (lf 10671579287)) (lf 1892547) (lf 61030076801067) (lf 123155772080156)) (node (node (lf 1053944578930204834) (lf 1130517867088445482) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 130305886871693) (lf 9224480056518695862450) (lf 126458467762266))) (node (node (node (lf 2483101701) (lf 9150485886046581620800) (lf 2483101701) (lf 2483101701)) (node (lf 135802102669463) (lf 792710503452540940) (lf 135802102669463) (lf 135802102669463)) (lf 6510288969) (lf 3244315)) (node (node (lf 5704491029) (lf 1130522262853320712) (lf 5704491029) (lf 5704491029)) (node (lf 141300197744825) (lf 8560226106682844512324) (lf 141300197744825) (lf 141300197744825)) (lf 843875) (lf 3293535)) (node (node (lf 2886000675) (lf 1130494776270176282) (lf 2886000675) (lf 2886000675)) (lf 15638012101) (lf 15906480301) (lf 9150539909450900865052)) (node (node (lf 6936768500368374268044) (lf 1130522265537675312) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14027448523) (lf 206716307046488) (lf 8633913990591875072044))) (node (node (node (lf 1188989885118226436) (lf 9150539933640156676168) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 11585104751532957909034) (lf 972862187813158932) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 12765696389844703002650) (lf 3260715)) (node (node (lf 10404224882845128286226) (lf 1130500272888872972) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1614019) (lf 1892455) (lf 3457387)) (node (node (lf 94569074278532) (lf 134702523777060) (lf 94569074278532) (lf 94569074278532)) (lf 128107132035209) (lf 7449747505) (lf 116560447045686)) (node (node (lf 7449600047) (lf 1130511271360757822) (lf 7449600047) (lf 7449600047)) (lf 114912858317001) (lf 2056429) (lf 9150593961442522431532))) (node (node (node (lf 94568470126724) (lf 128656551526476) (lf 94568470126724) (lf 94568470126724)) (node (lf 12953559213) (lf 828753600967917590) (lf 12953559213) (lf 12953559213)) (lf 15101305037) (lf 3359035)) (node (node (lf 156132597465100) (lf 134701985955860) (lf 156132597465100) (lf 156132597465100)) (lf 112713432342723) (lf 9076870068535266394278) (lf 3473785)) (node (node (lf 1400875) (lf 1130507971215212582) (lf 1400875) (lf 1400875)) (lf 1053955576194228418) (lf 13651140118577370775602) (lf 126457259802696)) (node (node (lf 105564995961004) (lf 1103509465611436106) (lf 105564995961004) (lf 105564995961004)) (lf 1728659) (lf 17248821441) (lf 8265096208204882935862)))) (node (node (node (node (lf 548899) (lf 112162668904506) (lf 548899) (lf 548899)) (node (lf 34638307680279) (lf 8560081958509419560968) (lf 34638307680279) (lf 34638307680279)) (lf 2023647) (lf 3211535)) (node (node (lf 1812111379) (lf 1130488177992351752) (lf 1812111379) (lf 1812111379)) (node (lf 864796144030826654) (lf 972878686393663536) (lf 864796144030826654) (lf 864796144030826654)) (lf 1585320401457315920) (lf 3211601)) (node (node (lf 14966841503) (lf 1130494776001740822) (lf 14966841503) (lf 14966841503)) (lf 48933703852101) (lf 13355992207350703931434) (lf 7527046286976412385308)) (node (node (lf 26941055131661) (lf 1103509463463952426) (lf 26941055131661) (lf 26941055131661)) (lf 8707854109071898132676) (lf 8121147447) (lf 126458870415456))) (node (node (node (lf 4630618117) (lf 8043735284817523802176) (lf 4630618117) (lf 4630618117)) (node (lf 9076626847213796245654) (lf 909804095509004300) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14564368585) (lf 3375389)) (node (node (lf 12282159251) (lf 1103512759717183496) (lf 12282159251) (lf 12282159251)) (lf 106115557171377) (lf 15772475619) (lf 3440993)) (node (node (lf 11476967587) (lf 1130507970409906202) (lf 11476967587) (lf 11476967587)) (lf 14027399305) (lf 7449960527) (lf 8634085118581622439964)) (node (node (lf 8707709974640019669132) (lf 1130534360165761072) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1695947) (lf 9445854497302812229816) (lf 7822320301741961707564))) (node (node (node (lf 13422895236) (lf 9150593976835685220424) (lf 13422895236) (lf 13422895236)) (node (lf 105015911276715) (lf 972867685371379732) (lf 105015911276715) (lf 105015911276715)) (lf 121510733373595) (lf 3522861)) (node (node (lf 120407194837147) (lf 1130514566540247052) (lf 120407194837147) (lf 120407194837147)) (lf 1663171) (lf 13208400238713586335782) (lf 3309935)) (node (node (lf 11544076420) (lf 1130514568150859812) (lf 11544076420) (lf 11544076420)) (lf 58829979607107) (lf 202317522141232) (lf 128655075131446)) (node (node (lf 16040468655) (lf 1130525565012131902) (lf 16040468655) (lf 16040468655)) (lf 114912791199944) (lf 2105581) (lf 136350985551916))) (node (node (node (lf 253969) (lf 9150621005030519259220) (lf 253969) (lf 253969)) (node (lf 35738356244535) (lf 8560226081394077073430) (lf 35738356244535) (lf 35738356244535)) (lf 14832738461) (lf 3277119)) (node (node (lf 990895282651873420) (lf 138001460477972) (lf 990895282651873420) (lf 990895282651873420)) (lf 112713432342661) (lf 7047274569) (lf 3375485)) (node (node (lf 10994736881380318601250) (lf 1130522264866586662) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 1679437) (lf 2007251) (lf 119860458373196)) (node (node (lf 1466419) (lf 1130522267685158992) (lf 1466419) (lf 1466419)) (lf 1531272257522516036) (lf 3195139) (lf 8486484158687564480566)))) (node (node (node (node (lf 1597573) (lf 8634058113476532584506) (lf 1597573) (lf 1597573)) (node (lf 65425170161687) (lf 7969930263337716285448) (lf 65425170161687) (lf 65425170161687)) (lf 1777753) (lf 3326223)) (node (node (lf 14161207443) (lf 1103478674856214536) (lf 14161207443) (lf 14161207443)) (node (lf 175926223028272) (lf 936856486981271620) (lf 175926223028272) (lf 175926223028272)) (lf 15101321425) (lf 3473749)) (node (node (lf 12886196380) (lf 1130507970141470742) (lf 12886196380) (lf 12886196380)) (lf 57729259970569) (lf 131407411765419) (lf 7822257242551085383708)) (node (node (lf 1351104630041640972) (lf 138001058758704) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 8707854109071898083468) (lf 16712130743) (lf 136355146301546))) (node (node (node (lf 11074084997) (lf 119859653066816) (lf 11074084997) (lf 11074084997)) (node (lf 136352328261814) (lf 1044912086343385100) (lf 136352328261814) (lf 136352328261814)) (lf 16711885001) (lf 3162407)) (node (node (lf 5972877333) (lf 1130485979237498892) (lf 5972877333) (lf 5972877333)) (lf 141300197695665) (lf 15772442787) (lf 3424613)) (node (node (lf 12013854883) (lf 1130522264061280282) (lf 12013854883) (lf 12013854883)) (lf 119311039013061) (lf 131407344877774) (lf 102266124582956)) (node (node (lf 3288719399) (lf 134704134553680) (lf 3288719399) (lf 3288719399)) (lf 1958095) (lf 1007723) (lf 9150503889449974857772))) (node (node (node (lf 42334217805837) (lf 128656283091016) (lf 42334217805837) (lf 42334217805837)) (node (lf 9224227824150620029098) (lf 972881979022753812) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 9224371956933029609626) (lf 3309873)) (node (node (lf 837756402579759250) (lf 1103509461450686476) (lf 837756402579759250) (lf 837756402579759250)) (lf 15235375299) (lf 131407277777063) (lf 3482023)) (node (node (lf 1324114369164197927) (lf 1103509463061299236) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 12175328519692063694914) (lf 974931) (lf 112163071557696)) (node (node (lf 12819226791) (lf 1130514570298343492) (lf 12819226791) (lf 12819226791)) (lf 6107586627) (lf 2007261) (lf 105565330604086))) (node (node (node (lf 1433759) (lf 9150639022727563657306) (lf 1433759) (lf 1433759)) (node (lf 11732417495893667069982) (lf 828759099465662500) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 12913153249393756454942) (lf 3522881)) (node (node (lf 6375596059) (lf 134704133701652) (lf 6375596059) (lf 6375596059)) (lf 918844288368394372) (lf 8121032777) (lf 3473789)) (node (node (lf 129204227498147) (lf 1103512761730449446) (lf 129204227498147) (lf 129204227498147)) (lf 44535388872717) (lf 2023635) (lf 1671244)) (node (node (lf 3959873587) (lf 1103512764549021776) (lf 3959873587) (lf 3959873587)) (lf 9003002018649834406084) (lf 3293443) (lf 123157516910646)))) (node (node (node (node (lf 106663500726404) (lf 126456320278586) (lf 106663500726404) (lf 106663500726404)) (node (lf 101717107957911) (lf 693631310173995020) (lf 101717107957911) (lf 101717107957911)) (lf 66526426865737) (lf 3293463)) (node (node (lf 1946329107) (lf 1130507969201946632) (lf 1946329107) (lf 1946329107)) (node (lf 106115691421881) (lf 1044949475108126800) (lf 106115691421881) (lf 106115691421881)) (lf 17248821465) (lf 3391835)) (node (node (lf 15033958556) (lf 1130525562327777302) (lf 15033958556) (lf 15033958556)) (lf 12101532535098593321028) (lf 9224435015574619766954) (lf 105563585773596)) (node (node (lf 95119232770189) (lf 1130514568956166192) (lf 95119232770189) (lf 95119232770189)) (lf 7449747535) (lf 2039929) (lf 8633895976193365557292))) (node (node (node (lf 13221798021) (lf 128655746220096) (lf 13221798021) (lf 13221798021)) (node (lf 16644571321) (lf 8560081960708442816524) (lf 16644571321) (lf 16644571321)) (lf 1794139) (lf 3309863)) (node (node (lf 1269787) (lf 1130494775330652172) (lf 1269787) (lf 1269787)) (lf 1597507) (lf 195720049868836) (lf 3359079)) (node (node (lf 8338730055520019054755) (lf 1130496975964553252) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 119310502109321) (lf 131407076245678) (lf 136350985551916)) (node (node (lf 4228243499) (lf 138003608961118) (lf 4228243499) (lf 4228243499)) (lf 5436448841) (lf 2056411) (lf 116559775957036))) (node (node (node (lf 95118293049477) (lf 119860458373196) (lf 95118293049477) (lf 95118293049477)) (node (lf 9224227823600260169882) (lf 972888576092618772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 14832853205) (lf 3473717)) (node (node (lf 981886983952621714) (lf 137999044263956) (lf 981886983952621714) (lf 981886983952621714)) (lf 5167980613) (lf 15504007335) (lf 3375481)) (node (node (lf 100067236438178) (lf 1130496976098770982) (lf 100067236438178) (lf 100067236438178)) (lf 129206375243971) (lf 1007667) (lf 1572928)) (node (node (lf 1450033) (lf 1103512763743715396) (lf 1450033) (lf 1450033)) (lf 14295916739) (lf 1810621) (lf 109963377180726))) (node (node (node (lf 1140957193) (lf 136354475212896) (lf 1140957193) (lf 1140957193)) (node (lf 106115691405471) (lf 828759099599880230) (lf 106115691405471) (lf 106115691405471)) (lf 123710025195727) (lf 3457353)) (node (node (lf 1302683) (lf 138003608223764) (lf 1302683) (lf 1302683)) (lf 1695945) (lf 136355080093896) (lf 94568469331996)) (node (node (lf 129205167022243) (lf 138001058709546) (lf 129205167022243) (lf 129205167022243)) (lf 114912724082885) (lf 2056371) (lf 128657088397396)) (node (node (lf 12550824099) (lf 1130534363252768862) (lf 12550824099) (lf 12550824099)) (lf 1098999269854716100) (lf 3211529) (lf 136351656640566))))) (node (node (node (node (node (lf 548869) (lf 109963645616186) (lf 548869) (lf 548869)) (node (lf 20669825044) (lf 828753600028393480) (lf 20669825044) (lf 20669825044)) (lf 1777815) (lf 3195149)) (node (node (lf 5436219409) (lf 1130480481410842632) (lf 5436219409) (lf 5436219409)) (node (lf 864796144299327662) (lf 1071957877524906022) (lf 864796144299327662) (lf 864796144299327662)) (lf 1008928926708908190) (lf 3457357)) (node (node (lf 12819095707) (lf 138004682096660) (lf 12819095707) (lf 12819095707)) (lf 1892559) (lf 61030076604459) (lf 126454307012636)) (node (node (lf 1053944579064422562) (lf 1103500667370799146) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 130306155323589) (lf 2040053) (lf 128657491050586))) (node (node (node (lf 4630585349) (lf 109964048269376) (lf 4630585349) (lf 4630585349)) (node (lf 105015642742935) (lf 101164465160204) (lf 105015642742935) (lf 105015642742935)) (lf 8120967257) (lf 3277083)) (node (node (lf 1237015) (lf 1130525561388253192) (lf 1237015) (lf 1237015)) (node (lf 12953575601) (lf 8560226109981379395658) (lf 12953575601) (lf 12953575601)) (lf 876643) (lf 3318163)) (node (node (lf 3422871587) (lf 1130496975293464602) (lf 3422871587) (lf 3422871587)) (lf 13490495625) (lf 130307833036972) (lf 116558702215196)) (node (node (lf 8707709976289488486564) (lf 1130525564072607792) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1712335) (lf 136904835801273) (lf 9150422824656682041388))) (node (node (node (lf 1122436) (lf 116561655005256) (lf 1122436) (lf 1122436)) (node (lf 11585104751532957909018) (lf 101166075904020) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 12765696388194831515674) (lf 3309867)) (node (node (lf 10404368998033204142098) (lf 138001058463756) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 13624713411) (lf 61029942616103) (lf 3506539)) (node (node (lf 11544076450) (lf 138001058660388) (lf 11544076450) (lf 11544076450)) (lf 1663051) (lf 7047094321) (lf 119858981978166)) (node (node (lf 11879702699) (lf 1130514569895690302) (lf 11879702699) (lf 11879702699)) (lf 123709085573325) (lf 2056413) (lf 123156845821996))) (node (node (node (lf 112160656171140) (lf 136353133035596) (lf 112160656171140) (lf 112160656171140)) (node (lf 12953559197) (lf 1044936278686892054) (lf 12953559197) (lf 12953559197)) (lf 15101304989) (lf 3391803)) (node (node (lf 10537361549) (lf 138000520839188) (lf 10537361549) (lf 10537361549)) (lf 117111478853827) (lf 1908841) (lf 3539321)) (node (node (lf 58827831877675) (lf 1130514568285077542) (lf 58827831877675) (lf 58827831877675)) (lf 1053962173398221003) (lf 2023669) (lf 136352864600136)) (node (node (lf 11879694508) (lf 1130531063375659082) (lf 11879694508) (lf 11879694508)) (lf 14698569923) (lf 141303889002688) (lf 8634031089679745056822)))) (node (node (node (node (lf 1161964990027153412) (lf 8043735281518988918842) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 30239992635415) (lf 882806691161735176) (lf 30239992635415) (lf 30239992635415)) (lf 1826967) (lf 3244303)) (node (node (lf 1812127763) (lf 1130493675550572552) (lf 1812127763) (lf 1812127763)) (node (lf 860289795624386718) (lf 1044936280431722544) (lf 860289795624386718) (lf 860289795624386718)) (lf 193520556818520) (lf 3375445)) (node (node (lf 12953313437) (lf 1130496975025029142) (lf 12953313437) (lf 12953313437)) (lf 57729796874309) (lf 130307900137643) (lf 9150359765465805717532)) (node (node (lf 24741897609229) (lf 1130531061228175402) (lf 24741897609229) (lf 24741897609229)) (lf 8117504253868195217548) (lf 7986798647) (lf 1835104))) (node (node (node (lf 4630683653) (lf 116561118134336) (lf 4630683653) (lf 4630683653)) (node (lf 9076653868811560468630) (lf 936825693675880460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16711885013) (lf 3440925)) (node (node (lf 12282224791) (lf 1130534357481406472) (lf 12282224791) (lf 12282224791)) (lf 12953559225) (lf 15504007363) (lf 3490145)) (node (node (lf 12013838499) (lf 1130511268944838682) (lf 12013838499) (lf 12013838499)) (lf 15638143177) (lf 13503516619794991923246) (lf 128653330300956)) (node (node (lf 8707709976289488437388) (lf 138001461477438) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14966972619) (lf 9187586568371679461560) (lf 8633977040986658373676))) (node (node (node (lf 1638537) (lf 123158724870216) (lf 1638537) (lf 1638537)) (node (lf 105015911276699) (lf 101166210138132) (lf 105015911276699) (lf 105015911276699)) (lf 122610245001371) (lf 3178801)) (node (node (lf 102814874558611) (lf 1103496267310956556) (lf 102814874558611) (lf 102814874558611)) (lf 1728707) (lf 15638257891) (lf 3408241)) (node (node (lf 56628540137507) (lf 1103496268921569316) (lf 56628540137507) (lf 56628540137507)) (lf 12175256455500821782594) (lf 202317119488048) (lf 1490998)) (node (node (lf 11745452199) (lf 1103509464806129726) (lf 11745452199) (lf 11745452199)) (lf 123159329751240) (lf 2105565) (lf 8043618185729653817398))) (node (node (node (lf 647185) (lf 128657088397396) (lf 647185) (lf 647185)) (node (lf 96111964126363120197550110) (lf 882806692369694746) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1826911) (lf 3350935)) (node (node (lf 1302559) (lf 107760394469396) (lf 1302559) (lf 1302559)) (lf 117111478853765) (lf 8121032807) (lf 3391869)) (node (node (lf 102816082665643) (lf 1130525563401519142) (lf 102816082665643) (lf 102816082665643)) (lf 44535388921925) (lf 2007219) (lf 123158993305676)) (node (node (lf 450611) (lf 1130525566220091472) (lf 450611) (lf 450611)) (lf 1531272257522515988) (lf 3227907) (lf 119858981978166)))) (node (node (node (node (lf 1335443) (lf 9150566947541339553850) (lf 1335443) (lf 1335443)) (node (lf 65424633159703) (lf 8560226073697495678984) (lf 65424633159703) (lf 65424633159703)) (lf 53332287332425) (lf 3211543)) (node (node (lf 12013756563) (lf 1130500272620437512) (lf 12013756563) (lf 12013756563)) (node (lf 21475369022) (lf 999906881764573252) (lf 21475369022) (lf 21475369022)) (lf 17248821471) (lf 3490133)) (node (node (lf 15033680028) (lf 1130514567211335702) (lf 15033680028) (lf 15033680028)) (lf 48933703852041) (lf 9224444023324234498250) (lf 9150422815860589019164)) (node (node (lf 1351106279510409228) (lf 1130507971886301232) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 1695823) (lf 2023655) (lf 1917034))) (node (node (node (lf 13221568645) (lf 9150620994035402981440) (lf 13221568645) (lf 13221568645)) (node (lf 136352328261814) (lf 1071933684510261260) (lf 136352328261814) (lf 136352328261814)) (lf 136904298930389) (lf 3211559)) (node (node (lf 5972877321) (lf 1130488178260787212) (lf 5972877321) (lf 5972877321)) (lf 17248559289) (lf 1053968771877191842) (lf 3457381)) (node (node (lf 15235080355) (lf 1130525562596212762) (lf 15235080355) (lf 15235080355)) (lf 128107132035269) (lf 131407344877742) (lf 116559775957036)) (node (node (lf 4228259887) (lf 138002669437008) (lf 4228259887) (lf 4228259887)) (lf 16040845519) (lf 1007707) (lf 112161729380396))) (node (node (node (lf 9887652997286160605188) (lf 136352864600136) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 9224227824150620029082) (lf 972885277557686292) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9224362949183415074970) (lf 3375413)) (node (node (lf 981871590655615122) (lf 1103512759985618956) (lf 981871590655615122) (lf 981871590655615122)) (lf 1613893) (lf 16577798375) (lf 3359091)) (node (node (lf 10847144912193109418018) (lf 1103512761596231716) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 120410416455883) (lf 974899) (lf 116561118134336)) (node (node (lf 16040452263) (lf 1103496271069052996) (lf 16040452263) (lf 16040452263)) (lf 6107586579) (lf 2007229) (lf 8043681236124437119030))) (node (node (node (lf 1695903) (lf 128657491050586) (lf 1695903) (lf 1695903)) (node (lf 11732412989545260630046) (lf 8560081973902582349860) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1576312652513787934) (lf 3547567)) (node (node (lf 4228112407) (lf 138002668584980) (lf 4228112407) (lf 4228112407)) (lf 954873085387358340) (lf 136904835915977) (lf 3506557)) (node (node (lf 129205167038635) (lf 1130534359494672422) (lf 129205167038635) (lf 129205167038635)) (lf 1495239061920104516) (lf 2023603) (lf 119860995244116)) (node (node (lf 12550856883) (lf 1130534362313244752) (lf 12550856883) (lf 12550856883)) (lf 1098999269854716114) (lf 3318163) (lf 8634112154473037873206)))) (node (node (node (node (lf 1089541) (lf 128655343566906) (lf 1089541) (lf 1089541)) (node (lf 105015777091751) (lf 738667307118788620) (lf 105015777091751) (lf 105015777091751)) (lf 5973385289) (lf 3326231)) (node (node (lf 237589) (lf 1130514566271811592) (lf 237589) (lf 237589)) (node (lf 106115691421873) (lf 1044953873154637912) (lf 106115691421873) (lf 106115691421873)) (lf 17248821457) (lf 3440987)) (node (node (lf 1335331) (lf 1130531059885998102) (lf 1335331) (lf 1335331)) (lf 99135754527527676485861384) (lf 9224444022773874507946) (lf 9150485866255372320796)) (node (node (lf 130303739125901) (lf 1103496269726875696) (lf 130303739125901) (lf 130303739125901)) (lf 6375989323) (lf 1693419988264484952) (lf 100067101294636))) (node (node (node (lf 882795696314450053) (lf 136352327729216) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1531963) (lf 8560226075896518934540) (lf 1531963) (lf 1531963)) (lf 52232909905947) (lf 3162411)) (node (node (lf 50031738724379) (lf 1103475376589717516) (lf 50031738724379) (lf 50031738724379)) (lf 5033730115) (lf 1603338648525766692) (lf 3359083)) (node (node (lf 1351717) (lf 1103478676735262756) (lf 1351717) (lf 1351717)) (lf 128106595131529) (lf 1076488969238724782) (lf 1409068)) (node (node (lf 7449468971) (lf 134705745166440) (lf 7449468971) (lf 7449468971)) (lf 6510223437) (lf 2056379) (lf 8634058105779951190060))) (node (node (node (lf 112710479093893) (lf 9150593979034708475980) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953559227) (lf 972891874627551252) (lf 12953559227) (lf 12953559227)) (lf 14832853197) (lf 3506485)) (node (node (lf 1286173) (lf 134701180551188) (lf 1286173) (lf 1286173)) (lf 5704851525) (lf 16577847527) (lf 3408249)) (node (node (lf 126455515504802) (lf 1103478676869480486) (lf 126455515504802) (lf 126455515504802)) (lf 129207314784459) (lf 811091) (lf 112163608428616)) (node (node (lf 4362477613) (lf 1130517869235929162) (lf 4362477613) (lf 4362477613)) (lf 14295916691) (lf 9445858999802391134396) (lf 8043699250522946633782))) (node (node (node (lf 3288473613) (lf 128658296356966) (lf 3288473613) (lf 3288473613)) (node (lf 106115691372719) (lf 882806693175001126) (lf 106115691372719) (lf 106115691372719)) (lf 15101321423) (lf 3195211)) (node (node (lf 1302679) (lf 134705744510996) (lf 1302679) (lf 1302679)) (lf 15503843529) (lf 16644907208) (lf 100066027552796)) (node (node (lf 837765199746654370) (lf 1130507971483648042) (lf 837765199746654370) (lf 837765199746654370)) (lf 130306155323595) (lf 1859795) (lf 136353669906516)) (node (node (lf 12550824083) (lf 1103512766159634536) (lf 12550824083) (lf 12550824083)) (lf 1777875) (lf 3227913) (lf 7822284280641524072506))))) (node (node (node (node (node (lf 286739) (lf 8043699252721969889338) (lf 286739) (lf 286739)) (node (lf 1499191) (lf 6494019600652427411464) (lf 1499191) (lf 1499191)) (lf 1827027) (lf 3244301)) (node (node (lf 1204243) (lf 137997836255240) (lf 1204243) (lf 1204243)) (node (lf 864796144299327646) (lf 8560226090190170095654) (lf 864796144299327646) (lf 864796144299327646)) (lf 1843297) (lf 3490125)) (node (node (lf 14966579355) (lf 1130488178931875862) (lf 14966579355) (lf 14966579355)) (lf 126457663258818) (lf 13355992209000575549514) (lf 1277980)) (node (node (lf 1417261) (lf 1130522265135022122) (lf 1417261) (lf 1417261)) (lf 114912724033677) (lf 2007253) (lf 136354072559706))) (node (node (node (lf 1409392645) (lf 9150503900445091135552) (lf 1409392645) (lf 1409392645)) (node (lf 9076653869361651925158) (lf 855760899175251980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8120901705) (lf 3293467)) (node (node (lf 3691241495) (lf 1103509461182251016) (lf 3691241495) (lf 3691241495)) (lf 141300197744817) (lf 811075) (lf 3342687)) (node (node (lf 6644097059) (lf 1130500273828397082) (lf 6644097059) (lf 6644097059)) (lf 14564335817) (lf 1957999) (lf 9150566931048665137180)) (node (node (lf 8707655931444491223180) (lf 1103509463866605616) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14966989007) (lf 9445854497302812360920) (lf 102266124582956))) (node (node (node (lf 13422895236) (lf 9150566955237920948296) (lf 13422895236) (lf 13422895236)) (node (lf 11585104749883086422042) (lf 882795691481792532) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 122610379350171) (lf 3440941)) (node (node (lf 10404369013426501148690) (lf 1130507969470382092) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 14161584323) (lf 61029808365607) (lf 3539307)) (node (node (lf 94569074278532) (lf 1130507971080994852) (lf 94569074278532) (lf 94569074278532)) (lf 58829979623499) (lf 202317522337872) (lf 123157516910646)) (node (node (lf 11879702695) (lf 1130517868430622782) (lf 11879702695) (lf 11879702695)) (lf 123709085573321) (lf 2056381) (lf 9150638997438796218412))) (node (node (node (lf 112161729912964) (lf 119860995244116) (lf 112161729912964) (lf 112161729912964)) (node (lf 12684992669) (lf 8560172038198548529174) (lf 12684992669) (lf 12684992669)) (lf 14832804045) (lf 3211583)) (node (node (lf 12684861595) (lf 16443179028) (lf 12684861595) (lf 12684861595)) (lf 117111747289283) (lf 860263) (lf 3187075)) (node (node (lf 10994520702001000833058) (lf 1103496269055787046) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1053962173263995074) (lf 2056437) (lf 1638472)) (node (node (lf 12886352046) (lf 1130534361910591562) (lf 12886352046) (lf 12886352046)) (lf 1744981) (lf 3162371) (lf 9150539923744552026166)))) (node (node (node (node (lf 1204357) (lf 8634031091878768312378) (lf 1204357) (lf 1204357)) (node (lf 34638307581975) (lf 936849886690279432) (lf 34638307581975) (lf 34638307581975)) (lf 2023575) (lf 3260687)) (node (node (lf 10403111059) (lf 1130494775062216712) (lf 10403111059) (lf 10403111059)) (node (lf 1581121) (lf 8560226095687728234544) (lf 1581121) (lf 1581121)) (lf 193520556769360) (lf 3391829)) (node (node (lf 15100797085) (lf 1130500273559961622) (lf 15100797085) (lf 15100797085)) (lf 44535120437257) (lf 131407411962059) (lf 94568469331996)) (node (node (lf 26941055082509) (lf 1130534359763107882) (lf 26941055082509) (lf 26941055082509)) (lf 8707854109071898132620) (lf 16712130791) (lf 136354877866086))) (node (node (node (lf 4630814725) (lf 8634058116775067467840) (lf 4630814725) (lf 4630814725)) (node (lf 136902151184567) (lf 972854491231715340) (lf 136902151184567) (lf 136902151184567)) (lf 15101272265) (lf 3490077)) (node (node (lf 100066162565266) (lf 134699569807372) (lf 100066162565266) (lf 100066162565266)) (lf 12953559217) (lf 15504007331) (lf 3514795)) (node (node (lf 15235063971) (lf 1130514567479771162) (lf 15235063971) (lf 15235063971)) (lf 14564270217) (lf 131407411994831) (lf 136349911810076)) (node (node (lf 1433647) (lf 134703329247300) (lf 1433647) (lf 1433647)) (lf 16040714443) (lf 9445854496202495295672) (lf 109962706092076))) (node (node (node (lf 1155085) (lf 126457259802696) (lf 1155085) (lf 1155085)) (node (lf 105015911211163) (lf 114361557975060) (lf 105015911211163) (lf 105015911211163)) (lf 9224371956933029675210) (lf 3211569)) (node (node (lf 120409073885339) (lf 1130517865075179532) (lf 120409073885339) (lf 120409073885339)) (lf 1859779) (lf 128108608643239) (lf 3441009)) (node (node (lf 1324087980348203042) (lf 1130517866685792292) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 12175328513094859710530) (lf 1007735) (lf 116560715481146)) (node (node (lf 12819226795) (lf 1130531062570352702) (lf 12819226795) (lf 12819226795)) (lf 123159329734856) (lf 2105533) (lf 8633913996089433210934))) (node (node (node (lf 385055) (lf 136353669906516) (lf 385055) (lf 385055)) (node (lf 11732417495893935570990) (lf 828753601907441700) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 12913153249393756454942) (lf 3408193)) (node (node (lf 2080595991) (lf 138001863180308) (lf 2080595991) (lf 2080595991)) (lf 117111747289221) (lf 991337) (lf 3416479)) (node (node (lf 129204361732267) (lf 1103509463195516966) (lf 129204361732267) (lf 129204361732267)) (lf 44535388921869) (lf 2056439) (lf 126457528238156)) (node (node (lf 483379) (lf 1103509466014089296) (lf 483379) (lf 483379)) (lf 1531270608053633044) (lf 3252619) (lf 8486511180285328752694)))) (node (node (node (node (lf 1597587) (lf 119859250413626) (lf 1597587) (lf 1597587)) (node (lf 11437512784544503578662) (lf 8781695088973470040072) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 66526963769429) (lf 3227927)) (node (node (lf 14161240211) (lf 134702523547656) (lf 14161240211) (lf 14161240211)) (node (lf 175926223028272) (lf 1044942878038360132) (lf 175926223028272) (lf 175926223028272)) (lf 15101305041) (lf 3539285)) (node (node (lf 123158188507292) (lf 1130517865746268182) (lf 123158188507292) (lf 123158188507292)) (lf 57729796874249) (lf 9224444023324234498218) (lf 102265050841116)) (node (node (lf 97318390292645) (lf 1103489672657010736) (lf 97318390292645) (lf 97318390292645)) (lf 5436465227) (lf 16577781943) (lf 2031736))) (node (node (node (lf 11074117765) (lf 126456722931776) (lf 11074117765) (lf 11074117765)) (node (lf 16644513974) (lf 8560027917512914272268) (lf 16644513974) (lf 16644513974)) (lf 136904298930377) (lf 3227943)) (node (node (lf 5972860937) (lf 1103472078054785036) (lf 5972860937) (lf 5972860937)) (lf 17248559281) (lf 7046996005) (lf 3506533)) (node (node (lf 12013887651) (lf 1130534358689366042) (lf 12013887651) (lf 12013887651)) (lf 114912455598217) (lf 1076488969238724782) (lf 119858310889516)) (node (node (lf 7449485359) (lf 134704671424600) (lf 7449485359) (lf 7449485359)) (lf 1712209) (lf 1007675) (lf 8265096202707324796972))) (node (node (node (lf 9887797112474236461060) (lf 9150539935839179931724) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 9224227824150619963546) (lf 1044942872669356052) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 9224371956382669815962) (lf 3391797)) (node (node (lf 981886983952629915) (lf 1130534357749841932) (lf 981886983952629915) (lf 981886983952629915)) (lf 5167947843) (lf 15638257831) (lf 3391859)) (node (node (lf 100617059360931) (lf 1130534359360454692) (lf 100617059360931) (lf 100617059360931)) (lf 129206509478091) (lf 1007715) (lf 119859653066816)) (node (node (lf 16040583343) (lf 936856482887630916) (lf 16040583343) (lf 16040583343)) (lf 1745107) (lf 1941725) (lf 8265042165009354391606))) (node (node (node (lf 1695919) (lf 136354072559706) (lf 1695919) (lf 1695919)) (node (lf 106115691405495) (lf 1044936279626416164) (lf 106115691405495) (lf 106115691405495)) (lf 1576312102422429726) (lf 3178821)) (node (node (lf 6375596055) (lf 134704670638100) (lf 6375596055) (lf 6375596055)) (lf 954875284410613892) (lf 16644907238) (lf 3539325)) (node (node (lf 102816082649251) (lf 1103478677137915946) (lf 102816082649251) (lf 102816082649251)) (lf 1495237412451287052) (lf 2056419) (lf 123159530176596)) (node (node (lf 12282388643) (lf 1103509466550960216) (lf 12282388643) (lf 12282388643)) (lf 1098997070630109380) (lf 3482023) (lf 126456051843126)))) (node (node (node (node (lf 872488965) (lf 136351925076026) (lf 872488965) (lf 872488965)) (node (lf 105015777091735) (lf 747674506507747340) (lf 105015777091735) (lf 105015777091735)) (lf 8120901717) (lf 3408153)) (node (node (lf 5704491029) (lf 1103496267042521096) (lf 5704491029) (lf 5704491029)) (node (lf 106115691389105) (lf 1071975470918910040) (lf 106115691389105) (lf 106115691389105)) (lf 9445746397716005191888) (lf 3473755)) (node (node (lf 2617548835) (lf 1130534358420930582) (lf 2617548835) (lf 2617548835)) (lf 14027399365) (lf 15906726093) (lf 109961632350236)) (node (node (lf 103915728511141) (lf 1130517867491098672) (lf 103915728511141) (lf 103915728511141)) (lf 7449731147) (lf 206716307161192) (lf 7527109346167288709164))) (node (node (node (lf 1122313) (lf 9150503904843137646664) (lf 1122313) (lf 1122313)) (node (lf 34638576115739) (lf 738672804676943892) (lf 34638576115739) (lf 34638576115739)) (lf 52232909840411) (lf 3195179)) (node (node (lf 50031738740763) (lf 1130496974353940492) (lf 50031738740763) (lf 50031738740763)) (lf 5570650179) (lf 195719646969892) (lf 3391851)) (node (node (lf 368677) (lf 792723702625468452) (lf 368677) (lf 368677)) (lf 128107668971721) (lf 7449944145) (lf 102266795671606)) (node (node (lf 4228243495) (lf 127555697860712) (lf 4228243495) (lf 4228243495)) (lf 6510223433) (lf 3113082) (lf 119858310889516))) (node (node (node (lf 112711552835717) (lf 9150621000632472748108) (lf 112711552835717) (lf 112711552835717)) (node (lf 12685107373) (lf 1044949469739221012) (lf 12685107373) (lf 12685107373)) (lf 14832853149) (lf 3522869)) (node (node (lf 15944730714125) (lf 137999849668628) (lf 15944730714125) (lf 15944730714125)) (lf 5704884293) (lf 16040911015) (lf 3424633)) (node (node (lf 126456052375714) (lf 1130500274633703462) (lf 126456052375714) (lf 126456052375714)) (lf 129207314800843) (lf 811059) (lf 116561655005256)) (node (node (lf 11215908654132681342992) (lf 1130522267282505802) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1794259) (lf 17249018081) (lf 8486421108292781178934))) (node (node (node (lf 5435957261) (lf 136354877866086) (lf 5435957261) (lf 5435957261)) (node (lf 105015911309487) (lf 936849888703545382) (lf 105015911309487) (lf 105015911309487)) (lf 15101321375) (lf 3244363)) (node (node (lf 1564831) (lf 127551604064276) (lf 1564831) (lf 1564831)) (lf 1892553) (lf 1925227) (lf 112160655638556)) (node (node (lf 1053937981860438178) (lf 1130511270018580522) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 114912724082829) (lf 1859763) (lf 1736788)) (node (node (lf 20669939748) (lf 630578715964833800) (lf 20669939748) (lf 20669939748)) (lf 14564352151) (lf 3260681) (lf 8633941019886220738618))))) (node (node (node (node (node (lf 548883) (lf 9150503897146556252218) (lf 548883) (lf 548883)) (node (lf 34638307680295) (lf 7674638242969750470664) (lf 34638307680295) (lf 34638307680295)) (lf 1728663) (lf 3162383)) (node (node (lf 1543675923) (lf 1130485978969063432) (lf 1543675923) (lf 1543675923)) (node (lf 864796144299262110) (lf 8560081977201117233194) (lf 864796144299262110) (lf 864796144299262110)) (lf 53332690018385) (lf 3178833)) (node (node (lf 12819095703) (lf 1130493676490096662) (lf 12819095703) (lf 12819095703)) (lf 1646665) (lf 13355992209000575549482) (lf 6862963500321660567580)) (node (node (lf 26941055131685) (lf 1130525563669954602) (lf 26941055131685) (lf 26941055131685)) (lf 130306155323533) (lf 8121147495) (lf 1785946))) (node (node (node (lf 2483134469) (lf 112163071557696) (lf 2483134469) (lf 2483134469)) (node (lf 9076653869361651925142) (lf 882782497342128140) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101272277) (lf 3326235)) (node (node (lf 1252030385236402194) (lf 1130531058946473992) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 17248559295) (lf 7181492323) (lf 3408225)) (node (node (lf 11208532131) (lf 138001058578458) (lf 11208532131) (lf 11208532131)) (lf 15638077641) (lf 7449960551) (lf 119857237147676)) (node (node (lf 8707709976289488486540) (lf 1103512762401538096) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 16040730831) (lf 9445854497302812360888) (lf 105564659515436))) (node (node (node (lf 13422895236) (lf 119860189937736) (lf 13422895236) (lf 13422895236)) (node (lf 105016045559963) (lf 936838887815544852) (lf 105016045559963) (lf 105016045559963)) (lf 121510733439131) (lf 3457325)) (node (node (lf 102815008792731) (lf 882782501033508876) (lf 102815008792731) (lf 102815008792731)) (lf 15235326147) (lf 65428391780391) (lf 3285391)) (node (node (lf 11074289796) (lf 1103489671851704356) (lf 11074289796) (lf 11074289796)) (lf 58829979639883) (lf 202317522337840) (lf 126456051843126)) (node (node (lf 12819243183) (lf 1130522266477199422) (lf 12819243183) (lf 12819243183)) (lf 123709085556937) (lf 2105589) (lf 128654404042796))) (node (node (node (lf 112161730035853) (lf 123159530176596) (lf 112161730035853) (lf 112161730035853)) (node (lf 1564735) (lf 7969930271034297679894) (lf 1564735) (lf 1564735)) (lf 14832803997) (lf 3244351)) (node (node (lf 14832345243) (lf 16845832212) (lf 14832345243) (lf 14832345243)) (lf 117111747322053) (lf 8121032807) (lf 3219847)) (node (node (lf 10994736874783114616866) (lf 1130517866820010022) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1053962173398212802) (lf 2007267) (lf 116561923440716)) (node (node (lf 12886352044) (lf 972891876976427088) (lf 12886352044) (lf 12886352044)) (lf 48933972254741) (lf 3187075) (lf 116560447045686)))) (node (node (node (node (lf 1335429) (lf 116560715481146) (lf 1335429) (lf 1335429)) (node (lf 65425170161703) (lf 1044936277747367944) (lf 65425170161703) (lf 65425170161703)) (lf 1108007568621060246) (lf 3293455)) (node (node (lf 12013723795) (lf 1130496974085505032) (lf 12013723795) (lf 12013723795)) (node (lf 175926223028272) (lf 909834889216999492) (lf 175926223028272) (lf 175926223028272)) (lf 15101321433) (lf 3424597)) (node (node (lf 15101075613) (lf 138001058545686) (lf 15101075613) (lf 15101075613)) (lf 48933166948361) (lf 131407411962027) (lf 100066027552796)) (node (node (lf 1351106279510458404) (lf 134702523875376) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 8707854107422429315212) (lf 2040055) (lf 1884262))) (node (node (node (lf 9463472261) (lf 9150566950839874437184) (lf 9463472261) (lf 9463472261)) (node (lf 12886417590) (lf 999876089398591500) (lf 12886417590) (lf 12886417590)) (lf 16711950553) (lf 3522845)) (node (node (lf 1543675913) (lf 137998104690700) (lf 1543675913) (lf 1543675913)) (lf 12953526449) (lf 15772442819) (lf 3391845)) (node (node (lf 11476983971) (lf 1130517866014703642) (lf 11476983971) (lf 11476983971)) (lf 15638012041) (lf 131407411994799) (lf 100067101294636)) (node (node (lf 3288719403) (lf 138002266783818) (lf 3288719403) (lf 3288719403)) (lf 1827023) (lf 2056315) (lf 8043699245025388494892))) (node (node (node (lf 24740152582149) (lf 9150639012831959007304) (lf 24740152582149) (lf 24740152582149)) (node (lf 102816351084699) (lf 127555697704980) (lf 102816351084699) (lf 102816351084699)) (lf 9224371956933029675162) (lf 3244337)) (node (node (lf 120409073901723) (lf 1130525561656688652) (lf 120409073901723) (lf 120409073901723)) (lf 14161633475) (lf 16040927463) (lf 3457393)) (node (node (lf 1324114368627269666) (lf 1103500666968145956) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 12175328519692063703115) (lf 974947) (lf 1523770)) (node (node (lf 16040452267) (lf 1130534361105285182) (lf 16040452267) (lf 16040452267)) (lf 6107603027) (lf 2007277) (lf 102266795671606))) (node (node (node (lf 1216014783430770704) (lf 8634085152666482901082) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 11732417495893935505438) (lf 8560054952304818077732) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1576312652513886238) (lf 3440961)) (node (node (lf 4228112411) (lf 138002265882644) (lf 4228112411) (lf 4228112411)) (lf 954875284611965122) (lf 860233) (lf 3441021)) (node (node (lf 102815948431523) (lf 1130531060959739942) (lf 102815948431523) (lf 102815948431523)) (lf 42336231399437) (lf 2023651) (lf 136353133035596)) (node (node (lf 417811) (lf 1044949471014486096) (lf 417811) (lf 417811)) (lf 1531272257522401300) (lf 3260675) (lf 8634085132875273601078)))) (node (node (node (node (lf 1597603) (lf 123157785346106) (lf 1597603) (lf 1597603)) (node (lf 101717107957927) (lf 675616911396077580) (lf 101717107957927) (lf 101717107957927)) (lf 6510288981) (lf 3277079)) (node (node (lf 945853788618670227) (lf 138001058430984) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 21475369008) (lf 972891881070067792) (lf 21475369008) (lf 21475369008)) (lf 15101272273) (lf 3359067)) (node (node (lf 15033958558) (lf 1130522263792844822) (lf 15033958558) (lf 15033958558)) (lf 57730333745161) (lf 9224444023324234301610) (lf 7822284264148849655836)) (node (node (lf 97318390292621) (lf 1130511270421233712) (lf 97318390292621) (lf 97318390292621)) (lf 6376005711) (lf 2023607) (lf 8043600165833586163756))) (node (node (node (lf 13221601413) (lf 9150639008433912496192) (lf 13221601413) (lf 13221601413)) (node (lf 136352328261814) (lf 8560054939110678544396) (lf 136352328261814) (lf 136352328261814)) (lf 1117015867454554312) (lf 3260711)) (node (node (lf 153937533632520) (lf 1130493675819008012) (lf 153937533632520) (lf 153937533632520)) (lf 9445602264933595545776) (lf 195720049868868) (lf 3539301)) (node (node (lf 15235113123) (lf 1103475378200330276) (lf 15235113123) (lf 15235113123)) (lf 128107668906181) (lf 131407344681134) (lf 128654404042796)) (node (node (lf 3154468903) (lf 118759604838488) (lf 3154468903) (lf 3154468903)) (lf 53331750395977) (lf 2056427) (lf 9150539918246993887276))) (node (node (node (lf 9887797121270329483268) (lf 116561923440716) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 9224218816401005428890) (lf 936859778536783892) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 15101305051) (lf 3424565)) (node (node (lf 981886983818403986) (lf 137998775795732) (lf 981886983818403986) (lf 981886983818403986)) (lf 46734412161093) (lf 16040911075) (lf 3252619)) (node (node (lf 127005875364007) (lf 1103475378334548006) (lf 127005875364007) (lf 127005875364007)) (lf 120410282221763) (lf 1007699) (lf 136352327729216)) (node (node (lf 8781505959783715651750) (lf 1103509465208782916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14698586323) (lf 1941693) (lf 8633977046484216512566))) (node (node (node (lf 13825851550) (lf 128657893703776) (lf 13825851550) (lf 13825851550)) (node (lf 106115691405487) (lf 8560226089090658467876) (lf 106115691405487) (lf 106115691405487)) (lf 15101321435) (lf 3408201)) (node (node (lf 6375858207) (lf 118755510910996) (lf 6375858207) (lf 6375858207)) (lf 954875284611965060) (lf 15638249672) (lf 3383707)) (node (node (lf 129205167055019) (lf 1130500274902138922) (lf 129205167055019) (lf 129205167055019)) (lf 1495239061920055308) (lf 2056403) (lf 126458065109076)) (node (node (lf 12282388627) (lf 1130534362850115672) (lf 12282388627) (lf 12282388627)) (lf 1098999269653364932) (lf 3178761) (lf 128655075131446)))) (node (node (node (node (lf 1409359877) (lf 8043681241621995257920) (lf 1409359877) (lf 1409359877)) (node (lf 101717107859607) (lf 765688905285664780) (lf 101717107859607) (lf 101717107859607)) (lf 66526963769417) (lf 3195163)) (node (node (lf 696341) (lf 1130517864806744072) (lf 696341) (lf 696341)) (node (lf 12953575609) (lf 7969930296323065118788) (lf 12953575609) (lf 12953575609)) (lf 1859683) (lf 3277151)) (node (node (lf 2885984291) (lf 1130493676758532122) (lf 2885984291) (lf 2885984291)) (lf 14564270277) (lf 15906726061) (lf 9150503880653881835548)) (node (node (lf 130304007577765) (lf 1103500667773452336) (lf 130304007577765) (lf 130304007577765)) (lf 7449862223) (lf 206716307161176) (lf 8043618180232095678508))) (node (node (node (lf 4899086345) (lf 112163608428616) (lf 4899086345) (lf 4899086345)) (node (lf 34638576050203) (lf 972859988789870612) (lf 34638576050203) (lf 34638576050203)) (lf 50033349713947) (lf 3244331)) (node (node (lf 50031738707987) (lf 1103478675124649996) (lf 50031738707987) (lf 50031738707987)) (lf 6644392003) (lf 195720049623076) (lf 3441003)) (node (node (lf 303109) (lf 1130500274499485732) (lf 303109) (lf 303109)) (lf 119311039013001) (lf 7449944113) (lf 112162400469046)) (node (node (lf 7449468967) (lf 138004682702958) (lf 7449468967) (lf 7449468967)) (lf 101553310987325458780586000) (lf 2105595) (lf 8634085127377715462188))) (node (node (node (lf 112711552966797) (lf 9150639015030982262860) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685107357) (lf 999917870841004052) (lf 12685107357) (lf 12685107357)) (lf 15101305045) (lf 3359031)) (node (node (lf 156132597514260) (lf 138000118136852) (lf 156132597514260) (lf 156132597514260)) (lf 97926090784102505085681668) (lf 16577781927) (lf 3449251)) (node (node (lf 1035927981531652258) (lf 138001058676774) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 981897982156300482) (lf 679987) (lf 119860189937736)) (node (node (lf 106114751783085) (lf 1130525565817438282) (lf 106114751783085) (lf 106114751783085)) (lf 1728707) (lf 17249018049) (lf 112162400469046))) (node (node (node (lf 3288473609) (lf 136355146301546) (lf 3288473609) (lf 3288473609)) (node (lf 105015911309471) (lf 972878685722574886) (lf 105015911309471) (lf 105015911309471)) (lf 14967070927) (lf 3293515)) (node (node (lf 1826975) (lf 138004279394324) (lf 1826975) (lf 1826975)) (lf 1695939) (lf 61030076801099) (lf 116558702215196)) (node (node (lf 1053944579064430763) (lf 1130514568553513002) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 112713566560397) (lf 1728691) (lf 123159932829786)) (node (node (lf 20669939732) (lf 738665108095533064) (lf 20669939732) (lf 20669939732)) (lf 1827033) (lf 3293449) (lf 105565599039546))))))
set_option maxRecDepth 524288 in
private def p20867 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x198e376866297a70abc1124bd1838a07925e7cb3b124901260198048979b2da40214bcb825e072c0c14bc9838a05625e3c59d178b16f436d86ed0dd52f0e07d80ac978314dc48e4bbf95f6122a599c0fd16762ccc5a58013001a2d040a04bbd802600340a346998dda1a6236ec6df0db92eee307806e977324a458d8910924f2c6c493468d8dda1a325dbc1ed03fd2ed60c1897a97630a345d88aca96cb16dc2dd8b1d029a2d944914bb3853a249a5d8c5b716fe09a441c4baf82d218fc36b863516be2eb62608530975707b40fe4b138b6e16ec5894ba982060a2a589c18102fe004c0388b12974f139c5584b1b82022c6a5d2c3a70a6d2e8e491850312592e860188042958b2b144444b9f8b6e0ecc29b4b9d874e01da5cdc39b17112e660ea8b258b6e14da083c10716492e5e039853692730034021424383da090a31dc6e50c7522de49c88b711792e562a089da96a316e42db8af312fd2d3e2db8121169e2d443c94b93839a16ec2db817f0306061408d8b4e97231b5c31a4b8f9216237c057888e971b01fc03d8882927306340c489388bf71b5c2fd4b8b8b7216dc579889a97132bcc4b14b87810601ba121c1fd1606090a330c6f70cc12e1624b8116970701fc03d8b27165a220a5c0c5b90b6e2bca45bc187116d2dfe2db87f696fb16ec2bc856d01fa2cdc114828a96f71b9c3014b79840a2c72559c5610b7a2acc3694b77881627aa5bac40b119d2dce01a806096e304845af81670c662dbe373863c96932d2431a405580de01545b6c6070dca18025b5c02f00c12da62e285c3005e03a2596c3a116592d9e305806e96cb046c0c14b5f8242053a596c5b90b6e2cb25aac013030526460e68182850716ec1028283053e26424d9c18900f62d52461c9b316822c845af88c312f12d8e579892c91872d8c58f89b316be2d040e885bb01fa0a1c14582050446230c487818903762d94076808b00f606ec03b839316b92d96146892716262ce4006801301b605044a1807b004e014c0ee86030c9b1b9c3264b6396be26425b0c3a100ed2d7e0e88b3696931b5c30549b3969226ca5aec06f0c1617b62f68615014d19462a0889e8be717cc3284b5b8a8224525accb59126603d44824b5981da03c448c4b55836a2c62593c08300fe227a4d9c1d1164e2c7c2dd80fd050e0a2c146821b044601dc5a58b5512f2243c4c88927037603b41c98b1901060e8c4d94b57924a03b44864b559322250c0c389788c471b1c3114b538b6e1e4a5a8c5bb02c61d3a593c5bb0b6e04bc0c14af1840a0a345784b1f963e2cec4d44b1f964e2c7c2e285c103b2068c0e68b37137d2d3e0d885bb00de2c64305828d0bda0a0c31a820502992cc65988630969b16e42f38b1913e62c5c0a44b4583a208a2593cb27168a22ac48189bf015e087448e4b4b81c62ce2593c5bb164e0a0a5a2cb45006a010a5a4c035024e051a578c1dd15e205325a3c6e50c612d1658f8b3b16812d0e373861e968317142e085bb0b6e069c0d581cd167f04a40c14b3d80de187c3738608967703f42dd81c705460a1a58fcb1f137d2ce62dd85b901a92c7e58f8b378b7603f414f82869667040c5894b1f8b762c7c590898d0e76071c4d4818712aa062446a821d123a00d45994b358c2e1b1c31b4b339206010c05788aa96631b942fb4b2f86520112590c5bb0b6e2c82596c37d06c52cae2f98638965300bc02146bd8dda1af2593c29f137d2c9610e80ac964718e403785f30c1d2c6e2dd85b916352c860e6817e82932afc4fc41438286003c0a44b1f853e0a0a58ec12102992c6e04680d896330774037864b0dca181a2f3c5b90b6e020c0ee864b0bce181c037839516292c5e2dc85b707362c5657989e48d9f049c0ad45f58bea1b3a374c6e90b792c4e2dd85b901b12c462bb856d050b0c141d7840e85070a14038828285cf1614173846507e12c0e5818660961f161421585a8961b04c40998580961702ec06f4b098db619563768654960f07641484b058b22160c2ef822d0b51197e37b865e96071bdc329465783fe04b62de812d0cad2c06315868f8dbe1a3a345c68b0d2f1bdc34b4aff8c5619d636f86568bcb072c0be42df879e0f4c16f800b0cea1b942f24afd8a3a116c1ad838895f71b7436f86a895f3094c577812915ef07340be4af58816101404b4ac785922b1a579c3a905920d9a42ec4e509da21722d6c5dd0b592bc631886e50c95095e2dd825d04ad2bbe2dd825695db09842ed4aeb80e6044a574c6c70c2d2b9e1828ae58996134c2c04ae3897e2b862de86b1025b1b7c377412b825604b42c04adf8b260ea41824add8b1e169256dc33f00892b6607d811095af0ecc03b4ad588c20e32569c56f0af6103a568c0fb02252b3e19c8044959b11841c84acb8b6e16ec40d433b8676011a564c2af03c92b1e1d4835e893715b42074495893612542ed4ac5913610f44514ac3881e164c18ec3a3063a2b061608304957f03fc24883a509052af61d1832906090cd619a8044957716f414886eb0dda19b255cc5210aee15a455bc46904ca176a55ac4690bb52ace37b86e89563167425c8aaf8db61abe37686ae955b16f432386d10de115c62bf85710202040c1134aab8b660d1422143c5878a01da554c09501a50f6e1ec83db00312a9e2da81f104d20902552c1db031d216e1dc83bd10b5) (ReplayFast.packedGroup 6 0x26e224dc3a71649084e109849b03aa26ca24dc5b70936084c21e89c303aa2cdc4d7453b9676268a15fc5b70b7608fc4c38bcb039e0afc0c1896b13be046c0de853b174a27aa29dc5b701020e5415e84c1076214ea24dc3ad0a6d084e21e80bd0b6e16ec11f85011796073c0c1811b057e2e9410942bf8b7616dc0e78183002e16e41d68366842716dc4ed8963076202041cb81bd0a76082626082bc807f16dc0e78536800f182c2fd8040800716dc038807301f2001c03c8081000622cc4978b2d0a6e25e2001c2090b7216ec40a80ff01f615b42bb840f01fa01cc0038081000608fc60489c48007000c0038081179603fc07d8981041216e42b68577081e0c9401f8846841303fc07d856d0aee103c039800701022e041048c0913b5082607f80fb0aee10f424d8007010203fc4f580731811002624b83ca800f000c03980710b7216dc0038af3001225e2003c003179603ac0398071041203ec07e80ff162a0afc03786090c1a1b9c363861f0c7a19ec34f80090b6e16e45798b4d1236001c04580c5047e084c4e1491b923a246c4e74b4d96a209c44c3491b811608fc06240079222244c003891a8c231844037420980062f2c075807300e216e42db80fb01fa03fc4d98b150a020afc037860d0d8e19a46098af3139a2c8c11f85af167e277c21d8acb041209ca59fc23f0b6e16ec281881a9647246421e8912939b27e421e89cc962b2c540dc81bb0012273a58acbcb12f6002410842bf80e601c42dc85b7164a2c5c60682be939b16e42db8b14936716e42db89c915e610f44e1450196a210f44c342098a0208224bcc003179603e44a1cb53174624d248dc50306a108460dc8c06801316dc6054007837208fc0038009018a0d240b442098422082455947d18c0e01ba36acc0f036625ea312c5b90b6e0e6c5b1460f95e6270a2f8c5f1037e07044b045f192e606f44e742bf95e6277a138c43d08e9082e2dc85af0b6e16ec11f881504e6206c21e843b0a02258c10782071565000e07d80ff000603ac03885b70b76242448c820b17f609c44858183002e304c48e81bf057e0af403f807917fa243215fc0730ada15dc26084c312360c14195840e857b2c8c0a74271800601cc03885b71782000c07f891901f224142dc85b71702244c21e82138a0621ca105c0710b6e16ec08d81210306242a001c5790ada028c5c480030416099c11582bd041a09c404581bd01d6084c08e8c1e857b2e24001820b041a028c2bc856d04ce08ac138807f18260af407f89f9037a16ec15f8987069708fc39e42bf81d601cc03885b90b6e16ec0c1817f002e06141b38b19073a277a15ec1bd041a01fc60980f901d601c45cd82bd073e300a15ec5b70b762d345f9818502fd09c60de80f901d601c45b286350dae199c138421380e22e6c11f8b3f04260abc3e8421392f22f8c4a1420b81f230844948b89014601c407f8c1d000630944d5820b04250a3e0388536842703e449485b90b6e2bcc4e1843d0ea9082e07580710b6e16ec08582af17f201fc0d88c13139e0e7c58c818502fe25ec4d98187118a2dcc4a24003814603e40388c1b01fe000c5be8928800701c40518c1b183a2e2403985790ada16dc610822b18462ed404580eb00e616e42db820b138a02041cb806f0c0e182430586e50dce1b5c2fb85e90c3e19ec31a814f09822bcc4e1843d0186036c10982b900060c1418380408427002c1a5801b003a0da403188c4841730944d5821304162ed4045828d01460af40a786390d462e044e1839b087a0a3a15ec07300e215b42db8577098214ec4e784c3139a103c2d18232851f03ac2d7860f0be2189403780c300fe036c608828f001619b415e82bf0dda1b542b04c25976a022c0758c25183f307c0a64c2580e601c42db8c23837e14dc4e74c21814601c45be4c1f8c721a8c30c80a6983b2df44e44c1b9712028c2bc856d04ce0834115874a983303fc4994c178dae18d40a64c09892e0c941e54b9b8b761f3a5c4c0a301f201c42dc85790ada16dc4908b7d01fe08ac4b0896b17362e24602c5b90b7630141348814973701c403985b71736302260ac5b910612e6e07f896b00e2028c5be896101f224842dc85b70b762e6c4ac823f102a2e2621e8b88973703fc4b5807101462df44b081c1173603e449080eb00e616e42db85bb030605fc00b818506ce258c21e883112be0abc4ae807f163109ae11f826a982701cc0388b249823006c00e8023118a30444e04bb580e216dc2dd811b02422ed2608c38500c5303e0dc81af1325303603980710b6e0e744fc8c0b89ba14ea604c53712e52e6e2dc85b71735301e0e0898c962f0e7c58b4b4996920542602c5b90fd5300e03782710c1a3006363866897ff01c40f24bfd97da22c25fdc5b90b6e0e6c579891297f3264c106890c97ef16ec0e38ba897eb2ec43fe46438c1e05943518642967f16dc2dd893f167e25da5f9cbf312692f8e0948be297e708fc4c64bf1828e2fbe09481a697db16dc2dd819702fd2fae0e4853697d32db40374141806a0664094814097cf18240374be592ee08fc4c94be38b6e16ec0ca81808c0b17ec3024be1847e05925efc5bb02062f760e3828697a32c6c2bc856d16762f4411548d7816a02cc46b4bdb81f203625ecc5c50b8216dc2dd8bd7835606a45eac1c303052f2e2db85bb1795)) (q (ReplayFast.packedGroup 6 0x5fc48f88b3030a01bc010836d16da015a5bbc50312152dce2db81c912352d960de895891e702bc479420f874e083a5aac0bf000616e42db85bb125225ec5aa80d896c703cc07b8919163624ca5abc1890f3d2d466028c14829316e40a440bf817e2d262dc8786965b0da41e44b11839a01da565c23f041a1f2a559c3b1173127de1d8853a93bb03bc07689b31223102c48849c78b7216ec14149b381de03c44e44985969201ba33dc1b7163919a6373867a8877070c03b4283847e20520dac06f0c0e1b942fb804100020af2091c2af022102fe05f8123036a01fc04089c5167626ca0dac0bf036a10ec14181d1173e230a0dac1b50b7202fc2358985138e10ec55f85b90b6e259c4ce866915e603b44ed839d169e2e4c4c0443b836a02fc091843a930b2614091826f17320a0a4e8cb9904dd0a0e05f8123138a06d64c281b50a760a0c46189c685072cec4e341b5817e048c4e8826f0732271c59d81b50816150405c8b57121a022c1418b5c93a326145cc89c7817e048c20583ff122202cc4e349c58b722afc4e2443b8b722afc21d49cf8b7216dc1b34985875e02fa0dac1b5037e2572091c0bf000616e4091807f00f202044d98985047e0ebc0928b81157e0ebc133846b0af215b42db85bb13b62ddc33489670456083410787cd0a0627ca4d9c5b9157e26724c2c5b9157e233411e898089ff263411e88d4824716e42db8af3024510fe18683be824b071403b4123824608fc05f85b9024a0e4c27f840b130a14ec4f28399087d261648982670af215b42dd8963045625a610687ce89ff02fc092839508d616e41ff8abf0cd202cc4f44125824602fc0928b3f0816244c1ff80b313b9049605f83af09fe049429dc5b70a7513fe27f83ff016627da092c0bf075e048c0dc80ef0b6e04940908207162a13fa334cb77122913fe205891c840f03bc103449b80ea078a1d2c3a5076627ca091c5b90b6e2bcc05f85b909fe048c1cc839d087f2afc4ed4123817e048c5e5840b12160ffc0598984824713fc0e080ef017e126c33481250246102c1038912824702fc0778125087e048a092c40b12120ffc05989688247070403786070dca192c13385790ada16bc2db85bb08160ffc11589b3139e06040c281dd1762149c15e81230249273e30586d70c6a181c37285f7002e046c094814f029a13041068b11120e0c1c15f49b3934202cc4864669817e000c0e18631875e01da24dc1c101de2564205849a89ff02fc27f85b913ca18c41ca8abf13e518c64c68bcb12e6099c2f880ef0816081c48e453b83a614da27fc3b308160ffc01f89850166242a263c1b3037a2572262c3b301de102c01f89590937081c48542138766083e2db8bea840f022c1068b5c817f16e42db8af3042602fc4fc89df040e01fc03c89a3119e2cec4e4820f047b070c5f64207842602fc4fc89df040e272411e89870a062d4a11ec0030b6e16ec5e581cd164225ac0c1828b050e06140df811b040a0a340a686310dca192c0ee853a840f084c05f89f9040e2f2c107cb3f130d081e05f896b042627e41ce80ef038201bc30686c70cd210fc2d7823d04e62b2c107820709fe2aca11ec0ef038208f409284c7098a2aca21dcb3b13890afe0108040817f16dc2dc8af3017d09be58f89ce828b051445b420b803a015a05fc43d04262c5c078849b017e25fc10589c303a2071c15f89b2841710f405f897f093606b41098b1701e2000c11f820b038a266403f806f0c1a1b1c334869f04de0a3408b848508e5082e21e80bf12fe08fc24d81ad01e2258c090820b041a2c8c20189dd016a23ba105c273182e199a05fc49b035a084c21e8b1701e2000c0e68bcb0386270c4b1899900fe01bc304860d0dce1b1c30f8669017e09cc1378205041a0a345918111015a036c04280c0817f084c58b80f1093606b421e81c3133201fc03786090dce17a430386e50bee2f2c4b189e5039a270c03a820b087616bc05f823d024a1304261831d13c627441938023060a010415c830f001627740a5840316ba2c8a092c06f0c161b5c31a82bd02a204941078ab28937000c24d8076857f01fc15f449b8746082e109843d162e03c44ed8081093606b4037860d0d8e19a4596897f0416270c0e881c71367258c5a78998841710f44ed89e5041607144d9420b887a082c4f24b2d93b627940e189b38a8226624bccb790515126e21e89db0102084c4f28b1701e2000c2dd849b12fe06ec037860b0c1a1b5c36386350cd225e44d9828b040a2c744b1821b135d25e621e89e50376276c078823f04de0a342a081e51331082e07881bb0415126e109843d13ca2c5c07880030b6e16ec5e5818312c6004c08d81bf00de182c36b8635029a0814056828b164608344e142138b7216dc5798b2d042616dc4ef8979074e126c0d681c903a607540e789a312d627244c3807f024203bc5a88347175d2d461d38b4d8b6e2c5224dc49b12f32cb44ef85b713d602041ca897900ea06b40e981d5039e25ac4e48987024203bc58a4b2d92f207544d98979087a03c410985b90b6e2bcc5964b3780fe01e44604b2d839e074c0e481ad00ea25fc4cc8963024216dc29884c1029e18d436b863f0cce05940ed826e800f001c0374b15975a0af24bcc5b712370ec429b42bf96762662109c0bd0426246c0ea82bf1391246e15f89c9166e) (q (ReplayFast.packedGroup 6 0x14f44b745ef8bde149c5bf44ff92e6083427f4615801e0cbc02344ff8b7227cc27f89cd06da1f6a307c0030412226a305c3a300ed180602785bb0b6e070c0c1800f00ee0be40234209800622ac1ce82088bdf16e42db87e90fe60d143ee4537809e0ec42db81c30a6d14ee2e085c3071a16e4591891511620db442c4213801e010a104c003111a227c4458883037a009c1b6807d017f2fa402b404f809e02fc4ee8942817f02fc494821316c502fe10989b2809f000c05f8283128614ec027889913560abc036cbcd0221013e2bc856d045616ec11f804f12c625a4489404f8af215b4115806d047e013c2db85bb0c1608fc2db85bb041a08244878bb10c010d264e3843d164608344b5404f847e16e42db85bb0f961f341a382090a060d2404589730242081c05386170c2a1b1c36b85ef0c82188400581650182006c027818501b6018446a460b92e6140c5d8895f0c030abc3fe453b8506250c2bc856d017e08ac03685b912f625fc4ac890b131a08341ce8501040e2afc001888f0b8617044c0807d117a00bc29d83890be30c8c023453b805e2f3403145018b7214043f545298af215b411580030b7216ec446888711322b145654283839208461d88076817f02fc5b9894304460844138cbcd15b108462bc856d0421088e00185b90b6e16ec44c889b115608fc281881108162b12108c2af044a24e40564149887a000c2dc85bb0506226205fc06d000616e4447897f16e626341ce814500de02fc001888f0b8616fc021804b16d20ca4196849d15a1051630686c70d3e05142058986828b25fc4c6839d04e2248a05fcabf130201f459488bc80db01b40dc81b712c101b65b2897a80d326bc21e89b8807b07240f24003807a2cec0018069029200f2001c03d00d2000c5e5806d0be22d2c5a080bf0e762ccc45b40bf80d200f42f888c3000607442dd828b00ee0ecc1118529121a03d44d1406d807a01a400185bb03a20a2c1118bcb0a522d64108898a80d316dc2dc8af3007a000c2dc85b70b7601a406c8013132216e42dd80690006036400680130a7600f45a9806d007e2d2c5a081450e7501b601e8b1b03aa2df2034c53b0a5201a4036803d017e000c2db85bb124224943008b21039a060c0c282870516046c5784601807a16dc4c581d5123505260a488c28a532e0401e85290be2230c559803c8be32cec01e4529807a15e42b685290be22c6c4798bdf17ee0a7411445f180fe00f405f8bce8a5300f429481ad0be22c6c5be45f18b7600f400181ad050e02fc49081b117662492294c5f1007a2d4c3008529163d18062f88393173200f22f8cb530a7600f42f88601039a075401f8b1f0daa140c5a789628c032c6c5be803c8be314ec01e8267017e249449689210be20e4c1ce89d08be302fc01e80030b7601bc5c9860b1316248c36b81d50c6a25e229dc03d017e000c2bc856d0b76071c143828b053a249c114403d817e00f45dc80af11d108461d9853a807b16e42db8af3007905261d6853a807b00f40a48bcb13162c6c5c7803d02922f2c4c58b1b16a62f2c1048b790a06183a0a4c03d042202fc2dc85f10c4a2c6c0a480f316c6243448e8abf16b50526108803d0be2189458d8b8f007a17c41088625163615e42b6822b0c9618041cd839d072a05244f94601962623cc58d8b8911f22374037860b0dae18d430386e50c0206145a98b190a4e301415e8151068a000408e820d00ae241c0cc88b08c972e6c5b64625817e24d44c58925125a24841ce862501e62d8c20589048c4b01fc05f8b5300de181c305860d0dca1b5c36385f70c9618d434f8625120a083429389848c4b01fc05f80030b6e16ec3128013030223640c281dd016a15041468931170a24ba312c0bf0006102c49980ad040a100c0a684731262000421080408c1f02bc46f420996ee247201fc99912ee140c4d4403d876214ec1d88211017e00fc58d803d01e62d8c1ff88d7122d00f610883b1007e2c6c46e83b10b6e14c41d885b900061894108803f163623cc2dd80d9164a073c04284c7098200f45af81210c72082435186190c1e244c10680a68c1f16e41ca8abf0c1d23e648680af11c5189610883b1007e2c6c31288dd921202bc46e462584220ec401f8b1b11e62c940e784c7007a23e43128b8e91f316dc2984625824208241cd8919015e23e201fc4c7017e248401f840b07fe24140598930807f02fc01f89230242249403f85b716c624cc3128b1491e7000c5a58b368dab2c6c01e4631981e1b544bb460f91e62452108cb530b7216dc5b9821104de18c4281860e8c6308445aa81c312f508460018211024a16e42db8af316e617c410880030c6201dc0e18b1b16da2e3c5cdcb1b16a6140c01e4b6d96362e22318c0bf16a6000c49a8921125a262c1ce8be3047a070c318891f11662d8c08e80790a4e0af24c5c0bf1285084605f821100ea2dcc00185b90b6e16ec5cd83a3125d084603a8b73017e000c2dc85b70b760ebc5b18ba3179608445b68b1b01b2004c0ad8af317962d4c26a898b1712140c29e89e29317263429e898a974702fc1d78b6316e617c403a80030b7216dc2dd8b6d17372c6c06c801303062bcc5a9803d1712140c5c7c913015e23ba5c4c91d16f302bc481403d807a2e3a5b6c081072601d405f8b530b7216dc2dd893515e62e8c4968be3047a) (ReplayFast.packedGroup 6 0x514306404f965206a201fc03f009e249400188890b8a17045d080c3123e248c0d181870e7500fe027803f1386264c041826f011215044e2408392c2264c0018899011227140418ba11289020e1d9808301da2442041c11d01060e540d88b4c8113272421e800311322e840618993128a17142dc85c112f6068c0c3873480cb00c4023403f809e16e405f8065157e00fc4cc8b9513c900fe02780bf0b72019455f80c1030200fa036cabf029100fe02780bf00ca0224036803e82ff16dc2dd823f069101b62dc8abf01fe030403681488183131c07789a912e627cc1ca808300de1824373861f0c7a030400180c31155030600188ab01de26345f9812102ca06140c488d516d6036c0608902811316e455f84c701de02240bf8181844605245948ba10b8a17042db85bb030105fe07784c7011200fc2dc8abf02922e841ce828d01de2ca42a088cd066a25320a4c0030ca1022614685b9157e03fc00188ab135227cc5d08395010625541a38b1911aa06140c38b6b131a043c0bf848280cb013c00180651136030c001814880cb075c05f804f0006084c03280891146030e2db85bb17420a3c0214089873a03bc2bc856d087a2d4411580fb04e2000c088811701b61214442847101121a94061866b0c4d0516363869f08e101960278065069605141048986828b075c2bc856d087a2d440a280fb04550d2e001888f158a271a032c22300c9084e26380ef000615e42b688ab12e627e458b843d16a22e84102822b12aa03ec08e8117029a121431c86a30d4211b20ebc0bf009e131c0778003051a075c44d899913be2e8458b8949066a2ca446441d7809e02fc0eb834b04262ca40018ac51691084e1ce8223098e03bc2e285c10b6e16ec1d28ba1030306ac1098180874b000c56288a3171a01bc30686c70d3e11d21a5c223051a131c0778003115627e45d08b17068e2ca446a434792aa0cd603d818d1631088e00185b70b76224c5d08223051f003c0178bd90301088e00180431125075e0eb814484130d2c1a3833483af013c2e285790ada170407d810b0456082427f8ba103462daa0a2c04f017e0194147839d0af215b40a281d704562ca427f41d7873a051405f804f03ae01dc1d28223068e0d2a1d2c003111e0e8c1a54145809e019405f84c701de082419a88bd00f60514037428f800617142dc85c10b7622ac4c68bf313f22e8421e81a312aa061c3cf40658006224c4bb8065069505fe2db85bb00ea0e940bf81850bcd08f611f863d167e05940c488d4807f16dc2dd803f17ca206a05fc23d0b6e02fc0e78b96847b02fc108c1cf042102fe2db80bf00e60a3a104c04f04120cd42948065047908262e285c1034e15e42b6822b000616e4447897712b2261c485843d041a08243cb40bf809e000c05f8149913625fc11f8b2912fe26642e285c10b76069c46481890f4902fe02785b9017e2afc29b8065066a2ca40a44347805e2cba0a4c5b9157e000c0a488a2866b08fc02784c701de17142dc85c10b6e16ec0d383350a02062403d879f0f4210f41a3896b00de04843214335800616e42dd8ac516ae220a032c23f0b722afc00185c50b8216ec2bb8893134610f45d081a3127e1e7c0c588c1005e0194022833515b60b9c471899713420f9c40545378b722afc26380ef0006223c4bb8987073610f45948003111e16e455f8987117a01ec037860d0d8e1a7c5e68113090a11b2103c60d00dd02fe02780bf040e256411f8b2912ba25644b385c50b8617042dd81a7071a22e41b681890f39081e02780bf06962ca410344c5872a2e1a103c3b30b72120c242846b098e17142e185c10b6e16ec0d3838d098a08fc103899d119a06243d0879f068a1e72103c3950a6e2304041820716ea22c229bc395047e03bc2dd807d06da01bc3ce86070312062c372893f0d0e00c41df8307008913162638977117a260403d839509890d2e594823c81830224060423d8b8a170c2dc85c10b76069c1c6823d047e14041a5899d13d6062421e879e8a0317142e081a70b7216ec46088cf087a08243cf434b8b7216ec1b6879d100a062421e89a2847b17142e081a70b7225dc45e8987130210f41b687af04132e8445b40bf898e03bc001888d113e223c4498083072a08fc090806f0c121b9c30f863d02ca06140c481871106222c01a888500c2022406d80c0809f000c2b685b70b7615dc027807101d60824494892d111224840de8c13128624d45f1823d02fe060c1ce891f116606140078027069602fc03e892f183211ac07d8adb081d0d2e001888906de0db44958335125d0826104804f0af215b407d822b13560abc1174209809e01c400185790aea15b42db85bb0a76082444d896313ca14dc1158913041a0d2c4bf8183002e185427089e3157a14f44ed434b8b760d2a104c04f01fe08221a4c50317e908262bc856d0a6e08ac29d804f01d601c42ba85b70b760d240b08be3047a05fc0c18185002e082427f861509c22af227fc0030b7222344438ac5041a1faa104c5750ada082430a84e109fd0d26280823f069217ba280c9591216083428045ef8b7216dc2dd87cd0f96140c4e6453b9826013a29bc0fb009f013c00186011111013e02780030c022262027c5370b76013c2db81c302fe061411e8be301de182c300860e89ff17042e1838d0a7613fc2f7820d12ce)))) (q (q (ReplayFast.packedGroup 6 0x116c3784473890e11ca462c0fd00ed230e1d183c8918313b425f88bd955e167245cc4a3097922de51680b3142d22ce2ee858f085e22c6117834a8c7b0a7c31e415f89ba057a029c60500a517ae2f5853691572bcc56388a78a3a13fa045c08701162862451c1c70511228601c8146913f00e400c489b895616542c040c3835e07740618164913306bc08f818702cd220e1d48882912f19d4337489384ea07cc128488f894212e2446c5df0bb5222e22f83f091130734144488787ae0fc2442c42b0ff9220e164830485ef13dc26342ef85de004417b48598a3617d42a5480b83d6180c0fe48058bd214da3fec45907ae0fca3f4c55d096d1f7634686af096e156c1f447db87aa109c1f947d187ae0fda3e6c45b00be033407447cb8b2e089a3d7c3d507e91e9628d85ad0a111e861ea83f28f3f0d6c03e479d82e6095a384c45b06b61132383c45d019a113a37bc68f07d51bd61eb844c8de70334378c3dd089d1bbe12e85da8ddb043403b46eb8b5a146a373c17309fd1b9629d854d0b3d1b7e0b98250848b07b412246d7978a167a36ac4a30a111b4e1e784428da307341268ba88d93116c22946c7804601fc18880408d8312a422a46bb811a2f0a35cc47f07ba1132359c101011a0342358c521071d0cee019833a80fb0f7422b8477089900a603e802906e2015a04ac0d101aa025422646ad8962075a355c4d709b61602352c4b30b011a8e23385da8d430b3415ac2cb0b010ab615a82ad0bb51a7e1d183048d270ca4025468586420c12154c2a90bb5048e07d81228d071474262411589220452340c1c70546079233cc4650bb519ce13c80768cbb042432e467188520b9e1ea82e68cd70b1c17946658766192232ec1d515ad09060f682408ca311941f9464d8256051a150c2a10bb5192e00b82f08c93075429c464782422d1c31d814d02d2081411d82808c870104598867a8c830ec4560463d840a08ba0d2c29f045d06860d285d7034118e628e85da8c6b2b8425e463185820bca317c51f034d18b629d860705250b1e16382c50b01189e0ea82888c4b179c29b46218b2e08921e8c08b014d0b7e1e882de8c3f2b7c207443f810210fa23ac39f08e9185e2dd8af88c2b06dc5b842438b6a090a284c5b10a11141e2d885068a0b16c4282460f87760dca120c5b50481110e2d98442888316cc22042458b6a09120a2c5830289183636f86b08a531bb4294400b8dae002a304c6e50fa1181e33986708c0719cc32e46018ce619222f7c6730c5d17ae35686aa8bd31ab434945e78d5a1a122dec6ad0c5916b636886c08b571b4434145a98da219e22d3c6d10d65145e37b85168b4b1bdc35d45778dee1ae22b6c66b0d49159635186c88ac31b1c34f45158dce145229dc6f50b7914de37985bc8a531bac2de451b8de216f228cc6ef0b79145e3698560801717ac00545158bd2002a289c58f161d14062c185ac89ff16dc28a42538b76094a263c5830b490fce2c283f2889f16e422744c58b6e1462228c5b908a1114e2dc8452889b16e422643f98b0a0fe21fac58507e90fc62c283f087ef16141fb44718b6e145a236c5b70a3511562db8512874b160c2d343878b0616aa1a5c5830b5109662dd825884ab16ec12a42518b7609421a4c5b908a901be1a1806e868f000c5c5433580662b3a196c00311450bd600188a0851f000c44d42718006224a137c003111d09ae001888c847b000c443422380062212109c0031105083e00188888413000c45341d7895e00620d9c5e30bb50606368864682ff0e1c24a41498a42068a0a2c43115b9030e326863c818306f4077823f163a09cc31a86d70ccd01be59d8024809f19ac340403f80f606340138052804b013c01f80030b7216ec07c80d9001a010c44d889901f22ce406d8b4b1636000c2dc8893110e2e344418885036603cc01280c100a6180c3738609098a01bc44f839b157e228a060c003030a0624589888e809f013c01f8b1b0b7215e42b685bb01f203640098bc9044e0abc5e840bf802a0bd2027c03f0b7216ec07c80d90026013c2db85bb17a9013e2dc85bb007e03e406c800d163615e42b6822b0006013c0218898809f16e42dd80f901b200345a58b531636013c036c04300d3000c44b404f855e010c5a880030b861704446889b110e223c10683450a061f7c455820f071900fe01f8bcb009e27dc4a1404f80d200fc0278993000622645e5897b138617142e185c11742010c4a281a3005e2da4019818711d2231406089c0809f000c44c8bcb0b8a17040274069828a00fc2bc856d00da02fc0a48271044e01a406189be80d3074c2bc856d044e2d445cf80688293170c2b2856d0b7e012c0218b690232044411c843501fe16941a0849c817f01b40a2823f007e2f2c05f863101de17142df85c10b760a3415b8ba10096010c0d1800f005e2da40a4817f040a09ac33286e70302266447788c9116e03743834181967e26a44aa811f047905fe2b2856d0b7e08d40ae84f3065a1692036c0bf007e2f2c4fb806c829327dc01f406d8006224c2dc88ab00da0d2a0a2c03f179602fc001888f12fe25dc2e285c30b822e8402181a3005e2da401988df117a22dc4be80c1871e03741b78708817f00fc5e585c50b8202fc027cba1009e0302061c17f135d03060e281e2817f07140f2808980060abc44b408380de) (q (ReplayFast.packedGroup 6 0x2fee5f680e097f306341014bf78b121fda587cb0f0a9a156448c498795621b6c2ae898697eb04f427688c113022fce2a9897a97db18ac2f786750a762fae2ac81fe87e310ac1f849398cea24e25f4c13d10152f9609e873895ef2bbc57b82528e6b04f439a4bbf8afa09422cfcbbf0b3d2f8e5f084bc961f1b5c28c8553161d2f8616983f697bf07cc13e825097ab16545024bd188b20f5c5e7c03907ed2f365d387b8978322f449a4bb9926a247648e86b4976b2b8449a4bb3813e0faa1f4c41305b60fa24b3c5bb12cd2ec601c82f2975f0f3c46b4bad85ba1f725d4c09f16992e9e09e8b70974b058436a48f391e60fba5becb7d0d692e8e0f9889304ea164411685e504490dd62d88374973f16441168224973712842c38ba68a2f07ac2c58516960f099c5834915922a080a5c6c5bb04be03345c64b9992f612f25cbc13d172b07ac0fe4b9387ce22e21bac2dd0a6e146456f85e70c1a0dd40c587629597117412f8aca937f26fc29d4b8f827a080a5c6c44f0ad2176a405c80b0a752e2e12d81f304ea094a556caad03212e2601a8062970f24541004b8183b2068a5bfc3a109392d364998b4c96fb17a41f74b7984ce0a425bbc13b03f92dd602681aa8cb7196c30185e90a76155c1f64b7385920ea41b04b718b62128c5b6cae1097125662d884a312b12dae2c985808ddf16ec377406d855e01b25b4c3a107952d961b383a107212d8e039828895f7122c57d859a85db119417683f696bf09844464287839a040c1434b5b817209125acc415167d2d5e04f81fe96ab160c2ee85da96a316d446e4b4f8bd21ad2080c101011a034a5a6c59f16971b6c578c6550d1a2bc25a4c55f07d523e620888f8967f13b456e4b3b8db616824cec5290a321b6c33a899d0b392ce64b08366966f128427288e2900b20141f64b338d7a1b2c2a24b2f8cea080a592c4a70f492c8e00c81fb163f0f842c0468b879e1b4c34583e8812f02a41f08096963b00440a3488d8b06223258dcafb0b412c0e1228b0317552c5e1e3843509392c5601c839096270ba41c84b0f8cea07fa3d2c5b10f492c260e181e495f31b6c2cd4adf8b622b7a578c3eb15db157c0ff4adf89461e9256ecbc50b4126d611889b492fb13944be494d89ce2532239c39708e527ae28f89ea80af009c02b43d181e20f42497c45b125d25162c2894495b7071c46247cd84be1f320dcc1b917c111d607b8474959f11745674aaf88b22aba10bc131042d272608289c8931711a44c54ad783922b224f2c4e5111d057e0e9815e8de71174379411581fe0452105c0790415035e2dc85bb01ae00542db80d500e60d9c0818024899b13344f2491f8bba247a568c36306c20f5c16183f68887156c2214acf819a1142565c0cd089e15fc5774ac58766073c03b4ac18b6a146a55fc13d03212abe0668aae957b07cc1124217842e057255ac12702b914461d681cf0a2214d2559c1090905257e090895e8ec70b7445c4761909a149c42844eb8ec613ac3b0475b85ba0b6c3ad4aaf87ae113a502c581058e27e6256801893ef133c4b445e5825e1792083c08d020d27ce28e84af06b21152299c13d0df114c629880750a6527ae0b981a293cb15bc2b385750af62c340e2815a93c7044c2f08110929b161c250894d0b39277e071806293bb0f3c1f449db8d1a2746353848c939b04744bb45eb8bd612324e4c44b01a51b8623386e0938f076c14b49c588ce1e824e1c4650dc30f541fb461b836206dc5024057831a015a2b6c6e10b410ac62b6861a85530ac415449c1823a05324dfc603040526e63ed83ca935f167458481fe9357048415e49a9827a080c4d1c915097d26860db8b5e851f0f54445406f80de0a3a4cec55303fd266625084b6932f1954101499388ca1e824c6c35b08a9262e290805f0721261e32a81fc930304f425f49298b2208b4494497f813e0fba4bec88f12f724540fe434b8bbe0d2a4bcc58f125123be4778bb692ef06c415e497383e625be12e825292d704740df814e805f00bc023496987620c124b3c25f15690f4621e80c484e703dc0e0827281db03b41e8496381ea2eea4b0c3df05a216024afc1b702a5257607980a6878b10b41e2849c92b3146c2d6850492ab16b434e489384b6224a4a6c6db0d5e12da4a4c5bb04b6176a4a2c3d51287165c2c045e18bc22bb249fc59105ed24e62ae8200926b128c25b49338aa2154c47c493189da24c42d384b90a9e15742ce8b09040124c632c86e10402154c2ce492f86b60e3a3f4c6750c1a1fa40ff46258b9617241aa838c8c1f1894307492d84ca148402f81a6817f003405f46cd8c1a1b32495c58d1253177c1d249278a32249633a81fc924710c41a549218bd6122a48fc42f069524762f483e8923711a41c6491983fe180c371859e922f12e448ac5a70cb1244e0f5809b03fd24460f581fe8fb7117c3ed412d825a2eaa487c4a3097124362d9853a92170d142824909813e07fc4778907882e24161e783ea92070d1428448f987d623ce0ff88ef8c061a52474c51b0bea1512471c51b11bf169c25b45498a3617d42a448d58c06235246ec1ed0cad23661ee84528697163c1a546f78dee146246bc80507d12356371859c919f072c097815a8ebb1d9c16c875c826b04d409b8580919b160409b8aee8d0b0b0434241e1855e0782464c36106ce) (ReplayFast.packedGroup 6 0x124401d41398322118c12f85bb093a043423d8b39026e038c1c582d3126a1ad430685e913ba1d543de8c330cdd04de1298af715de086c09b81388f33235c16d87aa8e0f1c1c416417f916606420bac779032217742c7842f098e138c5e6403b832204340a1842f0bba097c23185bb16aa160c58b849d127e012c1d5817f070609f41288175007630ac60d479785b622e2345c8750d16218a1a9c19104be03341298aef039a04341a947078f7604f461d46e58b1a177421a856d89e6131a1a9c19100ee0d4c23c8ace8aa70b6c41e44e784be2de412943c3906e20cc272852716e10eae1e1807686eb119c1f9427992aa2aaa0c8c37510ee09e42bf819108ce1e64437419187560dd413c81f309ce0eac0c883750dad139e2d8879717d21f821d5c7bf03210dd613c857f0f8e119c3cc82790aa61f1c1ba83ab03e607a4372860303fa04f4622856c8757119c2bf825f019a1c1c22983ab09cd0dd63e384670aa609e42bf83750f8a241c5cb47c78aa606443e3841510d51f1e13c81f30aa623343e38c051071233613c8553032215fc383846b03e62fdc2cf455384f215fc2a9897b0e75154e2a9827903e621bc20a87b90b622fa43f3486f8aa61efe13c81f303d21efc614879a8f7f16c461b479988220fca3c0c5b103d230da2a9c19104f215fc1ba897b0f91139e23383f701d20dfc568427989ce1f0c3c084e70aa60f5413c886f11991e062a9846709ce1e044fc886f0f321efa552c5b1182927e627387c30aa60f544bdc5b1119b119c5cb47b597e612e23ccc3d5172d12ae2c98581095627e22a9c4e710ee064427385528f2f16c409e85190cea18345ab45538b62219c3e185190cea18342a947818b0a097c1eb80cd119a165c3cb475f92f61e5a36bc41d0f69179617283f689cf2e4c21184e68adb300c3cc44e789ce16cc59f8b9289cf17942338aa50dae09e443986d704f22e4c25187350ada13c427382fd0ebd15b62b684b889cf139c3c046d784be17941ea86d70b2e161446680cd180a119c5cb87bc92f7097c06686f304a6120423f827d00ed1e5e12f80cd15be1bca36bcb930bca2d644bd8c450f2e162421186d692f72d641ea8467172e0fdc2aa85590b620b4c5cc48b992f622e25acc25f16b12e4e1ba8191172616cc1ea846717452e5e09e8b970a312e8e28c8be5172f183433a81fd0aba2f8a5c9c375172609e43c24b9386ea307c066887496b32abc0668adf89022222552c4110f41248621487a08bcb06443be85e5180a24845cb887292431cec30bc4ed174d17962f2827984be09e22f2c1910bca30145ac877c8bcb06442f284150c2e2e8c3e346178322179420a825f019a2bbc0b085b115be0d0c567846b1241179612f80cd15de058441587b910d604f4552419186ea21e41ba81910f9109e60668aef0c2e2bdc2f2825f019a2bbc09b825304f21bcc23f8138832306441ba81e9120e30da0c8cb9306ea06444838875172f1464347863e8323241c12f80cd08ba2bbc0b081908ff32e5c3fc4c2b87be226a5c9c37510d9154e09e8b8f1726154a552c4ed18922a925d1c13d0aa515b62d3856c96e314a43748b710d9616942a3818718952d5e45c894987ce080a220c4410ca50dd61ba878a924b18344f2476388ce1eca1c0c1eb16ad0dd61c08c0506ea2e8c3b187c710732fa43fb47638bbe1d8c28c86750d1e20e44a481eb124a304609e873a929318fc3f348398f7a219409e8c2a87030dd42ef858304be033422e83dd1292114c5b9838101d1064609e81908f6710ac3d047a789e605123b1c58f08ce10ac1f884c705a6138c5da43759822311c1ba8c050ec61ecc3e383450c1e0b4c16e8c0b0f711d8e3c98c050a36169c09e88b905a61dc43b18c0b0ef90dd66238c11189a301441387a7106220e41a2860f06ea0b4c605882a98a70eec2f54c51882e027c5a4c5190cae1a3c5a44c118eb2311c6028c4d18a214643478c110f5a19c431f87b898a3311c3ac8c4f980a271a626cc050f7a271e294866d138d312e2518506989318044874c478de6120408b48cd8b76233457b4bb58b622ed2300c6010d6d31162d985b10f75310e0f58c41827a30fe4bd890e98230ef46084c3d85b613bc1e78bb8912f0a4c44b81fe98771eec25f860d0c890f061e0807698730fb45a78934986f04f44934b998f7604f45cc4ba5868a0dca3d5c7d717d21eaa345c34505ba27743458691017216b45d28aee986b103c1d78482921307ac484475383b61d4a619c1db0ea930c61d5836288831a5c2204c2f806e03a2444caef1112094a616c09f0cad30ae04f8202920f16c443f448989122bc4353436187560d8231fc09f120d05960f586568017047c005863f02c930a62d88c0290df16cc2d8886e980b16c460245538dca180c0fe85590aa61b5a613c867083e210a612c1f904a104e609c817500ed308e2c485870fe930861dd8544983f097c08b80fd04a530760fc82529837097c0fc801901962bda0fcc1f903f6006260cc1db0f89305e2d985b110e11b9637186e496cb2d941c74c158dd21a5c5554c138ce20f2a608c4210bd5303e576844087f310441fc4c0d81722aaa605c46707e30f541f8466f8cde0a5a322c1db04be19143378aa502c22de41284c078142037a602c5b310e5064628d8181032201340744c038b121b5a5fec5b3175d))) (q (ReplayFast.packedGroup 6 0xdc64a5894706e222d2068c25d01a11ede36b87b6983f10342c04c1d8d161f2a60dc597081d032622e80c8902316cc2da8810871311a41c44a579836295c1b78a2a98370dc41b58a288d131a24334834c983306fc0da49b58b0626d260bc5830472239260ac2390f952dc62c182311375040e01b8b7081a3095c08182508127024c0684c038b1e10ac26348038b6a200a5b5c3d516d52fe61dd848c97eb028432b4bf381362c3a55bc521156d2f3612d8254939f220c34f838c8d9300541f186c9139e11320cbc25d032e071c577810300ed2ece0b9825d175f018c0d4460185ba24d20c9c1930c0212f25cec30d17392e56040807f13352cce2c184fb137523562c488d5172915762ae81fc912b0c9c27d43c588222ccc5d9841d0846174c2e7889516522e840258baf179a2fcc2b483c5022201d45fa883303552fd604d853297e7012c2c1810f04722fa619789ba979b16143ba4baf975e012a44acbb3083a108c05a85830b0a225411c8bcd021e219a5f1c0cd17152f365d9841d0b0a2ee604d87229767027c2c285830ef52ebe5d0832f12a12e8e0b98892878b17442e383c500ed2e764eb803916e12e660df81b1134d2e4e08e8b7f8362053a5bcc4a111c518c6019863096e3161431845698ac615a407f80fb081d0f1623d83c48e43027c3904b5989ca21a25abc0a10e012cce04f8b329673160c3c64b338b061614276877a965f16541154b2189c20bf427d4af98a3e12a427f429184d22a9c14881611701221e0ec88868d47161413286a2953f04f43da435386a62a7a3eec7dd15f12c7e0b782568c97003c3254b178b661462369c6d300312c061ad8ace95ef005c007825f184927262c285b908b2176a252c51f02e60954128857d0126272426240578c662dec02b84a505aa238a571c46707ed2b7e0e78b9c95a301e402049f985b212da4f5c5dd0866131a3c6c4ed09ca1e320bdc13502f50256081824d0129268e00689a2939f041406849a3802a0bc24c3c12f039605624bdc35b0d9120b623c8b7f08991ed6416854f0f6920b64c3859c86c3177441642d18af6113c22982d106c125562bf8573081d1ede3db84170f811b5e21186d6911b16dc28e888c910f128c2d385ad110e12e24a4cb330a09250e07c8b60927f03e406849318a42079a497c4d50d09246e0e58076923303d4053437d87420df4031801106bd233603f8040918712a437348b3819a15fc12948b195fe037a3fcc4230ff1167e20a859e842b07c41348214910f312c09d816103451b7e12e86de90e71b9c0b98bbe8dcf147c373487189ba19ca437c461162d20b62c7882c87cf017c1f344e788ba139a42fc25d13d5015e03d8056909f14744974839864e230a137c45704dd20de22c88868c8f06dc323466d8a521464336867517f20a5a419c1df00ed20b621784c690432c2c405caff176d1fe604d891887d70f3c04e83eb16022c2a142c0a905091f9605482288da71a2c36943c388ba0f0a3f0c3cf07d90f0e1e184530d72041403b47d38032032c60e42b58b2e0ad20c7c163031d09be23b86f0842709c413782128f8f16d42d8881a8f7f16cc2da88148f77164c58f47ab847208923d4c3dd12851e660e181c909fd09be590873b031209ba3cbc2c30031059e28181668f03273c012475f83a2056a3aac3af06090326064844e8e0f165434585808de70b0400c46d38b2e2c7a345c1f50d151ad6039830487fb0ff42c0468b83ee0062339c1d302b519be11c80688c2f185c20e8c268c8b017c48d461790a621b4209887887cf11a435843c388ba11321a9c5a3152105fe13b8672826f147c2db84630bc100ee0c8810f07860d4c39b803b06a604dc435813d17ea0f9c4984137832200ec09b817f180a165c1a9886b138e104441b813d0bba131c271851915c619d44a4435380760d4c30b855286a71cec01d81370b2e06441a9883b02fe313a1a9c4110bba131c2718ba682ff07cc1a94137878605fc01d81370aa710743dc413782fe00ec09b841d10d504de20e84ed026d10d620e84250f5105fe0bf87c9120e10d2270c59309c1148e4d181fc89cf033422943c38fb6064201dc1910fb600ea0bac4a30a0900ee0ba803b180a2cfa0bac17503210e2e16e8552807700ec1c5819102ea305c0f983c310ea0f3c29b85e9176510d629d86030ff10f0e60b87b717d21f921c5c19103e615cc0ba838b021e30141e1843510d50e2e0c881f3085e05d408785dd0ae6131c27181e90786139c1c583cf0f022ee416d87ac87170e2c3de44e789c630fc248c13d0e6510d643983cf0f310f0e2ee843511610e2e09e8797027a16c440587d2826f310c3f3403b832200ec09b81750716305c1e1885f10e20b745d743c3807604dc1c5819102ea097c345438b807604dc436417588ee1bca09bc19108c6097c2dd852316a900ee01d81370273043c0c84137920e06443af886d026e20dc43885290dd22ff4336869705a60b6c42783c702723064273413988c602e4369834301c60e2a09bc7390ebe21b4483813710da04f4322809f165d04de09b82fd078504de4178c3d104100ee0c8810f0ebe30140ba817f027200ec0c8891f028617742c7842f098e138c2dd825f08c6160c24e810d08f604dc59c80e307160b4c5d787068273064448f81430bba163c21784c709c6160c09c803b8322) (q (ReplayFast.packedGroup 6 0x26aa045c0090002081400984dd09aa2f2404540a790e2002400082050122285c00a800d002601cc45788ad116e2b245118a3302be136c26b8a1d041a28940ea829f010b2c8c140406b944a2c4450f40478a8219945194009800208140488a171446002450e820d0c7a2892004c01302b900060488a17035a02140008393075e0e8c5178a2b01ea02045ae4001801a0004023806b145600040048091116d01ae10380810122285c0d6808501ea0e5c5ae40018122029c57485fd189e27f40008a1d00d6288445b831f06560314513406b802601cc0da81c501e1000662789fd014e2ba42fe861916560c1c0d6814d0002288403581b480030c1c0d6800100810536466800180020532053c091142e029c07a8207945e313c4fe809107fe22da053c091142e021405341b58122285c0d68085002a05640e281c7038628745128a1f01e617b45b38081145606d41928329189106d618284c112ba2cd44af415980e601da078c395073228ca062c6c7146102460d68085002a22bc456808d011e024450c815901e2031451981c903aa073c5108a25143e01fc11f840b145e0be451483d107362cf2062c159036a28840e181c5143e28740628633040e13044d0420782b206d451081c5143a03c40468a19035a031410f8be7010228ac0e38a250386287c11f808f04b201d400a8305064e28c42618818818b023450c8159036a28840e38a250386287c11f81c5143a04840788075035a021400a8b6f168605a406284fd0a0610e41b38a28836b02440478013115e22b40da8a1d062602a40ae41b580fe03c40ac8075002a102c517839f036a27f410384c109863164182420780fe273450d853f18b201920dac0f1035a056403a8091011e005445788ad000e0c1c5738a3108060c5c5164007836a001c60c84c1004628c43428a2681e3023450c80f1184d05660398077043a081c50f8159144a023450c8091075e0ea41d88a2f069228a451980f1087a140c1918782843b02040be420782b228941038a23043a251a103c3a9011a28640d68393040e188c0ac8a25010a004c5148323030608ec1e88350864728a41c981ad0c22013c27e8323087a0d461d78a2e86470e4c00a800d06a20d3c15d8369144e0bc4191831f034a27f20acc15907620564048808f115e22b4355853902b10be617c8c1e82b301cc0ac808100ee05f61d18a2a82b328cc0468a1901de06b40ac821f040e15840468a1901de0054039840b080628bc516847508e610e421e8a2b14521a7c1e08ac682b3164c2608a33011a2864077826702b22874048808f035a004c45788ad0b0212a40be8a1f1356087e047808d073e2bd4517417d830625bc0be4159843e0562189c4d909be16020acc01302b106b618981ad0026056418983b51466070430943b5862606b4009839989ba056a189ca1d037a28940d88a2115b628740df83b114650be61d6850d1191069645b8167944608740d2413181ee251c10e8a24820f03d407880f7142e28640838a248107121c1cb80810c121a1c21f816706d22b1c21c8082825f22bc4568405145e04c409983fb145a121c519812f143e005c00782f9060a24bc183832f144e27f418988ab07ba2c3420688b686270e641da8a2914ae059c28182bb0d110be651983a905f211b402383130ec10e561cc839d14562d845144123873207045b340e5944a03dc5178a2501e6285c0778a19011a01cc4a382af0246086408b80e504a211dc06c416781020ed45148a57072a0efa051c1bb02cd022e5108a310a7e28ca039c07313fa022c183804a80e7022c61d8a2b00e60c3418a8a2714621a1426780a31465022e61d8a2b01160e5c62e408b987628ac0408919011628740758c4f01fa27f451281bd036902060408870923321c426080eb00e6246462d83050582317a48cc08b1232287262dcc5b01d60c7c62fca270046001a61dc87100e6302462d4919837a246256bc13503050de61bc83c8923303f4512407f80fe21c662789fc8e630c74513408b81f6313c0454613987628920f0c4d502b5022e0458a33014627f2045ca1700e2184c0ac8205144603e407f80fd1432022c5178a2503c22462309c127025e287c09880f901fa286412c8a25144608fc56b8a1f143628840d081870e6107863098b6f10e2046c093812f1436287c0dc8185030e07845104c5d81fe28ba62dc0fb116d028e07d80a3142d2b261cf83ff145d028e51180a3116e316c518807300e22b24510854114560cf619e800898b701c429f8ac91441078e0ca81e298ab01dc0e38c5498b30cbc5184c578a7a28aa62ac53f1441313e41a8a31189e28cc025853d065228aa627c83514623114510804b0652150c5154c45839231120a9c30706220c141608a26800b03cc1068b6716ba2e44002815292ef04844bb4c4d942e28b40598047808e27f2625c033189322dc4fe411f823e06dc0a74b31815a285a0a8cb3102a1227e163889e988f15045154c4583ca310e1578a22987f150c5104c3d8102010210fc21f144530ee10d8a22986f0c8c0244c338a7e28c2615c44b15e530662618c189853285c613c40b145d041e0838a2293ef150451949478d76286407781a5144920d6197804a90230c844fb47f58b622042204c82b0ffe20c41f58718880320d440c82690fe90fee20083fb0b01101620284091619) (ReplayFast.packedGroup 6 0x313c4fe8085143a00045158073001228945888a1f008e13044d08b470bee001451382fd000e285c07a8a2f07fe312c6264047801228940038001145602040278a1701ea011c517404f8012059c512402388060692004c0e5000f001c50f800114560204039800900ee073c4fb40098102000451583b113ed001e0008a2b014a02040428a1d0362313c4fe807f13562d9c26085fb000a289c160800712d227da003cc4f13fa02040428a1d000228ac2fd8005144e0c1c18f80d8800b008c1868c3c800302940408085143a06c462789fd00fe01cc1d18001018201dc0e78a1f000a2d9c4d585fb09821b1c398400580020e8c039807703aa03ca000c3a3010a2874039800701e62c4450f80010cfa2e44048867a8003028c1d1800109820c1415c8005145228cc039800701e62c4450f8503014a2cb41a64001800a28a451983a300e6028c00380f31622287c2818085143a04840528081036200044d0863316de19a40b4823b07920da41a78439017a0022003c3a3014a02040428a1d036201fc03980071356020c03540078102021450e81b100fe00145148c4f13fa0294308804f14660e8c00380f71462028c2608305018a0ae40458a2c810702940408085143a06c403f800100e62614102808281ef28cc29f808081e72894072c0f301ee30a2051ca3301460202002ca33014a02040428a1d189e27f403f80e5144a00144418307064e0c9451888b71832102c07b8a2e800b130417e8085010228cc0728a25014a28740d88c4f13fa01fc0028a170806102c5168a2f01ee047c51883171831047e0728a25014a020403f8085143a06c40028a17080e0b241d188af115a2b9c0008073015a086451140e58746029462789fd0102021450e807f00e62c4462a8a1f14620c9c44184c102a626844bb8a27168e008c2fb88cd061e28b420183ff142e03d451740a5989e27f405288b707260ffc5178397181228aa052cc4f13fa02040428a1d000201cc45788ad015a08142038403081628b45178397073e0e6c5158a33145203041648b61062e073c50f867b168e17dc46686c70036289c3458bd506390246102800100e602945984085810202140e98a33188e0214040809103a628cc051c53f064e28c2048c08503a628cc0408c33010a072c50f81d31466020445788ad09aa1a7c44182cd145211b42818091156a0ad410b8a228123287c0ec8a1b0342061c39b4085810a28ac039860a8117125c29383cd06d20d32042c08103b2024461f8a30810328840428a31011628ac0408a1d038a024626a812e810708345984081811628ac0408a21010601cc51180a3087602441c983af0762286c5178a33023a25ac0df8b2b01ca0af2051ca23011628ac0408a21010601cc50f81b713422e4459580a300ee0e4c1d78bbb145e03960988963142d028e04081c9038e28cc51280e5024502460ac8a2081172884039808514620e8c0928a1d011610ec50f8121064e0f2c04880c1146620e404181e503ce24c40e38185144a047c319863716de158405181b9145228644418a3309962be44558c2b087211d4517411f83ce22bc08f895f143608140ce8a2316aa08c2045c08514620e8c19380c1146601cc21d8a1f0376024441c83690106022c1bd83831452289c1ce850305760d3433f85650a55054e1998378811722bc45682a91445020e0428a31098213dc0458a1d010a28c4621803d146606fc193832b1456020c62789fd081622da041ca2f0642289c1958a2d060e313c4fe8107010503c62938792811713040784085810a13040458a1d01e303c40e2812f02f9022e042807309860a0c5194085988a28cc62789fd00e6054c50e81bf02ba10ec03b8a1f010a071c4d08a250c6e30042b0808b142e22dc079820d159226120a9c15300e60c0c092415380e6054c50e81c50c1604bc515415f961a056a0a9cc451466313c039815d087601dc50f8085038e26845128637168e30042b085f7189e27f40a98c4f13fa0104011808b144e22dc160831f0609057603980750c16315a0acc1c303c505361a0804a825f05641d88a33025e14f4518412f825e0782078c073024903660d8800100e617ec5c8814d116e081405640c5861e289c1d18684818331145108a3114460574516807f074e03140788a1f0bee18ec06c8a1d03a603020aec3a7067903c662789fd074e000445788ad082203c402088b70036008c5e18a270442086419989b90cd503c61878a27099e1a1206cc00100e62d1c4d0867b098208145e18a17041a28940ea829f0a6a13f432340c580e62b7a060c07309a2246c3678535143e286c27e8898814f0b044084091879211841e5408593fa01fc51081c5143a072451984c30386287c4d086370ac230040e38a25010a022e0008073015a102c1028a2f04e611d4060823b08720022042c07f14420204515807314460abc5c288b68013036450c40018002024450b80a50122285c000808b143a288c1068a25014e00242608205035a01cc062808514420a7414440858122285c0008a23041a289414f800901e2135c26d81ad014e13040488a170002083451280c5040a0054006801300e622bc456808481e306b405380090982024450b8001041a28940628a330a7e28c400484d3099600041028015001a004c03988af115a2c8c14540c5838e07345108a1f00fe))))) (q (q (q (ReplayFast.packedGroup 6 0xdfc20e885286ff214c1c1884b06fe11ac1c588430b66211c22c83d710a604bc0e8438b8a9a167a1bfc8530b66211c401837f0706214c2d888510b66211c4018b4d01421c740f182a70bc50e0e42983831752210c2d98847091e1ff21c1c8530b66211c4018ba906ff210c5578bf30e390db61dd836c812b116c1ad8081012a11421bec38b108106fe38481be83c72b3c0f1850b15950dee356858086f3116c31c436d85ba27521abc51f0bb50b160b7846900be0d5c16282cf0d610d5e12f8207049a03a21a8c4ed153d0d3e28f84fe869b0a7c11543498b662f1a19ecb4f096d0c8e22c87d0863b2d1c2fb88cc862f099402f830f8a4206aa182c4e50942237a17cc1730f3a09542be81f30212189c373417b8b02093c0bd42e589de2122166c65b03fe15642af880484170db410542cb8b8e174424e42c3825e26ea15ec25d04a10ad615a86d285772a742a08a8885731ce40ed8756856316cc5bc429b81060eb4373428b806a051a144c2891412150450942898a7a14fc50342838a3e12c40b884fe8003010400e801f000109a612e81730c5d09662c28678847f0f74207423186ba1144229865d0af611b2110c2dd16fa03120f8c05f0a422d9206ac10501a904563cc81e482230eec2a540fd85821d5203ec26104ca01f408c40eb88221e8430b407d84ca01f43ed82310fb602843be40ab875a0d7a03ec0ab050601f413481f1112d01f6055807d04ba1efc0b2825d04ca1f6c11040ab81560974132807d0f9e1fac38788210fb6085a05dc15b119e07140d040ab84b203ac208807d04ca098408a87db01fa02ac23580bb0e46107439640bb8222107405d8874822308fc43240fd84ca0a02055c111015603f44aa8c14822b1f6c03e82650b9a17142e985d904c203ac208811508d60964144870501761e1a144c86505121c8a12cc25d0e9d045624e811515b2255408880fd04b10a0e3ed825d04c20a0c03e882904ca1c5c12187fa850703ac141807d04ca0974130829b051509662c78361123e1a84193869f09aa2cbc11740bb8176028412c429b8b6614dc2de87ff0e3202ec603428b8bb21734208849d083a106c417881f064e0d82141c07d04ca0974130846b10620a0c3fd8717051302ec04d829a85071c641e7809f0ffe02ec2208bb6847f02ec14d40ed8d1603b210bc70f01421f9a076c597168a3072075c289047e121403e826504ba09842ec85cd0bae0ae4141849d022203ac07d80fd12aa026c14584091482294451f8a5f01da2054407843d120a2d3452c8695103a2b1c579835906fa180c2c78361042e273c48884d504561f3a076c269017603b4158846e8573099423e85d90ba617142eb89e28537037c31586290cea1a5c60742438176026c121428984ba099403e87270e2a0a243ed872285170f54561888a8513027c144423f884e10bc03e825d047e0a2c0508b4d103a0fac43a428b8136203c4108864847f10bc132842700fa09743918787051608fc389428b85122ea410e428991de2412141c2650bb2174c2e285d701f2278a13cc0a117da301a03ec2790fb6099403e8281813608c604f872280fb08c403e8411161d090e4588bb684630994118825d04f21f6c140421d81361c8203ec5cd0bb2097413c87db04ca09bc35980b908ee01f4130823107ba175c10e840f183612745698b730b26250c49f816d0f32003403181a102760a045cd88190802090a140c72d103a21b42da82808463099412e82790b1e0f741378477085e08c2140c0a111b909e61328261023109ce27b83a484b3202c603423f969a088604d809f0e210876110807d08ee12741e3821c84631acc207421d87ba1bc4359861e837f08740df42278ae615ac2bc857f15ad072e0ae81ca811b07dc04642258b0a2daa110c3570d91087e12e84a4843b115c416421988ca1792109cb410425007600e8ad0842f1774437420d88b21bd2103c25f0fa507be2dc87a883c711745c641e185820b2c1fb41d5806e0b0c1bf82f083a70a6c15285da83a3168436d86af0dba2f8408341cf85ba10543ee41cd9636122a0e5c1910a42259a0e4c4f31255071e29086ee838713a42508ae113f106fe1e4849c837302841f741b785de0bcc01b8ad4836b04f44474099827a25f202bc87d0a4e21fa01fc3a70795009e08e80270c66015c5bd8515007e07bc04c865681930f0c1ae8077090203220c1c4a9095a060a0d6c4c508aa073c29c41a58c062bb20cec91513c9057e113822903a2057a0bec4330a0105a61a282790a09059e2158b0482bb14744b341598b122f1a0a9c3dd0e1104c628d853b0b4e180c2ae84b8825f13bc2768852824b07b429141238eb61d7208fc03501d1041e28c8555096d03de16e8c3881e713bc27540e58a3a263206cc51f02e609740d4408d9716224c13a808d119e08aa062c2dd096d03062aa8ab0813b027437b4047808e28e451a8187146d02f61e38acc814b19cc27f40a38b0616442ef8929160a2e7c11382b7099a0ff2048c4e50942151436684b68117028447783ee810b014455640838a3e05cc262408186b61a0a03fc01907b60b9457140738a421912035c57d0ade0892027c1d51189011e0238a87031629ca023c18d031229ba011c0370f2d00262988539075a1312003c51d0d8100060038001075e041c5174001989e27f40048a250046) (ReplayFast.packedGroup 6 0x14040eb835f0e9d0eb63b8877d039e1e2a0ebc13703ae1e2c21184d083af14045d180d1074904de28081d7075a101409b874f0ee216d43be82dd167e0f142694405875a14040eb874f0b6a07b43828bf50ef90eb628081d7021e2e8c1d2c74b0e0a05d43be43778a3e044461083bb03b214940d58283009a01641bb83db05a62b8a1afc85f01b2016417c817f053615f435680cb0f3903460b98405097a0034008832306be15f4068879c86bf020c14d835e83af16140eb42f982e6033c5e683a5075a0be20ebc5b70a3e075a280c4ed09e512fe16e84be89e72a7c39d42b784c608d415b44eb937a2b72274c59701520f8461a415f8152057a273c5b30f79137e233800d04dd136e180801882ab09d44c8400982aa002226cc5e30d45135e05089331696166a0bac58902e9134e4ce865b17d5134656e84cd8b6a1d3a10bc2171339130e2d8886087fb0ff442544bd880a00dc06c4101820225ba256c41913b90dee2db837a89570f041c844a5910625a423840d181a2034a095c12b0d49126e24d807683e311a40f8448b87562b521c7c961071d121e492851888a307645ba437d88a20df21f6c5370a3617a42d384bd0ab612841f6886888eb2ed43e244738c960b1c259440985a610221c4c5b310e90d66232844c85ff2da41c741ad85fe06b2170c2e10a3a0d641e3838888df01d45b1419389ca064a236c5b30fd5114616c82db10a90fc642d83f0889b16dc31c44418b6616d4409443f86b21a0a1aec35d0d7110ee611859c886706840d5851f15ad109627d812f08490ffe27d83fe884b10dc30b8a9a87ff04bc104420d87fe2dcc10643d987b21e421d1c3a3140108962db84a9044910361de83fd87721daa1f8c83d077621221d1ca69061a29920ebc45f0bc1002600484fe8227044c0eb800882271ab427f407180e2044a18ac3a307950a261448a1486230c441f883150616282a1f8ca0f061a2a521ecc76f068a1e12114c75f04510e5e57583ca86232a64506831115210e0622f836106420fc2110c4e509420882168c3fd0b3906ee22e80cd05a105d60f58396801705d436a81bb001507460e8838107b2109420e84230fae1f8c3f7828f05fa0b4c4a687f287b30e040e8841d10d60f640e88423084a0e042068851051e0b4c17e894d10f510362c484ed0b3a1b6c32a89130e510f660e8841d070221ac0e8841113890e061c081d1083a1f9c0e88423084a0e0427683d90fb20a3c16982fd18462f021ecc5b10faa2f1c2c382fd0fd90e0627681598b6205620e8c40d0e92074420684ed0b12166c36d865507b1074627685890b361b6c32a840d07021de423386dd162e1e0c1eb81d0882b0c5c58481b6881b13b42d88adc881713d454d440793161e5c03943d992261caa0e7c415039d00ee234803a86f316e41bc40c18a9a0302116c307080d033e12e80ce84330f6410c40a3845a028a064c3dd0191102622d87d0880f0c545ce44058a3e2eca096c5b50259100627685a107fb1b6c35786dd020d0ed60f583b4863f0c7c20743fb8fe210543f343e387c6068a1dac0a111e50966290825886db16141b6409387aa11642268453076a120404942a1919e0a82142c3e105090fe62d887928543056c0e281a285330a64150421384260092052c8cf01490fbe054822a87d716d440742858b2e0a121f1cb89034d0f462cb83d5077d0f265ab877487870f5421483f4877f16142c085c307e50ed62c285b907ae1602109c06f04250ece22685d10b0109fe13e827f00ed0ec603e81a88517068c14581a6874b097443942bb85762a5a1cfc05905e10a3e213828e873311dc11f4397814226ba1cac52d0a5e01da1c5c52d07521b02080c10104550e0e20882d30f5d0dfe16983f886db0f5425542f9818e20ca137cbdb01d106de13281b6848f07940d1421f82562282100c13b111d057635686e68077071c0ae803a83c714845af41cf85ba073c2a78551123a12da0bdc41d02f506fe1318469111906de290805f0351064e2fa88870a8d05ee5d68b3a82a70b7459b40e584ba0be2067c173177e020a033c5b3108e019c442812f10a616cc423806708b20f5c3fe841103a1019e2d9884707ba210c0338247019e200c2d88851037e16cc423835b0326087c3d6871d08d6054c2d785590aaa0394254884d09ca028409e8917040103964bd858306b61a0c072817702f60ecc2c685388327097c45984e682a7212c2a688530c2e04bc57d40cf8b6221442d98153108d019e2d9884708ee16cc42384570b622144401806706b6147438484510af60f8c067868302ee0eac0db8afc80cf210c2d888510b66211c4018555107e0b7413785dd00ce078c12d825d0e3a208c3d681db00a204f40c9426f907e15342aa8853025e22f40624081810209344bd41bf8b66211c0df888506fd06fe13781bf0b6221442d988471006091c22d835b0102093446c40818a3a0d6c040847109521992137c37f0b66211c44281bf100616cc42385b110a2091c04ac709160215ec04a42479086212c41f83cd05de0db20dfc5b3108e11dc2d9884708ae0dfc2ee85b110a2091c1eb8433037d091e2d9884706fe200c033824704dd019e42188030b66211c2ee85b110a2078c38e84570b0616bc5aa83790a3e20fc17787ad05ba014403388c686ff0dfc20885b3108e0e0c3fe88428707)) (q (ReplayFast.packedGroup 6 0x5e40f98251056602f2073c10b09da096c449817903e6001c128817717462e2c13a8205139625b407c81bd01ce199c5c881a909362692073c4ed04ea272c11d828d040a09b2003cb8b01ce001c2e786c101f20e52003c5b7174612a408580e7012a096c0a180f7000e1134296859503e616045c58893056602f42b8891a83af0bf4097410b81461e52073c89302ee2e2c28580f9071601da069cc1111b502565c581f301a61114223844901ce1654254809481cf17445d180d317c6116412d85cb06f2028c27a878d0286034410e88fd0215034e5c580e7171603e42e880d31552003400a81d70b2e023219ec0f707b10cce5798024865708bc2c88238835306c44e04027823a009c5bf4193807200dc5eb416989462aac0b4869b0d3a18342d584b70a7a2e92052c527032500264678009014905b60b681a880eb01d40f242e985d203a2139c92304e50946467875f04a10ad63458019056a035c04b415f8b2e1a2c0af801885ff16e422d81e285d303e408b42838b2e0a0a04bc1f7012d044e3cc811285cf02843bd42e191ae156c47140a38b76028a168c2ff07990aee04d870a82172f94085428383ee1f92085c10b07da2d6416e885c84df2e1c4f240a383e609d412d80a2848b25841b24155834e06ac09481548467194417883f4842f07cc36f40678aaa155c03383e909de0cf2103c86305ba21b20efc135175d075e2db83b282eb05bc57b40cf8b6e0d5a05ec2751579016e04081d10a3a01742db859903be02f4132805b078e13ec2768b710929016e20a851d00b6051c0b88283007a24b205ec1d70102079c05e81df0b3208dc06783c70eca13ec21a84ed08321d4c545405b88d2016c58a40cf817a16640ba80cf01c70bf43c640cf80ba077c08680bd02ea07442cc879f040e033c12f80e2840f12a41ca8b21130e229a0ebc7db03bd05d63b2843509e22a7a071c08103a2077c05e879f08220174234851d034a04341708175093a033c0fc80e311110696234805b162505d60ef847d08f602040e8879f00ba085c06740bd83be02040e8851d00ba11a42db859902ea099402f841503ae26d455b8237040e0f1c05e80730c4a0ba45de835b0349075e02e808103a205d420a826500be077c2348499092e123c0eb8ab9177a065c4c580730e122ec41748355034b0694137417583be02042cc823702ea109c173820682eb1664040823703ce077c0e8805d02ea081c1e3810d04661e342054233872a0aea103c59909f613b454d41758b32020411b81df03a2081c3b284fb09da1e7c2d086db0d1a079c545814314ea1cd425687530e65038e1e382e10a3a038c06580bd0c4a0ba40ba421783f205d40658888840f10b40ef41f181962bba0bac6ad06b219240ba41df89da02040e8851d0b6e01742cc823303be105409d820703e219c446a83fa840f136421241f180be08cc103835b109e07c40394207882a2ef402f846904ca03a413780c7022d07c61988333153506960b98269034a2b6c61241df810216640f8823303be13ec27541df8ce2077a0f8c1df0822264a0efc0810b320b442d086db0466077c2948437136d077e2d086db0a5226dc19589bc810313b4040410b8a3224e45b6408180ba043c02e820708d2077c2c284f30a42017c13180810db61abc08581f105a6085c2db844d055a24b418b816d027601dc25d862506aa127c1d38454842f1abc49a805d040e11a40ef858509e614845fb8b53055a0c5c09d88c083e3017410381df09e60f9c4c583a11825033e06785890f7e2f1a0efc05d04c6081c08584f3042e16641bf8235084a020436d81f103be20cc1e083a900e507c6234805f125a0c5c0b0813b177a065c094801901d20ba405c81f10f9a0912040c5a10b3a162404042458d5e198c4878997048a027c406437f821608d4212837f03be20cc1e0835500e50dfe290805f08d224b418b817102da051c17484aa85f30be4134435993e6229c0bc801885a3166454f87b6842f043c02e4207887e03da0cbc017163905d61bf820682b3050c07b40818fe20fec20f86710fb10176276815903a212f41688081153e235409d805d080a05d202ec25d02e6217c06c81a500ba07e4612846f032d020616881d1097a2a7c3cd808108da0d6410b437782760dda1bfc17918490566276815906fe12f423283ac82b30dfc382815909a50dfe25e84d70a420e94232837f0e5616143fb81eb17ee10243fc887688132d4c2f0437f874a135c25e846505a20204268837e85a30e9425e846506fe0b4420487be89af101454f81758f361ee40ba870c89a71f9c20e84d6819f2a7c3cd408186b6020c067857b010112b616d84ac89a316cc3c344bd89da034421fc13b0f690eb62d8837f95ba0dfc16840d181a21dc21bbc6df160e217a068c3ad070613b416882d3064610140688c0506ed101616882d306462a7c2738358876712a438343ad89da0b44169838306461efc1bbc37715b90e0e27682d105ba1df21bbc4110f5d0d66168838315b90b46168854f0a9a238a142c6bb0de1098600a828483af16141ac41a5895e10fa04ac5b9076502060408094826f07ac0f6873c81ef13b407b813707f21e2c2118adc81ef043c3ed81370ee21c143be87930142180407b81a50d6d04de3b881370a02075c1d68261080a16d43c585371582179c2fa8376880b) (q (ReplayFast.packedGroup 6 0x14a030c321008e003404b80d707c2005417e801302be04641b08238808f165c1f080a9063e023c046833706622ef416980bf0132025c225847f088a10c4208810500ee02a40fb800d0026165c13d822b1236055c0e28061071a02ec3c6851d0802011c23a40998b2e0f84054831f011a10b404b810515d6120a046c2fd011a09ec009815b053e0a0a046c0970b2e0f84054831f05fa023406a839903ee004c115807102b5023e04b859707c202a418f81050fb610a43fe84e880a702a40fb80130b2e014c60a406382ea0642015c8e511ce176a008c02b0022177c4c9828100c6023c37f809d0eca1e9c04c8702813b106c16d8a5281332c1404786fb03d600444c986ff050209bc299807d0a4203f405a8700811f004458285df0b1e131c4c9828109c602cc04780990eee1d0448886590ca6169c04e81b50e6502764c98b050e8207ac3bb84a106d2177c2c784c709c60bfc3b985b30a2e0e2c0a584f7060e0b7c09f826e8133023c059801113260a0404c80110a420bfc03e8b0513260a0416d876501fa02740f580b50f1502763a185b3079e1d1420b809c81fb0f1c136836704450266582809905661d1a04cc1eb0f1e026439d40b5882e23dc32b408f8166177c3d3876505b6177c3d3876500c60044582858f098e264c14085830e822444301808f05fe24343b9408f8e8207ac27181430e66310409e8779061212a40a6808e8167018c00885df0b1e131c4c9828109c6294c47680b30f4e1d9420d824108c226a40f1873281672c14008899305020b344c987770e82244403cc3050cb1018e07e8011160a0d2c2ef858f098e264c3d3830117620a0419d85830996023c5d882af0556052460840118b1e177c26380b30022105c3be8421028a1d92008c0b3090a177c2c784c7160a160c00887a70eca0f341de89e9020e0d6405a8078802302cc582801107761bf439f809b11ee0592008c58f160a018c008828105de048c52940638b1e177c26380b3064e279c2f540118f5e018c4d1864b0021041e1408a5a8167042c2ef858f098e138c58281a910ce1c043a2876b0136244432c86750b4e02cc3b282d9020d02ce2c785df098e1c0404d89110cb2169c33a84e30f4e1e244cc82d3106e02ca0d4c1a907021df20d4cb05066a0a043a082ef024623ac0b2410b8ee2027c0d4402b8056043c3c540b3962e1dfa015c5df0b1e131c2718b050b0612140158379016606fc0e581370f8e30b43bc874d174e042c39940b38bbe163c26383790166105c3be40b381660eec3b840b38bbe2c143d380b3013e08843a3876d03d60b744794221813e163c582848908d6088422e8285047d088604f822105e61cfa059c5df0b1e131c1bc877c805702cc0158765084212142ef858f098e1d8c17781230ece0edc1e68352805702cc3b2842105ea12142ef8b050b0606fc23481cb156e1f1c1aa87b30ef21d340158732816712142ef8b050b06027c05981bf03961f1c1aa40b38166027c1f2876508422c1439f81eb024623ca179c9090ed102ce3b284210bbe163c26384e3076e0b5c4bf86910b520c62047c22313fe292404780b282930bbc1798037061d051619087ae81fb0bdc2ef83210289004600886f280c70f543d780fd081d0186030806300fa0522008c00d00221ad405640b58996023a059c0b3016a28f2047cbc3011e1eea17bc5df0b1e0bda1c5c58b0aee13221bfcb29174206aa17ac04b05e90de61908c0a861329145248309148d0ace159819c86570cac4f5436f966e21f21b5c7fd0e490d9e5948c3715990d6619d87ae86af14ec31a86030ab90c7604f82cc856316342b6427584ca033a120c4210836219a03cca1114ce02bc03c42038f66172c28941a784ca069a0b6c51f02d9070627282b083530b74166410b83da16d432b86e9025a2ee4330810a831f1ecc2e58c0283030d0c3074163840603be09d80e681bb008418e81a880f7129c485405592b223a41b588e2805704f425181ed02c62eac58188b90cb2194c01581810b5a198455f818f0a0e1424120807b01ba0dbc0e0839d01de0152080c2750201076e0ed8758816302c408c4229874602bc52e830d14a901e652685a314b5014e11c8228800301e4029800086ab04dc32b433588be1eca0e3c461038d001e003808085730284166410183e60402159c13d0e5d02560b58094852f0e54461425b84b605ac13b8254821704ec234826500be042c0db41a780b2069a136c46116a906f6230846301a106960f381430572304411c8a7081f709344c840f988720d9a021c043037902c637084368087010c3498a7c808703e4530804314fe02c45254043808629ec07c8a61066a09b450140f981f6010c53d80f9015a0034525840314fe02d42f88a0281f30694340804314f6292c160840301f229fc01980b5140506960218a7b034a29e2136c0af1495010e02181bd940606f45254043808600c45368835096a2a0205bc61d016d06f605780b5037a2982128c605005106f62018a7e834b15042a18a83014e2a020bcc8ff11f6176a085c0e902c22d6a05ec0cd02e602f207cc68b0c41039e30385ef052e114407040bd81ca2b2a04ac521078206942034007821613b412d8007012a2e8c05184f5028603dc05e895114ea0acc22640bd8b2e02540858ba3028603dc051800709ea039c12d844d1126) (ReplayFast.packedGroup 6 0xf5457184670f6601f40078059013a2f3c0c981a10b921b4415b403187aa2b8c23387b30fb6005417884fb025e2f3c029402f80460f5423387b3002a161429082ed008a00bc1ff82ac805f0f54176805f0a4201f45f883168033008c233807d07aa16142dd80cb00321484176805f00fe0ab40134019803200541ea80ab018e1f6c01185bb08ce1ecc00a8585005e0ab40cf84fb025e024a017c46700fa0f5401881ab004e00ba018c4670f66008c00a83d515c600342e482f10c962f3c0d080fb056d008e01184670fb601f4018805f05d100c623383d50fb6005403e80ab05d1008e1ea82c115c500661ea8ae308ce005417880ab013a2f3c06c401585fa248422c800d0032008c04083c3071221f41698014804f2fbc0d540238fb60064006807d0b0a008c02e81d108ce0232011c01907860b4c43e836f0ab216cc1e182d308520f54011807903fd008e04d837506d500661e18429001a00442c78321045e0e1a00bc0170a3e12c40b880a8802b1e345bc4013803207e458f400d87aa165c011800d0852004c2ba83be8027004c2c2800d0786165c1ea821e801b16141ea8597001a008c0098015008e009c07984f900ca0822013c197025500560098047004600342cb807d07aa00cc01387db00722f440188bcf006a1ebc1768ae30baa104408c81010fea0f3427d80150622100c115829d02a9009e1ea8585004e165c326801280670f542cb800d004e008c2c280a7128900be5e78146804f170c1ea830106060fdc1ea80130b862f3c1788781001a16e45798003040a1f6c55980270806019411e8347044601a41968087043603d41cd821304d601bc0cc83850c3609c45938b5c804f0f542ba80230b2e0efa009c013085219c4011800d0b2e01f41ea85851242025c1e183d106ea17542e182eb00c20db40384013808e008c00683d50b0a1f6c04c8013004e2b8c4e183f70646170c2cb824501a20f3409783f1067a2a8a013c06b008e008c1ea85850092009c1ff8312804f01ac04c80130092130402380230fb6165c1ea85850602009c23282ed005e01a41418a04805f14842cb83ff05320fbc502402781ee0bc401b83cd025e0fc402989ef150a29dc54680271475004e04c806b008e008c1ea8585002617042ea852111360fdc1f982f1006608e40978a4f141e02bc2018a628027011c3ed801301621eba009c7db011e01f40358023008e165c1ea8585007e06ac0178037016616fc44d8a0505e20c5c00940b38cde176a01fc07d0b0a00fc01781d5016601bc2ed40b380d600dc01187db07aa16142df889b05e2017c08c403f80fa026403587db008e00342c281b3076215d42dc8bd9179613843258af3007e0e32055c39f15c501ae02384f90fb6008c006859700fa0f542c280ab08ca148410c80b3128a096425981350266068c0db811905520a9403540b3808e03cc05940ab808e03cc05580b387aa170c104804907ed02ae011800d0b2e01f41ea8585128a11cc57183f70baa1a8403840a78d422c3418984b2813313ec023c7b3008e10ac011800d0b2e01f41ea85850baa172c2e1846508ce131c4a282c715ca01c6259812b001e077a023c42b0f5d008e00681f303ea008c03880468127014c08b407187aa0bb2023c047085200340f981f5004601f41ea8071006200cc0178bd70baa0fda038c00d03e607d4011804700fa024c01b8071041a137a038c07d001a07cc0fa8023012600dc01c80470fb610ac20887c70af2165c1ea858500e2034421983f103b217ac17288588127008c3ed800d03e607d4023842b08221f1c03e83d507ee0f340f985d508ce116400a811900e2089c1f182af09f60c42023c07d0f4217540c987ae804707dc0fa801900460b0414740238af201f4011825903ea07cc00680470d4601c41138147175d011e0fa81f7003217540f040238d16172c0f0400d801a07dc0fa81f30afa147c2cb807d07aa16143ed804705da027404c84590126221419189c906ba2f44490802301a206ac1e5851f0b6e178c1f8812f055213ec54c4099801a07cc023809d0afa0f5417687db0a3e01f456384550a4a026401c82eb006e029c06881ab031e11041f881d90a91026628f800d0afa0f5402382ed158e115429287db03e61ebc1e1841108561efc59f8098802b2cfc00a40a989fe02ac262409d80fa016426f8bd102da032204cc3f1025e23a2023c00d03ea07dc28f80190afa011a04bc2e30785011e26d82c90359003600687db008e023e2338118808f011c215800d0fb601f42c2808d8bc6033a023c00d0fb60f541ba8118801b16dc4a284b1001a1ebc450800d0f5e0f541ba85970b0a023402382eb06f50236006822504c20232006c5b7128a12bc25882250a3e165c03e83d50b0a023c00680a9177a0a841a6815e811f10a40b387db0b6e251425784b1044a147c1ea808d028e019401c82ed011e0654252408f81e613e4258851f00fa0a2c28783cd0eca0a242018228811b059c3ed82250b2e01f41ea858506f60bb428f84f901e603dc43e8053035600dc19187650712070c3b7405381ee0fc41e682af15310056422880104861c6a009c01300c20052009c013002b0a3c08c4013815207dc00a800d002601f41ea8585011a025c15a8233085608e402980ed0f9609340c1408d8026268c290828a80c3011c17e80610b06)))) (q (q (ReplayFast.packedGroup 6 0x6ac02c8317030a09c4034826b036216e42db828d053e277c012820f06c630c45c189b307262c62007c5c10162098c2db85bb01122f5c007806c81132ca404440b1974201a42dc85b7053e0cca01ec66d17f500de0658173006e11c401e81a6815f033422e8173017a2f34118817e815709745ef824681532a4c547843d14d501fe2d88b488003000403f40a7800209d204ec001089900ee000803a80f300040e540658002074a030c001113d01160008ab6808700040f7404180021bba01cc0010bc100be00082ac805700042ed402980021602010c4cd0a51007e22d8786803b024c06c401b87721d92004c2db0ec900160e380018002007c197801f00020ca400280090b06006c17e801e80371e344fd89a50a8227b2002c0011742007c0028001001217442e985cf00360cfc19c8b2903560e4460883710055006e00d83c5000200242e985cf129e304459481aa8037173c00485d3003a06ac0694005800a000400485d10ba6160c2e7801b003e13b41bf8b29186e08e40ac839106820cfc4fa401f8096000200dc01b0002008400f804a804310440008ba10012174c2e780790ad208440d1401f8822000419482ca803700242e985cf00022e8407f8ac50346161400d85531652011200dc01f11ea00242e985cf00022e8407f8ac5034611ac2c1801a803f00242e985cf00022e8407f8ac5034611ac2c183c5003e006e247801b00ca038c0e6401f8012174c2e781a30b0a0f144cf894f1306061c04f87b8803b2ca4000401b8b06161421b40058002161400289b100361d9400e830b0c6226b200ecb33003700045f48009131e0184002c0010652160c27d85830585000605880a90012160c00e84c100020014448897512b62e544d08b470bee006c18384ef09f6269200dc0090082007c47040058b06000400e84c1016202a400485d30b9e00840a181850516046c0028b95005225940d88b7f17222d1c32785f703ba0a3400d830709de13ec4f6402980122e542e785d302860a2c08d8185098217442e38543005200e414680430082007c0bc84cf005d010e2fb85ff168e17cc5bf81dd035e255a01cc0290b06173c00485d302860a2c08d84c1003617dc5a38b7f0472010a014c583060e13ec116401b8082007c60b4005803a02a404e4001814e05040548129028e00e400d8143030a007405880af013a173c2e883910982160c2c2800512ca232c4e988f102460c1c0558001040a036c02e82e6800b150c2a0800513ae133c4ec4005800a17e45bd802911a2133c46940af8012266c44888bf132a094400240a7803a002401080a7015e2692053c009004224ec058895b023a22440548b950b06007426084fb060e0afc2fb8b47029e133c5cc4021803a02a4010809d913a150c2a088a5099e22a2010c01d016202a401089650a8615044b684cf12e1008600e8583013a008426080a917262d1c2fb88cd060e13bc27d89ed016a001408189d6813b02a44a585430a8225442678952803b02c405480090b0613d43c688a5134a27b44b68b95036215044fd809d060e02cc28889e1003a254406e82bf040a17fc5b885f3051a07740c280a6803b050c0a0818511a20074302820a8167160c3c684f513da00244d2854113f62e542e885d30b8e173c4c480bb024202cc09d80c910fa279435b860301860814321801f02f1030e00489a516e20a345d580c28193160c27a878d131202ec29884fd17361852059c0090ba6173c06440b18012174c2c185cf016213d43c688cf016603264a881a3182102ce00485d30b9e049c05940bb830a050c00489a512a2061c4c440b1817602c405484d509ba27b42a089fa817702c400484d5134902c600480b10152266c29e84dd134d02c6054853f0a8613744f840a981520bf405d40a9816202a2022c009008a22fc45a8187117502ee59c80a8816b254400485d30b9e06ac60840a981520c9405485830b0a125c21b40a98152160c44a40a993ea17442e985c70b9e02a2059c28b028502c62c1812e815706c40a888cc8057160c3b740098156158c2b5802b00122f4c15180aa8013002426a80ab055e00242c181d7137502be2c181d6805702ac04085d10ba6171c2c185850b9e21b4057809f005502be2c182348157002417e858309f604bc11c89ba8013160c27a800880f316141a886d68013160c3c68009055e26ea004c5830f1a2dc45ff8079034a159c2b1856b0b9e00f405580090dce2f743d540ab8b0614c402b89fa80f32ce403c86db110214a2054c3c502f102764f688a5013a1d92053c583028608d46088940813b190418689d6813303bc4df4097865605f202ac4a300a9024e02c821703e609fc3ce829b01961ab2046c17f09520a6a043c40d0ec9020e5e2806a80ff0b1c1c7407980d610ea038c13d026101be2bf888880d701ac3ed806b001a019427684230b4101ae27685a1083a1df2032c3510f8501862a189b080a7076c39d404993a2011e04f8af0808b01140c5818d12e9011649b8189127500fe04f8866806f1ab4041401780b2017c05e80c7019605cc42f8297002e1ab40894035885e0042019c431002100c65538615042900be47888e10a82240200cc7db0232005623383d5002a006403e80e900be0784055402380be0b444c5401987aa2b8c160801507aa2b8c01782f1001a008c00c802f0062) (q (ReplayFast.packedGroup 6 0x2ec24687e90d51002e1ea83f705a62484068813d13021adc30181fd0ab22e5a002c0250009001e16e81c080030004016400582022ff2000c015021e001406380cb000e00840008031002609f4049800a8027147c4518627023500060028015021e001c01080cd018e02e400088a3125a0064013400189fa0014003824b002a043c01080cd018e16ec13e85970026118c087852100be24b4000848b00ea03e2009c015021e006400280cd0172009a003c015021e006400386df057a05840b58015000a03340098031018e02e455284a30f4a0d0c03583ab00e5001e00280cd000e004e1e78038800f00140668b17000a093c0f480cd017219d4003803103fa2a9409d81b700d5001e33a801503d200140878b770a3e005c06c4005802a16ec12f800504aa25cc12981fb021a02b423180e9033600ac24c849312a9001600a8023000e124c0024007802a008c009810f01ca00c4251801d000e030c0b0805b0b4a16cc37440138212043c231825f00b2047c0178889075e09fa003c015021e008c072801d00260c04018800700ae01ec0354023802a043c00c8022805f07cc12488a30341008e00a846304be0244133801d0b66005408780230182005400e85b3021e0b7404e4023802a043c133801d004607cc12b879d02c200c4251805b0d7e1b14361860d0d1e181c2f38935005e1f84057882b068a0dcc2a18294805f027c149882a80470054087802f0046007412f888908de08dc2b9857d03f60924027834f015a03fc054831f05dd016e481806a805f043400a4023802a04341ef801d0afe1e7400a810f004600bc12f803104ae05bc0b5816100ba016400983db00ee02fc02d800701de01aa02dc05b05f602d202ec46301d1016e11c80a8805f0b3c07e40238afe095c0b5846304be148402f82c5075630bc566401d802a118c00e80d501f5007600a810f04be118c011810d01e6007413f806f01ed008e231825f04aa094c0b5857f0dda03cc07d401d802a043c02d80e516e50056011806b00ba00bc00e80dd00ca178c05380b101aa005407b80bd0301019600e80dd005e018e12d806181aa03b407d401d804601742d9801d006201ac1a285b300d6183c00a80bc803b00bc00e825f0a3e05cc3ce825503d2099c046892700da04ec5c08aba805f00740638297019a02e40118031002a009e0358039017a042a011c06500f2178c05280cb08d2148400e85bb054e00bc031892d062e009c12780230b260182052c46900be097c074401d84be029406680dd003a01ac048c05f01d1007605280dd019a001c1b48113022200c402b811701220d0c00e80bc814b0294018811180ca01ac28f8007094201742dd81130f1a044436586af096e279405e813b0d460d7c2f1411182e6030c28f8545022214940ec811b834e0572032c1730a3e16ec02f846900f224b42f1806505f10296003805d04be046c0358521014a1a4400a863f0071046e1a2811789fa001c250811300ae1e344a4407b8b621bac03d40ef868a2c92076c0ed01de01da089c3bb00b9016e02f826508d20334074405196160384021805100b502ce3ed810f006a02ca00ec01d01ed042e1e78168820f0c6c3b24105861a1d92081c3bd0ec90406209876481ff10e41b140fd88720d9207dc44f0f0d03de229878681eb0d6c3c340f388f21e1a077c47f0f0d03b6240878681c711dc3c340cd819a1e1a06ec45d0f0d036e22c878681af115c3c340d587ba1e1a061c25f0185034e2c7827281a313bc3b240cf85b21d92064c13d015503161db8764818707ec0f840c18c5a20aa04ec62d0139001e003887c817b001c10340bb800e0aea05ac00706f902ce003821c80af001c02b40b1800e241a057c00710a902ae00387b0813b001c4124095800e1c7a044c0070e15020e00387948103001c3e0406d800e20ea035c00710c50176003887880b7001c4034043800e1e8a01cc0070ef500de04f8b508063001c3c8402d800e1f22010c24d050d00761eb8786801707941344007800e140400a805a800f13b41c18021000e02043a88383000e017428081d10a3e099427e8021030a1f7c2c4859d0db61b6437186af0cc6197c303800b101200c4100829080171f7c2c480af06921e1a003c4ed001605ec01b8007003a01ac37186070db613b40108809005a07cc294850106ee030201bc00b004200dc2618082806f01ac36d86af09da03142aa8082800f002c276817b004203dc01084ed00d61b6c35780070276243c4304007803a002c03586db09da00840038809000e140428f85b70d5e073c25f8817027606f401c402d801613b4010817b104d00762da80828017002c01088568017008402d806d003a07cc00587870376010a005c05b00da00740f9823b00d61b6c35e86990d5e13b42808185006e21ac2518935068a240c01682d502c2002c12b83d3181900de02d806d003a01ac36d86af09da243c435401d83e6140403586db0d321abc276851f000e1e7400e80af017200dc09d87870686110c25c406d80d61b6c1f5852880b712f4010c05b00d61b6c036808902760084280852102e6001c055408980b601ac36d84ed018214a2036c05b00d61b6c1fc8528804f031c065805f04ca14844968027012901a613184690139009616b8764801f02c42e08263001e06ac59480b10b82098c00781a31796) (ReplayFast.packedGroup 5 0x1b943c780010ee21e4c04b84e30031003e000800e802f005c382401981e2015200bc01100070b7415c400180021df40018461003e1e2c2d98c50800700240018119010600043be809f0bba0054290804116a21d3a001c0030106177401d874f000200dc3be40038f1600043be8c510b6613341fc80d5019a000a00ac0090eb2050c39d8c1100a6079c49e89c6801f1dc4007801180021df2007c0cf06390036024877c8013020c00c800900660032004c0830002002414080150032177c03c800f0e9a005c0964009810600cc04180150002002400c88670022168c208810301a223f42f540178002124200ac015013e020c2ac855711f2004200ac09f010600442088b48801b020c00480110b4600041e682ef010e048c0688aa08013020c00485df01a5002604181c900020024006877c8013020c00b802303920074010892b09c6293400d80290012009c4d486f90e02005437e40298106072400e8021002e0004526801b0ece00a400a8866805300040a184911485009e041801108220024045874e8047020c0e480170022104400080a30e0a1df43a5800907690086059801700020f2200ec0830022125c1cb80178106005c2ef810f004201e400e800100460ff401f8a4c8047020c0108011002e008c2d98411020617aa011c0230272037406680628047098c06e80cd00c209dc0bb82548043020c0118001002210442ef8021101e027c023807f0d4e206c5fc8069101100860118021010616d449484e30002004420880370051008e0418001021e00442088867102e07b404f88f300660022010c0830042138c000810f0022104401185b5004e219c014c07118a61ee40078856804f020c09b80110822027c47980170011008e0418001021e205c4078033001900864bc8082803b020c019810f0629006601a8082801f020c2ef800f008900562308014801b0024033800c802b020c0f1804b0029005e0198082802b000414082228027027c02380b6801b040400480d105c1002e06a80e3019a03ea001c0f501ed0006041842b0022000411782028003000422f80030856004404740038002036c2d9800b017214dc00185bd0136037a001c467001a1194001400b8002119400684670016000e001808880170034608800a8007025409e80db0b66000a005c00108ca003406d85b30bb2002c055800380060d5a005c5b3001607cc1298b8b15de099c0b080850139002e04d805115fe2e3a000c7b30001000e16983c3019d00063ed800d0b2e0f5449083f701a203ac169800b0102040c0098001008616d409285290cee1a9c0838bf90006032417682190d1600a424f88e28027))) (q (ReplayFast.packedGroup 3 0x14c0f3893c800b001c0028704800f0024041800b0b96001c158878f014217642ea8759033a000c608813b0ee2039c486801e800f002405085d90baa00043c587590202001c3b8801f0b66241401e86950e76180c0b140078202009406289db03710016000878b08d203743b88005010611a43b880dd0016172c15880070f1d002e041841100021e2c1f2831d001a004c2188104800300043b8800f0b66035c266800b002d003e041800f00021dc42ee801708c6029c6088019019e0d5a00cc0830bba003c0008771002e118c0538c110dca121c3c7400f810600043b8800f0dca1e3c00c81530ef900660048083001e) (q (ReplayFast.packedGroup 1 0x384290804d000a0fe404c853a800b00243ce82690afa0452000c0050e0a001c0008c510f15001e00485b3099a0fe406a80cd01f6039400481431822) (ReplayFast.packedGroup 0 0x1100121d6400080a1002a01f4001827916a22fb43b880b90e9e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20867 : (runProg 6 (evenMask 217) (s20867,get4 s20867 0) p20867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h56 h63 h64 h72 h74 h76 h80 h84 h90 h99 h107 h114 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u12 := (R (R (R (R (R Z4767 u20 20) u63 63) u76 76) u84 84) u127 127)
  have u26 := (R (R (R (R (R Z5087 u20 20) u63 63) u84 84) u90 90) u127 127)
  have u50 := (R (R (R (R (R Z5182 u20 20) u63 63) u84 84) u114 114) u127 127)
  have u54 := (R u62 (R u56 (R u50 Z2783 50) 56) 62)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have good : Claims4 f s20867 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5530,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6762,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R u107 (R u99 Z2223 99) 107),Z3372⟩,⟨⟨(R u7 Z341 7),Z5947,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1600,(R Z7595 u28 28),Z1600,Z1600⟩,(R u107 Z2440 107),Z3670⟩,⟨⟨(R u71 Z742 71),(R Z6166 u74 74),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u107 (R u99 Z1805 99) 107),Z2732,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R Z1074 u69 69),Z6476,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z1960,(R u121 Z2964 121),(R (R Z5167 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5596,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1377,(R Z6890 u74 74),Z1377,Z1377⟩,(R u12 Z2260 12),Z3445⟩,⟨⟨(R u26 Z459 26),Z6016,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1639,Z7810,Z1639,Z1639⟩,(R u57 (R u50 Z2509 50) 57),Z3755⟩,⟨⟨(R u1 Z823 1),Z6244,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u99 Z1847 99),(R u126 Z2818 126),Z5019⟩,⟨⟨Z1123,Z6520,Z1123,Z1123⟩,(R u71 Z2007 71),(R (R (R Z3097 u28 28) u58 58) u64 64),Z5231⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z5670,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R Z1469 u30 30),(R Z7064 u74 74),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R Z2318 u46 46),Z3522⟩,⟨⟨(R Z620 u5 5),Z6060,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u99 (R u65 Z1689 65) 99),Z2613,Z3806⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6362 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z1863,(R u56 Z2888 56),(R (R Z5092 u20 20) u84 84)⟩,⟨⟨(R u7 Z1149 7),Z6572,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2057,(R u126 Z3197 126),Z5296⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5749 u63 63) u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u126 Z1541 126),(R Z7217 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u126 Z2388 126),Z3589⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z6126 u74 74),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,Z1739,Z2661,Z3862⟩,⟨⟨Z1023,Z6416,Z1023,Z1023⟩,(R Z1920 u69 69),(R (R u57 Z2948 57) u58 58),(R (R Z5133 u20 20) u84 84)⟩,⟨⟨(R (R Z1229 u72 72) u84 84),Z6666,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,(R u121 (R u107 Z2125 107) 121),(R u126 Z3306 126),Z5466⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5541 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1353,Z6837,Z1353,Z1353⟩,(R u107 (R u99 Z2232 99) 107),Z3384⟩,⟨⟨(R u1 Z392 1),Z5968,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1604 u127 127),(R Z7693 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R Z2475 u46 46) u64 64),Z3690⟩,⟨⟨(R u71 Z751 71),Z6184,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1829,(R Z2744 u54 54),Z4926⟩,⟨⟨Z1079,Z6486,Z1079,Z1079⟩,Z1971,(R u57 Z3022 57),(R (R Z5173 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5609,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1391,(R Z6895 u74 74),Z1391,Z1391⟩,(R u107 Z2270 107),Z3451⟩,⟨⟨(R u107 Z535 107),Z6026,(R u107 Z535 107),(R u107 Z535 107)⟩,Z1643,(R u121 Z2544 121),Z3760⟩,⟨⟨(R u65 Z843 65),Z6260,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u99 Z1851 99),(R u56 Z2828 56),Z5038⟩,⟨⟨Z1127,Z6532,Z1127,Z1127⟩,(R u99 (R u71 Z2016 71) 99),Z3120,Z5248⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z5691,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1484,(R Z7091 u74 74),Z1484,Z1484⟩,Z2330,Z3534⟩,⟨⟨Z629,Z6080,Z629,Z629⟩,(R u99 (R u65 Z1698 65) 99),(R Z2637 u35 35),Z3824⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z6380,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,Z1888,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R Z5098 u20 20) u84 84)⟩,⟨⟨(R u71 Z1165 71),Z6592,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2079 u72 72) u120 120),(R u126 Z3201 126),(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5781,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1554,Z7285,Z1554,Z1554⟩,(R u126 Z2394 126),Z3610⟩,⟨⟨(R Z703 u74 74),(R Z6136 u74 74),(R Z703 u74 74),(R Z703 u74 74)⟩,Z1751,(R u50 Z2669 50),Z3873⟩,⟨⟨(R Z1049 u5 5),Z6436,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z1924,(R u121 Z2952 121),(R (R Z5140 u20 20) u84 84)⟩,⟨⟨Z1235,Z6676,Z1235,Z1235⟩,(R (R Z2157 u46 46) u58 58),Z3319,Z5483⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5562,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1360,Z6874,Z1360,Z1360⟩,Z2242,Z3390⟩,⟨⟨(R u65 Z428 65),Z5986,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7743 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u80 Z2489 80),Z3712⟩,⟨⟨(R u80 (R (R Z805 u72 72) u76 76) 80),Z6200,(R u80 (R (R Z805 u72 72) u76 76) 80),(R u80 (R (R Z805 u72 72) u76 76) 80)⟩,Z1834,Z2761,Z4969⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z6496 u28 28),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z1976,(R u121 Z3048 121),(R (R Z5188 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5631 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6899 u74 74),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u107 Z2276 107),Z3498⟩,⟨⟨(R u12 Z550 12),Z6036,(R u12 Z550 12),(R u12 Z550 12)⟩,Z1650,(R u121 Z2551 121),Z3778⟩,⟨⟨(R u65 Z851 65),Z6280,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1855,(R (R Z2872 u120 120) u127 127),(R (R Z5059 u20 20) u84 84)⟩,⟨⟨(R u7 Z1135 7),(R Z6550 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u99 (R u71 Z2022 71) 99),(R u62 (R u57 Z3129 57) 62),Z5266⟩⟩,⟨⟨⟨Z267,(R (R Z5704 u63 63) u127 127),Z267,Z267⟩,⟨Z1495,(R Z7141 u74 74),Z1495,Z1495⟩,Z2345,Z3550⟩,⟨⟨(R Z646 u69 69),Z6094,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u65 Z1704 65),Z2646,Z3830⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z6394,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R Z1897 u5 5),(R u57 Z2940 57),(R (R Z5116 u20 20) u84 84)⟩,⟨⟨(R u71 Z1172 71),Z6608,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u57 Z2100 57),(R u126 Z3205 126),(R (R Z5442 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5833,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1578 u63 63),(R Z7512 u28 28),(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R Z2425 u63 63),Z3619⟩,⟨⟨(R u7 Z720 7),(R Z6150 u74 74),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1761 u114 114),(R u50 Z2680 50),Z3877⟩,⟨⟨Z1056,Z6446,Z1056,Z1056⟩,Z1937,(R u121 Z2956 121),(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u57 Z1248 57),Z6686,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2183,Z3325,(R (R Z5493 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5580 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1370,(R Z6885 u74 74),Z1370,Z1370⟩,Z2256,Z3428⟩,⟨⟨(R u26 Z446 26),Z5996,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1633,(R Z7761 u28 28),Z1633,Z1633⟩,(R u80 Z2499 80),Z3735⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),Z6224,(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,(R Z1839 u35 35),Z2770,(R (R Z4990 u63 63) u127 127)⟩,⟨⟨Z1108,Z6512,Z1108,Z1108⟩,(R u7 Z1987 7),Z3071,Z5218⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5649 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6990,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2295,Z3505⟩,⟨⟨Z599,Z6052,Z599,Z599⟩,Z1659,(R (R (R u50 Z2582 50) u54 54) u58 58),Z3784⟩,⟨⟨Z859,Z6356,Z859,Z859⟩,Z1859,(R (R Z2876 u120 120) u127 127),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R u7 Z1143 7),(R Z6560 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u56 Z2042 56),(R u126 (R u121 Z3156 121) 126),(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨Z290,(R (R Z5731 u63 63) u127 127),Z290,Z290⟩,⟨Z1499,(R Z7159 u74 74),Z1499,Z1499⟩,(R u126 Z2380 126),Z3568⟩,⟨⟨(R Z651 u69 69),(R Z6108 u74 74),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u50 Z1724 50),(R u99 Z2655 99),Z3858⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6404,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z1903,(R u57 Z2944 57),(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z1182,Z6626,Z1182,Z1182⟩,(R u121 Z2117 121),(R u126 Z3209 126),(R (R Z5453 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5852 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1582,(R Z7578 u28 28),Z1582,Z1582⟩,Z2429,Z3656⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z6160 u74 74),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,(R u107 (R u99 Z1796 99) 107),(R (R Z2716 u84 84) u114 114),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z1067,(R Z6456 u28 28),Z1067,Z1067⟩,Z1951,(R u121 Z2960 121),(R (R Z5153 u20 20) u84 84)⟩,⟨⟨(R u121 Z1279 121),Z6708,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2188 u74 74),Z3352,(R (R Z5508 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5531 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6808 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u107 (R u99 Z2224 99) 107),Z3373⟩,⟨⟨(R u7 Z344 7),Z5956,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1601 u127 127),(R Z7596 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R Z2451 u127 127),Z3675⟩,⟨⟨(R u71 Z745 71),(R Z6168 u74 74),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u107 (R u99 Z1808 99) 107),Z2735,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R Z1075 u69 69),Z6478,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z1962,(R u126 (R u121 Z2992 121) 126),(R (R Z5168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5597 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1384,(R (R Z6891 u28 28) u74 74),Z1384,Z1384⟩,(R u12 Z2261 12),Z3446⟩,⟨⟨Z493,Z6020,Z493,Z493⟩,⟨(R u80 Z1640 80),Z7835,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u57 (R u50 Z2512 50) 57),Z3756⟩,⟨⟨(R u1 Z825 1),Z6248,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u99 Z1848 99),(R (R Z2821 u114 114) u120 120),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨Z1124,Z6524,Z1124,Z1124⟩,(R u99 (R u71 Z2010 71) 99),Z3117,Z5233⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R Z5671 u63 63) u127 127),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R Z1470 u30 30),(R (R Z7085 u28 28) u74 74),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R Z2320 u46 46),Z3524⟩,⟨⟨(R Z621 u5 5),(R Z6064 u28 28),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u65 Z1692 65),Z2620,Z3808⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z6364 u28 28),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,Z1871,(R u56 Z2897 56),(R (R Z5094 u20 20) u84 84)⟩,⟨⟨(R u71 Z1158 71),Z6580,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2058,(R u126 Z3198 126),(R (R Z5297 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5752 u63 63) u127 127),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u126 Z1542 126),(R Z7255 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u126 Z2390 126),Z3591⟩,⟨⟨(R u80 Z680 80),(R Z6128 u74 74),(R u80 Z680 80),(R u80 Z680 80)⟩,Z1740,Z2666,Z3864⟩,⟨⟨Z1032,Z6428,Z1032,Z1032⟩,(R Z1921 u69 69),(R u121 Z2949 121),(R (R Z5136 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u120 120),Z6668,(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,(R u121 Z2126 121),(R (R Z3315 u120 120) u127 127),Z5469⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5543,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1355,(R Z6840 u28 28),Z1355,Z1355⟩,(R u107 (R u99 Z2233 99) 107),Z3385⟩,⟨⟨(R u1 Z398 1),Z5976,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1605 u127 127),(R Z7695 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3707⟩,⟨⟨(R u80 Z787 80),Z6188,(R u80 Z787 80),(R u80 Z787 80)⟩,Z1830,Z2755,Z4935⟩,⟨⟨Z1082,Z6488,Z1082,Z1082⟩,Z1972,(R u57 Z3033 57),(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5616 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1393,(R Z6896 u74 74),Z1393,Z1393⟩,(R u107 Z2271 107),Z3454⟩,⟨⟨(R u107 Z538 107),Z6028,(R u107 Z538 107),(R u107 Z538 107)⟩,(R u80 Z1644 80),(R u121 Z2547 121),Z3762⟩,⟨⟨(R u65 Z845 65),Z6264,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u99 Z1852 99),(R Z2851 u63 63),(R (R Z5053 u63 63) u127 127)⟩,⟨⟨Z1128,(R Z6536 u28 28),Z1128,Z1128⟩,(R u71 Z2018 71),Z3121,Z5254⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R Z5692 u63 63) u127 127),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1485,(R (R Z7097 u28 28) u74 74),Z1485,Z1485⟩,Z2336,Z3545⟩,⟨⟨Z631,Z6082,Z631,Z631⟩,(R u99 (R u65 Z1700 65) 99),(R u99 Z2642 99),Z3827⟩,⟨⟨Z932,Z6382,Z932,Z932⟩,(R Z1893 u5 5),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z1167 71),Z6594,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2081 u72 72) u120 120),(R u126 Z3202 126),Z5423⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5785 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1574,(R Z7354 u28 28),Z1574,Z1574⟩,Z2401,Z3613⟩,⟨⟨Z705,(R Z6139 u74 74),Z705,Z705⟩,Z1753,(R u56 Z2671 56),Z3874⟩,⟨⟨Z1051,Z6440,Z1051,Z1051⟩,Z1925,(R u121 Z2953 121),(R (R Z5141 u20 20) u84 84)⟩,⟨⟨(R u57 (R u26 Z1239 26) 57),Z6680,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R (R Z2159 u46 46) u58 58),Z3321,(R (R Z5487 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5564,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1361,Z6876,Z1361,Z1361⟩,Z2253,Z3424⟩,⟨⟨(R u65 Z430 65),Z5988,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z7745 u28 28),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u80 Z2490 80),Z3713⟩,⟨⟨(R u80 (R (R Z806 u72 72) u76 76) 80),Z6212,(R u80 (R (R Z806 u72 72) u76 76) 80),(R u80 (R (R Z806 u72 72) u76 76) 80)⟩,Z1836,Z2766,Z4977⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z6500,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z1977,(R u121 (R u107 Z3058 107) 121),(R (R (R (R Z5189 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5645,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6900 u74 74),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,Z2280,Z3500⟩,⟨⟨(R u12 Z555 12),Z6040,(R u12 Z555 12),(R u12 Z555 12)⟩,(R u80 Z1651 80),(R Z2556 u114 114),Z3780⟩,⟨⟨(R u65 Z853 65),Z6284,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1856,(R (R Z2873 u120 120) u127 127),(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R u7 Z1137 7),(R Z6552 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u71 Z2023 71),(R u62 (R u57 Z3130 57) 62),(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5707 u63 63) u127 127),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1496,(R Z7148 u74 74),Z1496,Z1496⟩,Z2346,Z3563⟩,⟨⟨(R Z647 u69 69),Z6098,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1712,(R u99 Z2647 99),Z3833⟩,⟨⟨(R Z943 u3 3),Z6398,(R Z943 u3 3),(R Z943 u3 3)⟩,Z1899,(R u57 Z2941 57),(R (R Z5117 u20 20) u84 84)⟩,⟨⟨(R u71 Z1174 71),Z6610,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u57 Z2102 57),(R u126 Z3206 126),Z5446⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5834 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1579 u63 63),Z7520,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R Z2426 u43 43) u63 63),Z3620⟩,⟨⟨(R u7 Z722 7),(R Z6152 u74 74),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1762 u114 114),Z2700,Z3878⟩,⟨⟨Z1058,Z6448,Z1058,Z1058⟩,(R (R Z1945 u46 46) u54 54),(R u121 Z2957 121),(R (R Z5149 u20 20) u84 84)⟩,⟨⟨(R u121 Z1274 121),Z6688,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2185 u74 74),Z3326,Z5499⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5583 u63 63) u127 127),Z35,Z35⟩,⟨Z1372,(R Z6887 u74 74),Z1372,Z1372⟩,(R u12 Z2257 12),Z3430⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z6008,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1634,(R Z7764 u28 28),Z1634,Z1634⟩,(R u80 Z2500 80),Z3737⟩,⟨⟨Z811,Z6228,Z811,Z811⟩,Z1844,Z2771,Z5000⟩,⟨⟨Z1112,Z6514,Z1112,Z1112⟩,(R u7 Z1992 7),(R (R Z3092 u58 58) u64 64),(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z5652 u63 63) u127 127),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1447,Z7029,Z1447,Z1447⟩,Z2308,Z3517⟩,⟨⟨Z609,Z6054,Z609,Z609⟩,(R u1 Z1666 1),(R (R u50 Z2584 50) u58 58),Z3801⟩,⟨⟨Z864,Z6358,Z864,Z864⟩,Z1860,(R Z2877 u127 127),(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z1145 7),(R Z6562 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u56 Z2044 56),(R u126 (R u121 Z3157 121) 126),Z5288⟩⟩,⟨⟨⟨Z291,Z5736,Z291,Z291⟩,⟨(R u126 Z1530 126),(R Z7163 u74 74),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u126 Z2382 126),Z3569⟩,⟨⟨Z652,(R Z6114 u74 74),Z652,Z652⟩,(R u50 Z1726 50),(R u99 Z2656 99),Z3859⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6406,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z1905,(R u57 Z2945 57),(R (R Z5127 u20 20) u84 84)⟩,⟨⟨(R u56 Z1197 56),Z6656,(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u121 Z2119 121),(R u126 Z3210 126),Z5456⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z5865 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1584,(R Z7589 u28 28),Z1584,Z1584⟩,(R u107 Z2432 107),Z3663⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z6162 u74 74),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,(R u99 Z1797 99),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R Z4906 u20 20) u84 84)⟩,⟨⟨(R Z1070 u69 69),Z6460,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z1953,(R u121 Z2961 121),(R (R Z5155 u20 20) u84 84)⟩,⟨⟨(R u121 Z1280 121),Z6710,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u107 (R u99 Z2217 99) 107),Z3353,Z5511⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5534,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1341,Z6818,Z1341,Z1341⟩,(R u107 (R u99 Z2226 99) 107),Z3375⟩,⟨⟨Z387,(R Z5960 u74 74),Z387,Z387⟩,⟨(R Z1602 u127 127),Z7625,(R Z1602 u127 127),(R Z1602 u127 127)⟩,Z2454,Z3677⟩,⟨⟨(R u71 Z746 71),Z6172,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u99 (R Z1814 u67 67) 99),(R Z2740 u54 54),(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z1076,Z6480,Z1076,Z1076⟩,Z1963,(R u126 (R u121 Z2997 121) 126),(R (R Z5170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5606,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1389,(R Z6892 u74 74),Z1389,Z1389⟩,(R u12 Z2262 12),Z3447⟩,⟨⟨(R u12 Z499 12),Z6022,(R u12 Z499 12),(R u12 Z499 12)⟩,Z1641,(R u57 (R u50 Z2515 50) 57),Z3757⟩,⟨⟨(R u1 Z827 1),Z6252,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u99 Z1849 99),Z2825,Z5034⟩,⟨⟨Z1125,Z6526,Z1125,Z1125⟩,(R u71 Z2012 71),Z3118,(R (R Z5234 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z5685,(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R Z1472 u30 30),(R Z7087 u74 74),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2325,Z3530⟩,⟨⟨(R Z625 u5 5),Z6068,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u65 Z1694 65),Z2626,Z3809⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z6368,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,Z1879,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R Z5095 u20 20) u84 84)⟩,⟨⟨(R u71 Z1161 71),Z6584,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2061,(R u126 Z3199 126),Z5308⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5767 u63 63) u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u126 Z1546 126),Z7270,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u126 Z2391 126),Z3608⟩,⟨⟨(R u80 Z681 80),(R (R Z6130 u28 28) u74 74),(R u80 Z681 80),(R u80 Z681 80)⟩,Z1743,(R u56 (R u50 Z2667 50) 56),Z3866⟩,⟨⟨(R Z1044 u5 5),Z6430,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R Z1922 u69 69),(R u121 Z2950 121),(R (R (R (R Z5137 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R (R (R Z1233 u72 72) u84 84) u120 120),Z6672,(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,Z2136,Z3317,Z5471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5547,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1358,(R Z6843 u28 28),Z1358,Z1358⟩,(R u107 (R u99 Z2235 99) 107),Z3386⟩,⟨⟨(R u65 Z424 65),Z5980,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1606,Z7725,Z1606,Z1606⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3708⟩,⟨⟨(R u80 Z788 80),Z6192,(R u80 Z788 80),(R u80 Z788 80)⟩,Z1831,Z2757,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z1088,Z6492,Z1088,Z1088⟩,Z1974,(R u121 Z3046 121),(R (R Z5185 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5628,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1427,(R Z6897 u74 74),Z1427,Z1427⟩,(R u107 Z2273 107),Z3456⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z6030 u74 74),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,(R u80 Z1646 80),(R u121 Z2548 121),Z3763⟩,⟨⟨(R u65 Z847 65),Z6272,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u99 Z1853 99),Z2863,(R (R Z5056 u63 63) u127 127)⟩,⟨⟨Z1129,(R Z6538 u28 28),Z1129,Z1129⟩,(R u71 Z2019 71),Z3123,(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R Z5701 u63 63) u127 127),Z247,Z247⟩,⟨Z1487,(R (R Z7132 u28 28) u74 74),Z1487,Z1487⟩,Z2342,Z3546⟩,⟨⟨Z635,Z6084,Z635,Z635⟩,(R u99 (R u65 Z1701 65) 99),Z2643,Z3828⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z6384,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R Z1894 u5 5),(R u57 Z2938 57),(R (R Z5105 u20 20) u84 84)⟩,⟨⟨(R u71 Z1169 71),Z6596,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2082 u72 72) u120 120),(R u126 Z3203 126),Z5427⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5788 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1575 u63 63),(R Z7491 u28 28),(R Z1575 u63 63),(R Z1575 u63 63)⟩,(R Z2423 u43 43),Z3615⟩,⟨⟨(R u7 Z716 7),(R Z6140 u74 74),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1756,(R u56 (R u50 Z2677 50) 56),Z3875⟩,⟨⟨Z1053,Z6442,Z1053,Z1053⟩,Z1928,(R u121 Z2954 121),(R (R Z5143 u20 20) u84 84)⟩,⟨⟨(R u57 (R u26 Z1242 26) 57),Z6682,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,(R (R Z2161 u46 46) u58 58),Z3322,Z5489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5565 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1363 u28 28),Z6883,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2254,Z3425⟩,⟨⟨(R u65 Z431 65),(R Z5990 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z7746 u28 28),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R u80 Z2495 80),Z3715⟩,⟨⟨(R u80 (R Z808 u72 72) 80),Z6216,(R u80 (R Z808 u72 72) 80),(R u80 (R Z808 u72 72) 80)⟩,Z1837,Z2767,(R (R Z4978 u63 63) u127 127)⟩,⟨⟨Z1103,Z6502,Z1103,Z1103⟩,(R u7 Z1981 7),(R u121 Z3059 121),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5646 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6957,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2285,Z3501⟩,⟨⟨(R u12 Z561 12),Z6046,(R u12 Z561 12),(R u12 Z561 12)⟩,(R u80 Z1652 80),(R u50 Z2576 50),Z3782⟩,⟨⟨(R u65 Z854 65),Z6292,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1857,(R Z2874 u120 120),(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R u7 Z1139 7),(R Z6554 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2030,(R u62 (R u57 Z3131 57) 62),Z5270⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5715,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1497,(R Z7150 u74 74),Z1497,Z1497⟩,Z2347,Z3564⟩,⟨⟨(R Z649 u69 69),Z6100,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u50 Z1718 50),(R u99 Z2649 99),Z3835⟩,⟨⟨Z954,Z6400,Z954,Z954⟩,Z1900,(R u57 Z2942 57),(R (R Z5119 u20 20) u84 84)⟩,⟨⟨(R u71 Z1175 71),Z6611,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 (R u107 Z2112 107) 121),(R u126 Z3207 126),Z5447⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5837 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1580,(R Z7529 u28 28),Z1580,Z1580⟩,(R (R Z2427 u43 43) u63 63),Z3632⟩,⟨⟨(R u7 Z723 7),(R Z6154 u74 74),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1763 u114 114),(R (R (R Z2714 u84 84) u114 114) u120 120),Z3879⟩,⟨⟨Z1060,Z6450,Z1060,Z1060⟩,(R (R Z1949 u46 46) u54 54),(R u121 Z2958 121),(R (R Z5150 u20 20) u84 84)⟩,⟨⟨(R u121 Z1276 121),Z6694,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2186 u74 74),Z3335,(R (R Z5502 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5586 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1373,(R Z6888 u74 74),Z1373,Z1373⟩,(R u12 Z2258 12),Z3433⟩,⟨⟨(R u12 Z453 12),Z6010,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1637,(R Z7765 u28 28),Z1637,Z1637⟩,Z2501,Z3738⟩,⟨⟨(R u1 Z814 1),Z6232,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u99 Z1845 99),(R u126 Z2806 126),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨Z1113,Z6516,Z1113,Z1113⟩,(R u7 Z1993 7),(R (R (R Z3093 u28 28) u58 58) u64 64),Z5224⟩⟩,⟨⟨⟨Z141,Z5661,Z141,Z141⟩,⟨Z1459,(R Z7039 u74 74),Z1459,Z1459⟩,Z2310,Z3519⟩,⟨⟨Z615,Z6056,Z615,Z615⟩,(R u1 Z1677 1),(R (R (R u50 Z2585 50) u54 54) u58 58),Z3803⟩,⟨⟨(R u50 (R u26 Z882 26) 50),Z6359,(R u50 (R u26 Z882 26) 50),(R u50 (R u26 Z882 26) 50)⟩,Z1861,(R u56 Z2884 56),(R (R Z5088 u20 20) u84 84)⟩,⟨⟨(R u7 Z1146 7),(R Z6563 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u56 Z2047 56),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R Z5291 u63 63) u127 127)⟩⟩,⟨⟨⟨Z292,Z5745,Z292,Z292⟩,⟨(R u126 Z1535 126),(R Z7165 u74 74),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u126 Z2384 126),Z3570⟩,⟨⟨Z657,(R Z6120 u74 74),Z657,Z657⟩,(R u50 Z1729 50),(R u99 Z2658 99),Z3860⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6408,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z1911,(R u57 Z2946 57),(R (R Z5128 u20 20) u84 84)⟩,⟨⟨(R Z1203 u20 20),Z6660,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u121 (R u107 Z2121 107) 121),(R u126 Z3302 126),Z5459⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z5868 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1590,(R Z7592 u28 28),Z1590,Z1590⟩,(R u107 Z2434 107),Z3665⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z6163 u74 74),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,(R u107 (R u99 Z1799 99) 107),Z2719,(R (R Z4910 u20 20) u84 84)⟩,⟨⟨(R Z1072 u69 69),Z6464,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z1954,(R u121 Z2962 121),(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6713 u74 74),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R u107 Z2219 107),Z3355,Z5517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5540,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1352,Z6834,Z1352,Z1352⟩,(R u107 (R u99 Z2230 99) 107),Z3382⟩,⟨⟨(R u1 Z389 1),Z5964,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1603 u127 127),Z7641,(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2459,Z3689⟩,⟨⟨(R u71 Z748 71),Z6180,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1818,(R Z2741 u54 54),Z4923⟩,⟨⟨Z1077,Z6484,Z1077,Z1077⟩,Z1966,(R u57 Z3020 57),(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5607 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1390,(R Z6893 u74 74),Z1390,Z1390⟩,(R u107 Z2269 107),Z3449⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z6024,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,(R u80 Z1642 80),(R u57 Z2518 57),Z3759⟩,⟨⟨(R u65 Z840 65),(R Z6256 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u99 Z1850 99),(R u56 Z2826 56),(R (R Z5035 u63 63) u127 127)⟩,⟨⟨Z1126,Z6530,Z1126,Z1126⟩,(R u71 Z2013 71),Z3119,(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z5686 u63 63) u127 127),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1476,(R Z7090 u74 74),Z1476,Z1476⟩,Z2328,Z3531⟩,⟨⟨Z628,Z6071,Z628,Z628⟩,(R u65 Z1695 65),Z2631,Z3823⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z6370,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,Z1885,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R u71 Z1163 71),Z6588,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2067,(R u126 Z3200 126),(R (R Z5309 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5773 u63 63) u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1553,Z7283,Z1553,Z1553⟩,(R u126 Z2393 126),Z3609⟩,⟨⟨(R u80 Z682 80),(R (R Z6132 u28 28) u74 74),(R u80 Z682 80),(R u80 Z682 80)⟩,Z1749,(R u50 Z2668 50),Z3868⟩,⟨⟨(R Z1046 u5 5),Z6432,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R Z1923 u69 69),(R u121 Z2951 121),(R (R Z5138 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z6675,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,Z2151,Z3318,(R (R Z5472 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5550 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1359,(R Z6846 u28 28),Z1359,Z1359⟩,(R u107 Z2238 107),Z3388⟩,⟨⟨(R u65 Z427 65),Z5984,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z7742 u28 28),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,(R u80 Z2487 80),Z3710⟩,⟨⟨(R u80 Z800 80),(R Z6196 u28 28),(R u80 Z800 80),(R u80 Z800 80)⟩,Z1833,Z2758,(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z6494 u28 28),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z1975,(R u121 (R u107 Z3047 107) 121),(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5630,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6898 u74 74),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u107 Z2274 107),Z3458⟩,⟨⟨(R u12 Z548 12),(R Z6032 u74 74),(R u12 Z548 12),(R u12 Z548 12)⟩,(R u80 Z1649 80),(R u121 Z2550 121),Z3776⟩,⟨⟨(R u65 Z849 65),Z6276,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u99 Z1854 99),Z2864,(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R u7 Z1132 7),(R Z6548 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u99 (R u71 Z2021 71) 99),Z3124,Z5260⟩⟩,⟨⟨⟨Z259,Z5703,Z259,Z259⟩,⟨Z1490,(R (R Z7135 u28 28) u74 74),Z1490,Z1490⟩,Z2344,Z3547⟩,⟨⟨Z641,Z6092,Z641,Z641⟩,(R u65 Z1703 65),(R u99 Z2645 99),Z3829⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6386,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R Z1895 u5 5),(R u57 Z2939 57),(R (R (R (R Z5114 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z1171 71),Z6600,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u57 Z2089 57),(R u126 Z3204 126),(R (R Z5430 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5819,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z1577 u63 63),Z7510,(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R (R Z2424 u43 43) u63 63),Z3616⟩,⟨⟨(R u7 Z719 7),(R Z6148 u74 74),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1759 u114 114),(R u56 (R u50 Z2678 50) 56),Z3876⟩,⟨⟨Z1054,Z6444,Z1054,Z1054⟩,Z1931,(R u121 Z2955 121),(R (R Z5146 u20 20) u84 84)⟩,⟨⟨(R u57 (R u26 Z1245 26) 57),Z6683,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,(R (R Z2162 u46 46) u58 58),Z3323,Z5490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5571 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1369,(R Z6884 u74 74),Z1369,Z1369⟩,(R u12 Z2255 12),Z3427⟩,⟨⟨(R Z436 u74 74),(R Z5992 u28 28),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z7759 u28 28),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R u80 Z2498 80),Z3733⟩,⟨⟨(R u80 (R (R Z809 u72 72) u76 76) 80),Z6220,(R u80 (R (R Z809 u72 72) u76 76) 80),(R u80 (R (R Z809 u72 72) u76 76) 80)⟩,Z1838,Z2769,Z4981⟩,⟨⟨Z1105,Z6504,Z1105,Z1105⟩,(R u7 Z1986 7),(R u121 (R u107 Z3060 107) 121),Z5214⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5648,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6980,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R Z2294 u76 76),Z3503⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),Z6048,(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,Z1654,(R (R (R u50 Z2581 50) u54 54) u58 58),Z3783⟩,⟨⟨(R u65 Z856 65),Z6354,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1858,(R (R Z2875 u120 120) u127 127),(R (R Z5069 u20 20) u84 84)⟩,⟨⟨(R u7 Z1141 7),(R Z6555 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2041,(R u126 (R u121 Z3155 121) 126),Z5275⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5716 u63 63) u127 127),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1498,(R Z7158 u74 74),Z1498,Z1498⟩,(R u126 Z2377 126),Z3566⟩,⟨⟨(R Z650 u69 69),(R Z6104 u74 74),(R Z650 u69 69),(R Z650 u69 69)⟩,Z1723,(R u99 Z2651 99),Z3854⟩,⟨⟨Z961,Z6402,Z961,Z961⟩,Z1902,(R u57 Z2943 57),(R (R Z5125 u20 20) u84 84)⟩,⟨⟨Z1177,Z6622,Z1177,Z1177⟩,(R u121 Z2115 121),(R u126 Z3208 126),Z5450⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72),(R (R Z5849 u63 63) u127 127),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72)⟩,⟨Z1581,Z7559,Z1581,Z1581⟩,(R u107 Z2428 107),Z3653⟩,⟨⟨(R u7 Z725 7),(R Z6155 u74 74),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1764 u114 114),(R (R (R Z2715 u84 84) u114 114) u120 120),Z3881⟩,⟨⟨Z1064,Z6452,Z1064,Z1064⟩,(R (R Z1950 u46 46) u54 54),(R u121 Z2959 121),(R (R Z5152 u20 20) u84 84)⟩,⟨⟨(R u121 Z1277 121),Z6700,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2187 u74 74),Z3351,(R (R Z5505 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5590,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1375,(R Z6889 u74 74),Z1375,Z1375⟩,Z2259,Z3443⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z6012,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R u80 Z1638 80),Z7808,(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2507,Z3754⟩,⟨⟨(R u1 Z817 1),Z6240,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u99 Z1846 99),(R u126 Z2807 126),Z5010⟩,⟨⟨Z1115,Z6518,Z1115,Z1115⟩,(R u7 Z1997 7),(R (R (R Z3094 u28 28) u58 58) u64 64),Z5227⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5662 u63 63) u127 127),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1461,(R Z7049 u74 74),Z1461,Z1461⟩,Z2313,Z3521⟩,⟨⟨Z618,Z6058,Z618,Z618⟩,(R u1 Z1678 1),(R (R (R u50 Z2586 50) u54 54) u58 58),Z3805⟩,⟨⟨(R u50 (R u26 Z884 26) 50),Z6360,(R u50 (R u26 Z884 26) 50),(R u50 (R u26 Z884 26) 50)⟩,Z1862,(R u56 Z2885 56),(R (R Z5091 u20 20) u84 84)⟩,⟨⟨(R u7 Z1148 7),(R Z6568 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2052,(R u126 Z3195 126),Z5294⟩⟩,⟨⟨⟨Z293,Z5748,Z293,Z293⟩,⟨(R u126 Z1536 126),(R Z7167 u74 74),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u126 Z2386 126),Z3572⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z6124 u74 74),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,Z1734,(R u99 Z2659 99),Z3861⟩,⟨⟨(R Z969 u67 67),(R Z6412 u28 28),(R Z969 u67 67),(R Z969 u67 67)⟩,(R Z1919 u69 69),(R u57 Z2947 57),(R (R Z5130 u20 20) u84 84)⟩,⟨⟨Z1210,Z6664,Z1210,Z1210⟩,(R u121 (R u107 Z2123 107) 121),(R u126 Z3303 126),(R (R Z5463 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z5871 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1591,(R Z7593 u28 28),Z1591,Z1591⟩,(R u107 Z2438 107),Z3668⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z6164 u74 74),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,(R u107 (R u99 Z1802 99) 107),Z2731,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R Z1073 u69 69),Z6472,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z1957,(R u121 Z2963 121),(R (R Z5165 u20 20) u84 84)⟩,⟨⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z6734 u74 74),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R u107 (R u99 Z2220 99) 107),Z3357,(R (R Z5520 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20867 ok20867)
