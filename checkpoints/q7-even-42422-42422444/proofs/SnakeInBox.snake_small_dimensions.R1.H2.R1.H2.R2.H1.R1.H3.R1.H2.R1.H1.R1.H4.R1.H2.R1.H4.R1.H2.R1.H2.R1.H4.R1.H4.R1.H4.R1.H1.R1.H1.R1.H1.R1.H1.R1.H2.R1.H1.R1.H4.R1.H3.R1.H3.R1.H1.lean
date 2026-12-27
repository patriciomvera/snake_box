import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s36784 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 8560199054298754662412) (lf 90117)) (node (lf 7084274890716363292816) (lf 126450682986507) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 46734412128261) (lf 94564711563308) (lf 46734412128261) (lf 46734412128261)) (node (lf 135805726957799) (lf 9372063002007264231514) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 112710479093893) (lf 3539321) (lf 909828290133966874) (lf 112710479093893)) (node (lf 11068532859376786292772) (lf 9150287705672744402968) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12249124496039062568972) (lf 6711590964) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1957999) (lf 909811794976522266) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 1035913683047514123) (lf 999907981276201030) (lf 46732801187861)) (node (lf 3557187603) (lf 1143997876692221976) (lf 3557187603) (lf 3557187603)) (node (lf 6107619411) (lf 900825485301841984) (lf 6107619411) (lf 6107619411)) (node (lf 17114800375) (lf 122055857782806) (lf 17114800375) (lf 17114800375))) (node (node (lf 121506840682651) (lf 102260353220619) (lf 121506840682651) (lf 121506840682651)) (node (lf 69823216705567) (lf 9150503880653881835548) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701915) (lf 112155958083660) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293455) (lf 130855037943876) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597575) (lf 3391829) (lf 7010483405318030360596) (lf 1597575)) (node (lf 11476983971) (lf 136348502523990) (lf 11476983971) (lf 11476983971)) (node (lf 127007083520195) (lf 1144008871808630828) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870067985174806694) (lf 16442818572) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302673) (lf 3539327) (lf 8191093047033168429088) (lf 1302673)) (node (lf 6936768500368374268044) (lf 918817891967991832) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 1117019159478976564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449944145) (lf 1103489672657010736) (lf 7449944145) (lf 7449944145))) (node (node (lf 10268893331) (lf 1008900883591462956) (lf 8560289163674697580624) (lf 10268893331)) (node (lf 12416508055) (lf 1116976278525476888) (lf 12416508055) (lf 12416508055)) (node (lf 8120885333) (lf 1116998268757917760) (lf 8120885333) (lf 8120885333)) (node (lf 1007675) (lf 114359947362336) (lf 1007675) (lf 1007675))) (node (node (lf 8117414155484147122316) (lf 105558753935367) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140200551866527) (lf 9150566931048665137180) (lf 140200551866527) (lf 140200551866527)) (node (lf 1008928926708908190) (lf 1035940071327170636) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522845) (lf 8781325796003048243212) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3342687) (lf 7674566193072293806102) (lf 11074183301)) (node (lf 11544076420) (lf 123154362826848) (lf 11544076420) (lf 11544076420)) (node (lf 7047094345) (lf 105558888153140) (lf 7047094345) (lf 7047094345)) (node (lf 8121032777) (lf 16443490398) (lf 8121032777) (lf 8121032777))) (node (node (lf 5435957261) (lf 900803497418096664) (lf 7010555471708161441828) (lf 5435957261)) (node (lf 11879702699) (lf 837753100285984792) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 9371846811632964010042) (lf 16040730831) (lf 16040730831)) (node (lf 974899) (lf 84671790792716) (lf 974899) (lf 974899))) (node (node (lf 101165808427156) (lf 105557411659787) (lf 101165808427156) (lf 101165808427156)) (node (lf 1531963) (lf 918820090991247388) (lf 1531963) (lf 1531963)) (node (lf 8120967193) (lf 918844280918343752) (lf 8120967193) (lf 8120967193)) (node (lf 14093884496544902529118) (lf 12349390886) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10671579287) (lf 1035933476740448320) (lf 10671579287) (lf 10671579287)) (node (lf 106115557171377) (lf 94564711301164) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345375905) (lf 1144034160575987796) (lf 141302345375905) (lf 141302345375905)) (node (lf 3375405) (lf 6272640659568023879692) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1155211) (lf 3309935) (lf 7674566195271317061658) (lf 1155211)) (node (lf 10994466657705893576714) (lf 139647305891940) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120410416455883) (lf 112155958018100) (lf 120410416455883) (lf 120410416455883)) (node (lf 15235375275) (lf 1103478675661520916) (lf 15235375275) (lf 15235375275))) (node (node (lf 10134659219) (lf 85770967089180) (lf 7453277332776530870314) (lf 10134659219)) (node (lf 4362477613) (lf 8043681219631762702360) (lf 4362477613) (lf 4362477613)) (node (lf 114912858317001) (lf 1116994970223034426) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859763) (lf 96766955749396) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539944263818) (lf 9328951348) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 855787295844155546) (lf 864776896133988380) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245066907) (lf 1035937872303800392) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249018081) (lf 111062486171696) (lf 17249018081) (lf 17249018081))) (node (node (lf 88521357631641) (lf 112156897542155) (lf 88521357631641) (lf 88521357631641)) (node (lf 6644359235) (lf 864785693166534700) (lf 6644359235) (lf 6644359235)) (node (lf 107598678076773038304280612) (lf 1117015860944044118) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506491) (lf 7674638245168773726220) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548875) (lf 3342663) (lf 8560289126291302236172) (lf 548875)) (node (lf 8265006124671624741008) (lf 139646433132555) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 112163609419970) (lf 1008900880974135340) (lf 112163609419970) (lf 112163609419970)) (node (lf 128108608413863) (lf 9150621011627589025888) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7526974222789667537028) (lf 3391869) (lf 1071957876719599642) (lf 7526974222789667537028)) (node (lf 11068532859376786243596) (lf 7084324427007554584600) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121509793849541) (lf 1008926169741606964) (lf 121509793849541) (lf 121509793849541)) (node (lf 13503584176538181550126) (lf 792721503602212896) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 86321931657349) (lf 94567060111404) (lf 1044949475108126800) (lf 86321931657349)) (node (lf 12550824099) (lf 1035911484024733720) (lf 12550824099) (lf 12550824099)) (node (lf 119860928987282) (lf 8486421113790339317824) (lf 119860928987282) (lf 119860928987282)) (node (lf 2089207) (lf 91269800181786) (lf 2089207) (lf 2089207))) (node (node (lf 121506572230797) (lf 1008908580441292858) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691405487) (lf 85768618541084) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825364418639) (lf 1035940071327039564) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227927) (lf 127556637229126) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3408215) (lf 6493992585651732906004) (lf 1335443)) (node (lf 15235113123) (lf 139646433148939) (lf 15235113123) (lf 15235113123)) (node (lf 1035937878814244998) (lf 918836583665713204) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 57731273498697) (lf 16442982432) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433739) (lf 702645106632753163) (lf 7674638256163890004000) (lf 1433739)) (node (lf 8707709974640019669132) (lf 1008889885857579032) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465223) (lf 8043645209526441345082) (lf 5436465223) (lf 5436465223)) (node (lf 7315529777) (lf 122058139721822) (lf 7315529777) (lf 7315529777))) (node (node (lf 18143619768341) (lf 94564711235595) (lf 18143619768341) (lf 18143619768341)) (node (lf 16577454231) (lf 774704901304713244) (lf 16577454231) (lf 16577454231)) (node (lf 6510272537) (lf 8486484164185122619456) (lf 6510272537) (lf 6510272537)) (node (lf 2105581) (lf 96768029491236) (lf 2105581) (lf 2105581))) (node (node (lf 4228128799) (lf 105562176667712) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 1116978477548732444) (lf 1581121) (lf 1581121)) (node (lf 1144036915530023070) (lf 9371981929517390020684) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277089) (lf 6493947545257412608012) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1105927) (lf 3539297) (lf 828759098526138390) (lf 1105927)) (node (lf 15503515811) (lf 1117015861950873696) (lf 15503515811) (lf 15503515811)) (node (lf 128107132035269) (lf 1035933474257109044) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355080093896) (lf 1103475376589717516) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 10805715085) (lf 83571944112152) (lf 8191147092427720228900) (lf 10805715085)) (node (lf 11745452199) (lf 7379562404179991855128) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 9150503897146556252218) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 93467883945996) (lf 811091) (lf 811091))) (node (node (lf 85232590957989897410068490) (lf 9060384820) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11585104751532957909034) (lf 1008892084880834588) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 52232909840411) (lf 8486421118188385828936) (lf 52232909840411) (lf 52232909840411)) (node (lf 141304358887647) (lf 111061815083046) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14966579351) (lf 1144019867529101376) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695665) (lf 7084387488397454164012) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445746397716005126304) (lf 1144037459110920276) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3506477) (lf 8560036924712169029644) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1155085) (lf 3457393) (lf 6494019610548032061466) (lf 1155085)) (node (lf 102815948431523) (lf 1144040758518464614) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698520779) (lf 1035940071326974004) (lf 14698520779) (lf 14698520779)) (node (lf 129757540335786) (lf 909808496441638932) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 10403111059) (lf 837755301926486044) (lf 999900283755282474) (lf 10403111059)) (node (lf 4362477585) (lf 9150485864056349065240) (lf 4362477585) (lf 4362477585)) (node (lf 114912724066449) (lf 1008908577824047162) (lf 114912724066449) (lf 114912724066449)) (node (lf 991349) (lf 108861583835156) (lf 991349) (lf 991349))) (node (node (lf 18143888236565) (lf 136347495333899) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107373) (lf 9150449837458353291292) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253867162) (lf 981894676641169480) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3318163) (lf 130853695766576) (lf 3318163) (lf 3318163))) (node (node (lf 123705863954585) (lf 1144026463994478603) (lf 123705863954585) (lf 123705863954585)) (node (lf 15235326147) (lf 7527172396562072010796) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 139646433263702) (lf 1892455) (lf 1892455)) (node (lf 3277119) (lf 936849886958714892) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 7674521155976508391444) (lf 1106053)) (node (lf 2885984291) (lf 123151745466379) (lf 2885984291) (lf 2885984291)) (node (lf 112163408068740) (lf 8265123224305089069100) (lf 112163408068740) (lf 112163408068740)) (node (lf 135805726941351) (lf 1144040757645852772) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 139275) (lf 3506557) (lf 8560172040397571784730) (lf 139275)) (node (lf 130304007577771) (lf 8264916047727113371672) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323589) (lf 1144034160575987764) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718415) (lf 792723702625468452) (lf 17114718415) (lf 17114718415))) (node (node (lf 85771907383428) (lf 864785690750451723) (lf 7674737355146901635140) (lf 85771907383428)) (node (lf 11363716796102272647188) (lf 981868288362102808) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6376054855) (lf 105559827841088) (lf 6376054855) (lf 6376054855)) (node (lf 141303956185273) (lf 111061009776666) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103914654638221) (lf 1035930175722176523) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575583) (lf 981870486714236956) (lf 12953575583) (lf 12953575583)) (node (lf 123710025195727) (lf 112156897624140) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244315) (lf 130857453863016) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409392645) (lf 3440987) (lf 8781442893991406600212) (lf 1409392645)) (node (lf 3557138469) (lf 119853479051275) (lf 3557138469) (lf 3557138469)) (node (lf 44535120453701) (lf 1008908577555300404) (lf 44535120453701) (lf 44535120453701)) (node (lf 860263) (lf 16443113520) (lf 860263) (lf 860263))) (node (node (lf 1695879) (lf 83571943833624) (lf 8781505950983259668512) (lf 1695879)) (node (lf 4228259887) (lf 1143997876691959832) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 7527172404258653405242) (lf 6375989323) (lf 6375989323)) (node (lf 1657385143260282928) (lf 1103509464806129726) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 88520954929301) (lf 1116987274648551468) (lf 88520954929301) (lf 88520954929301)) (node (lf 1107986675349635222) (lf 8043555121041219354652) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6510256201) (lf 9371954901322555981888) (lf 6510256201) (lf 6510256201)) (node (lf 2007261) (lf 108862657576996) (lf 2007261) (lf 2007261))) (node (node (lf 6375596059) (lf 981890281211904064) (lf 6375596059) (lf 6375596059)) (node (lf 1441187619047604256) (lf 837764092583641132) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332689952801) (lf 6711590996) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326247) (lf 7453178237092054122508) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1237127) (lf 3457381) (lf 1044936278686892054) (lf 1237127)) (node (lf 7046750245) (lf 126450683117579) (lf 7046750245) (lf 7046750245)) (node (lf 127556839325892) (lf 109956800512052) (lf 127556839325892) (lf 127556839325892)) (node (lf 16644907208) (lf 1071933685383413772) (lf 16644907208) (lf 16644907208))) (node (node (lf 14027071633) (lf 83571944226840) (lf 1044936279626416164) (lf 14027071633)) (node (lf 16040452263) (lf 8043645190834743672856) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 1008908577555513402) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 108861046964236) (lf 2023669) (lf 2023669))) (node (node (lf 102814874558611) (lf 5771788299) (lf 102814874558611) (lf 102814874558611)) (node (lf 105016045559979) (lf 1144000075715215388) (lf 105016045559979) (lf 105016045559979)) (node (lf 12765696388194831515674) (lf 1008916274136907848) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1153061708850118878) (lf 130853024677926) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 35736342732825) (lf 981894675969933323) (lf 35736342732825) (lf 35736342732825)) (node (lf 9445602264933595545776) (lf 837764095402262572) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913040483) (lf 1117019159478976596) (lf 6913040483) (lf 6913040483)) (node (lf 3424565) (lf 7305676342096147333132) (lf 3424565) (lf 3424565)))) (node (node (node (lf 81000834017446539126980612) (lf 3359091) (lf 7453250302382673575962) (lf 81000834017446539126980612)) (node (lf 12550758563) (lf 6862891440528599253016) (lf 12550758563) (lf 12550758563)) (node (lf 8043708269824413548682) (lf 119852807913524) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 893005) (lf 1103503964429336596) (lf 893005) (lf 893005))) (node (node (lf 14161240211) (lf 85767544340491) (lf 909828291610361904) (lf 14161240211)) (node (lf 105564995961004) (lf 918817893578801176) (lf 105564995961004) (lf 105564995961004)) (node (lf 8265082710607389065360) (lf 1116994970223149114) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2040053) (lf 87970996813846) (lf 2040053) (lf 2040053))) (node (node (lf 10477894764999764770828) (lf 864793392096739386) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12684992669) (lf 900805693153017884) (lf 12684992669) (lf 12684992669)) (node (lf 15101305051) (lf 8486511190180933402696) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 14899675230) (lf 3383707) (lf 3383707))) (node (node (lf 123705863938201) (lf 119852807913479) (lf 123705863938201) (lf 123705863938201)) (node (lf 14161633475) (lf 8486403088396713525292) (lf 14161633475) (lf 14161633475)) (node (lf 56631493189671) (lf 1008926170010091610) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408193) (lf 7674701295563557027852) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 6051252713483388846100) (lf 1597573)) (node (lf 11208532131) (lf 9328951382) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 9150593961442522431532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 134701181263908) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647215) (lf 3408255) (lf 8560226083593100328986) (lf 647215)) (node (lf 97318390243469) (lf 9371720692151699734552) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 1144037459110920244) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144045712428351662) (lf 1044925281758674980) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 84023517438318590189256710) (lf 94567060389932) (lf 8560289157077627813956) (lf 84023517438318590189256710)) (node (lf 12416606359) (lf 1008889886126374936) (lf 12416606359) (lf 12416606359)) (node (lf 52232641372183) (lf 981890277923536960) (lf 52232641372183) (lf 52232641372183)) (node (lf 1121531563521933496) (lf 96767761055776) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6936696433977169445004) (lf 1144016568389681163) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819325103) (lf 1116978477548617756) (lf 12819325103) (lf 12819325103)) (node (lf 140202833862815) (lf 981896875664425036) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391773) (lf 7010438364923710062604) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3211615) (lf 6272586621870053474326) (lf 4630683653)) (node (lf 94569074278532) (lf 1117012563684425818) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874311) (lf 1144016568389681204) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258185) (lf 16443293766) (lf 7047258185) (lf 7047258185))) (node (node (lf 7600842271574581133446) (lf 837753102903230488) (lf 6494019616045590200356) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 837753099212242968) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 8265042167208377647162) (lf 7449862223) (lf 7449862223)) (node (lf 958515) (lf 1103509465611436106) (lf 958515) (lf 958515))) (node (node (lf 828750302635278484) (lf 1144008872681259052) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711688377) (lf 9371720694350722990108) (lf 16711688377) (lf 16711688377)) (node (lf 5704851481) (lf 9150620994035402981440) (lf 5704851481) (lf 5704851481)) (node (lf 1810621) (lf 127554355527716) (lf 1810621) (lf 1810621))) (node (node (lf 10805829787) (lf 105559827677195) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389105) (lf 94563637559340) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025212065) (lf 1008926169741606996) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522857) (lf 8781343810401557757964) (lf 3522857) (lf 3522857)))) (node (node (node (lf 106507) (lf 3408231) (lf 7674755344256643710998) (lf 106507)) (node (lf 162734700625958) (lf 136347495727115) (lf 162734700625958) (lf 162734700625958)) (node (lf 50033081294923) (lf 109957874253876) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906463915) (lf 1103469879568367636) (lf 15906463915) (lf 15906463915))) (node (node (lf 1543675923) (lf 1143997877296545816) (lf 7674737338654227218470) (lf 1543675923)) (node (lf 4362477615) (lf 9371810764144247308312) (lf 4362477615) (lf 4362477615)) (node (lf 5436448785) (lf 1144016568389894202) (lf 5436448785) (lf 5436448785)) (node (lf 2023651) (lf 84672327663636) (lf 2023651) (lf 2023651))) (node (node (lf 120409073901723) (lf 123154362794036) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911211163) (lf 8043618171436002656284) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610379350171) (lf 1144024264971288648) (lf 122610379350171) (lf 122610379350171)) (node (lf 1148553160883421374) (lf 12349472816) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 53330676293657) (lf 112155958018059) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602263833815416992) (lf 864785692092792876) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1859779) (lf 1035947767908483158) (lf 1859779) (lf 1859779)) (node (lf 3359035) (lf 8560054939110678544396) (lf 3359035) (lf 3359035)))) (node (node (node (lf 95118293082253) (lf 3408249) (lf 828759098794573850) (lf 95118293082253)) (node (lf 26941055131661) (lf 702645110525100056) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 136347495596084) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315497005) (lf 909809595953266710) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801122323) (lf 981870486713761803) (lf 8191246178216592326704) (lf 46732801122323)) (node (lf 105564995944592) (lf 1008889885857841176) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229187940496) (lf 900825484228100160) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121147479) (lf 12349259798) (lf 8121147479) (lf 8121147479))) (node (node (lf 1279039888305586188) (lf 900822189384204346) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356244511) (lf 918820091528314908) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101304989) (lf 1117002666804543560) (lf 15101304989) (lf 15101304989)) (node (lf 3162383) (lf 108864805060676) (lf 3162383) (lf 3162383))) (node (node (lf 106113677861009) (lf 123154631229524) (lf 106113677861009) (lf 106113677861009)) (node (lf 46734412161093) (lf 9371864818334892130348) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798886) (lf 1117012562409193562) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522881) (lf 8560181039900245147660) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 8781559983183671934988) (lf 155653)) (node (lf 8264866511433774596240) (lf 136348502523988) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 97926681115941660810297348) (lf 1035922479140995116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777095) (lf 1035951066443448416) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552835717) (lf 3187075) (lf 936849887898239002) (lf 112711552835717)) (node (lf 90673421184014633310388236) (lf 9371648634557661675544) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12249124497688531337228) (lf 126450683002932) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523735143) (lf 909811795379175450) (lf 8523735143) (lf 8523735143))) (node (node (lf 46732801122309) (lf 1116978478555529244) (lf 999910180299456586) (lf 46732801122309)) (node (lf 1532083) (lf 981868287690981400) (lf 1532083) (lf 1532083)) (node (lf 5839151171) (lf 8486403099391829803072) (lf 5839151171) (lf 5839151171)) (node (lf 16712130791) (lf 127553416003606) (lf 16712130791) (lf 16712130791))) (node (node (lf 86322065875085) (lf 102263910219834) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732417495893935505438) (lf 85767679016988) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 69825498701911) (lf 981896874993287244) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326223) (lf 111063962566726) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204363) (lf 3424597) (lf 7674566191972782178324) (lf 1204363)) (node (lf 12013854883) (lf 136347495612427) (lf 12013854883) (lf 12013854883)) (node (lf 127007486189767) (lf 9150620983040286703660) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 16442884116) (lf 1908841) (lf 1908841))) (node (node (lf 1433745) (lf 9060401163) (lf 828755800662294560) (lf 1433745)) (node (lf 8707709976289488486564) (lf 83568521281560) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 1144040757645852724) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449944113) (lf 134704134553680) (lf 7449944113) (lf 7449944113))) (node (node (lf 10671546515) (lf 1008900880973791243) (lf 8781695136252470034526) (lf 10671546515)) (node (lf 16577405095) (lf 1143997876692353048) (lf 16577405095) (lf 16577405095)) (node (lf 5839167513) (lf 1144019866924793920) (lf 5839167513) (lf 5839167513)) (node (lf 1007725) (lf 127554087092256) (lf 1007725) (lf 1007725))) (node (node (lf 8117414157133615890572) (lf 105562176651328) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114325167) (lf 1008892085149630492) (lf 17114325167) (lf 17114325167)) (node (lf 1144037465621479582) (lf 1117004865827799116) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3178785) (lf 5903651734897633214476) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 8191075027137100775446) (lf 13221666949)) (node (lf 1368103) (lf 123152013983755) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 981890277923356724) (lf 114912455614661) (lf 114912455614661)) (node (lf 991337) (lf 16443572328) (lf 991337) (lf 991337))) (node (node (lf 3288604689) (lf 83571944095768) (lf 7231916400593078714404) (lf 3288604689)) (node (lf 11879702695) (lf 8486340027006813945880) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 918836584202731578) (lf 13893198023) (lf 13893198023)) (node (lf 1007715) (lf 87970325725196) (lf 1007715) (lf 1007715))) (node (node (lf 1269787) (lf 105562444922932) (lf 1269787) (lf 1269787)) (node (lf 34638576115739) (lf 85767544537116) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120770585) (lf 8043699260418551283784) (lf 8120770585) (lf 8120770585)) (node (lf 14093884496544902529086) (lf 104464745218086) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12819095707) (lf 1116998269764829248) (lf 12819095707) (lf 12819095707)) (node (lf 106115557171361) (lf 1035922479140732972) (lf 106115557171361) (lf 106115557171361)) (node (lf 1153045214564942032) (lf 123152013983828) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391789) (lf 7305658327697637818380) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1269899) (lf 3375473) (lf 7453223280784909303834) (lf 1269899)) (node (lf 10994520702000933650442) (lf 1117019159478976523) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893214411) (lf 981896874993221684) (lf 13893214411) (lf 13893214411)) (node (lf 130857723248842) (lf 792714906532446228) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 10403094675) (lf 85765396856843) (lf 8560081977201117233194) (lf 10403094675)) (node (lf 4362477585) (lf 8265042148516679974936) (lf 4362477585) (lf 4362477585)) (node (lf 123709085573325) (lf 981886980059775034) (lf 123709085573325) (lf 123709085573325)) (node (lf 1728691) (lf 12349243412) (lf 1728691) (lf 1728691))) (node (node (lf 8043618171440365453450) (lf 126450682724363) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 846779546229620890) (lf 8043645193033766928412) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245001371) (lf 1117002666804428872) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249018049) (lf 114361021104176) (lf 17249018049) (lf 17249018049))) (node (node (lf 106113677910173) (lf 112159514984524) (lf 106113677910173) (lf 106113677910173)) (node (lf 13356277955) (lf 8486367059599694495788) (lf 13356277955) (lf 13356277955)) (node (lf 107598678058756990325784612) (lf 1144037459110920278) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522875) (lf 8191147079233580695564) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286739) (lf 3195211) (lf 8781650055176219508748) (lf 286739)) (node (lf 8265006124671490523280) (lf 119855827861590) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 918844288368394372) (lf 94564711579692) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407143526567) (lf 9371981940512506298464) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 7453340374375221149722) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 7379472332187444281368) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 119853479051316) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718439) (lf 101165808181280) (lf 17114718439) (lf 17114718439))) (node (node (lf 702645114753925252) (lf 94561490010123) (lf 1044957171689521246) (lf 702645114753925252)) (node (lf 12550824083) (lf 1116976278525362200) (lf 12550824083) (lf 12550824083)) (node (lf 5704818709) (lf 105558888316992) (lf 5704818709) (lf 5704818709)) (node (lf 2023655) (lf 93468823470106) (lf 2023655) (lf 2023655))) (node (node (lf 88521223348365) (lf 102263641899066) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405471) (lf 1035913683047972892) (lf 106115691405471) (lf 106115691405471)) (node (lf 105784551419033653416149022) (lf 1117004865827668044) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277079) (lf 122059750096976) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3178841) (lf 8560027921910960783380) (lf 1597587)) (node (lf 8338730055520019054755) (lf 1008926169741606919) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177416278150) (lf 102260219002932) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7047274597) (lf 16443015204) (lf 7047274597) (lf 7047274597))) (node (node (lf 1695883) (lf 702645114081869848) (lf 909828290536620064) (lf 1695883)) (node (lf 8707709976289488437388) (lf 83569595023384) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6376005711) (lf 864793389747929146) (lf 6376005711) (lf 6376005711)) (node (lf 7047094321) (lf 134705745166440) (lf 7047094321) (lf 7047094321))) (node (node (lf 1677910037) (lf 94567328940076) (lf 1677910037) (lf 1677910037)) (node (lf 855785096216887446) (lf 7084324429206577840156) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 8120885321) (lf 9150566950839874437184) (lf 8120885321) (lf 8120885321)) (node (lf 2105565) (lf 12349374500) (lf 2105565) (lf 2105565))) (node (node (lf 6375612447) (lf 105558888153099) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 1144000075715608604) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 9372062994310682837068) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 828747003226963980) (lf 3211559) (lf 3211559)))) (node (node (node (lf 188423) (lf 3375461) (lf 8191147084731138834454) (lf 188423)) (node (lf 15503581351) (lf 1117015860944044043) (lf 15503581351) (lf 15503581351)) (node (lf 1044949476249747652) (lf 1116998268757737524) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16644907238) (lf 909804098797781004) (lf 16644907238) (lf 16644907238))) (node (node (lf 11879456909) (lf 981868290710913048) (lf 8560081973902582349860) (lf 11879456909)) (node (lf 12819226795) (lf 7527136356769936703512) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 9371864826031473524794) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 96766418878476) (lf 811059) (lf 811059))) (node (node (lf 87421711769747) (lf 5637570571) (lf 87421711769747) (lf 87421711769747)) (node (lf 11585104751532957909018) (lf 85768618278940) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12765696389844703002698) (lf 9150503904843137646664) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 141304358887615) (lf 114360350015526) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14966841503) (lf 1144019866924613643) (lf 14966841503) (lf 14966841503)) (node (lf 141300197695649) (lf 7527109346167288709164) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214564843680) (lf 126450683117652) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522861) (lf 8781397853597086302220) (lf 3522861) (lf 3522861)))) (node (node (node (lf 42334217805837) (lf 3482023) (lf 828755800259641370) (lf 42334217805837)) (node (lf 11611234467) (lf 1144050653854679160) (lf 11611234467) (lf 11611234467)) (node (lf 13893198019) (lf 1117004865827602484) (lf 13893198019) (lf 13893198019)) (node (lf 130857051963562) (lf 1103492969312894996) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 12013723795) (lf 864776894657298443) (lf 8560172049193664806954) (lf 12013723795)) (node (lf 106114751783085) (lf 9371846792941266337816) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085556881) (lf 8486511182484352008250) (lf 123709085556881) (lf 123709085556881)) (node (lf 958565) (lf 114359142055956) (lf 958565) (lf 958565))) (node (node (lf 18143888236557) (lf 136348770959412) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107357) (lf 9371810766343270563868) (lf 12685107357) (lf 12685107357)) (node (lf 999920078253801626) (lf 8486484168583169130568) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326211) (lf 13154844740) (lf 3326211) (lf 3326211))) (node (node (lf 123708011454623) (lf 9060401236) (lf 123708011454623) (lf 123708011454623)) (node (lf 13624729795) (lf 900814489111822380) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 1117019159478976598) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309887) (lf 1071957875780075532) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 5903651739295679725588) (lf 1138821)) (node (lf 2886000675) (lf 123154631229526) (lf 2886000675) (lf 2886000675)) (node (lf 112163609419908) (lf 981879283478380588) (lf 112163609419908) (lf 112163609419908)) (node (lf 131407143297191) (lf 1144050653250650212) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 90119) (lf 3539325) (lf 7674737332057157451802) (lf 90119)) (node (lf 103915460059301) (lf 774702705502683160) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724033677) (lf 123152013983796) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718383) (lf 134702523777060) (lf 17114718383) (lf 17114718383))) (node (node (lf 85772108734596) (lf 864785695783780396) (lf 8560181070686570725444) (lf 85772108734596)) (node (lf 1387172460461588500) (lf 8486484142194890063896) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6376054807) (lf 1035933474257272896) (lf 6376054807) (lf 6376054807)) (node (lf 1153058410315284712) (lf 122056126218266) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121506840682637) (lf 1035930178205564986) (lf 121506840682637) (lf 121506840682637)) (node (lf 17114341567) (lf 1008892084881113116) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862875) (lf 1035940071327055948) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277083) (lf 6272559594774731063308) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483134469) (lf 3473755) (lf 1044936278552674324) (lf 2483134469)) (node (lf 6778363941) (lf 119856096378970) (lf 6778363941) (lf 6778363941)) (node (lf 4899528773) (lf 102261292744756) (lf 4899528773) (lf 4899528773)) (node (lf 8121032807) (lf 2007224) (lf 8121032807) (lf 8121032807))) (node (node (lf 1433759) (lf 83572212269080) (lf 8781587015776552484896) (lf 1433759)) (node (lf 7449485359) (lf 7084387477402337886232) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 900822185693216826) (lf 7449731147) (lf 7449731147)) (node (lf 1657385142991847472) (lf 1103509465208782916) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 101715094462613) (lf 1116987273641295883) (lf 101715094462613) (lf 101715094462613)) (node (lf 1107989974287171734) (lf 8264916049926136627228) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 8120967253) (lf 1035933474257403968) (lf 8120967253) (lf 8120967253)) (node (lf 2007229) (lf 111061680865316) (lf 2007229) (lf 2007229))) (node (node (lf 4228112407) (lf 1008911878707740736) (lf 4228112407) (lf 4228112407)) (node (lf 1441187619047604256) (lf 864785690750517292) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510223393) (lf 126450683002964) (lf 6510223393) (lf 6510223393)) (node (lf 3408169) (lf 7674539165976971395084) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1368199) (lf 3506533) (lf 1071957876451164182) (lf 1368199)) (node (lf 7046832167) (lf 126453166162020) (lf 7046832167) (lf 7046832167)) (node (lf 127557309112518) (lf 109956934729780) (lf 127557309112518) (lf 127557309112518)) (node (lf 16040960227) (lf 1103464382010146836) (lf 16040960227) (lf 16040960227))) (node (node (lf 14027202705) (lf 83572212662296) (lf 8560181053094384680996) (lf 14027202705)) (node (lf 16040583343) (lf 8265006119719660945432) (lf 16040583343) (lf 16040583343)) (node (lf 5436465229) (lf 102261292957754) (lf 5436465229) (lf 5436465229)) (node (lf 2007267) (lf 111060070252556) (lf 2007267) (lf 2007267))) (node (node (lf 120407060603027) (lf 9328836660) (lf 120407060603027) (lf 120407060603027)) (node (lf 105016045559963) (lf 7379535384781250838556) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825607806998102042) (lf 109957874352200) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153061708850118846) (lf 96768432144426) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 53328528777241) (lf 981894679258415176) (lf 53328528777241) (lf 53328528777241)) (node (lf 9445602264933595545760) (lf 9150422824656682041388) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892579) (lf 1144040757645852756) (lf 1892579) (lf 1892579)) (node (lf 3473717) (lf 7453250294686092181516) (lf 3473717) (lf 3473717)))) (node (node (node (lf 86321394720901) (lf 3424627) (lf 7674611231267590848538) (lf 86321394720901)) (node (lf 6862972516324592599178) (lf 7084252369413516525592) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 123151745450036) (lf 1679437) (lf 1679437)) (node (lf 892973) (lf 1103509461987557396) (lf 892973) (lf 892973))) (node (node (lf 7748434236364146507923) (lf 85771235786780) (lf 999900284157935664) (lf 7748434236364146507923)) (node (lf 97318457409680) (lf 9150503878454858579992) (lf 97318457409680) (lf 97318457409680)) (node (lf 941365585509941392) (lf 1144016568390025274) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023543) (lf 90170020102166) (lf 2023543) (lf 2023543))) (node (node (lf 1279039888305635348) (lf 864793387331960843) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 864795044787617948) (lf 8043681221830785957916) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 14832853197) (lf 9150593976835685220424) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 15570763880) (lf 3178765) (lf 3178765))) (node (node (lf 106113677893777) (lf 119852807913483) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235375299) (lf 918828887621337132) (lf 15235375299) (lf 15235375299)) (node (lf 65428391780423) (lf 8486511200076538052698) (lf 65428391780423) (lf 65428391780423)) (node (lf 3440961) (lf 8191210129628363997196) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138823) (lf 3539277) (lf 6125039689778361270292) (lf 1138823)) (node (lf 11476967587) (lf 126452897726550) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 9371954890327439704108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8781695141208057757862) (lf 134701583917098) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81605370723245044590002182) (lf 3441023) (lf 8781587012478017601562) (lf 81605370723245044590002182)) (node (lf 130304007577765) (lf 837753097467363352) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 126450683117620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976937) (lf 909820591472197674) (lf 7449976937) (lf 7449976937))) (node (node (lf 10256777027746147745798) (lf 94563771711499) (lf 8781695121958818873412) (lf 10256777027746147745798)) (node (lf 12819308711) (lf 9150593950447406153752) (lf 12819308711) (lf 12819308711)) (node (lf 103367511432038389123694614) (lf 1008911876090413120) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153058410180968632) (lf 12349341728) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 8117288054694580748428) (lf 1144016569262653498) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819325087) (lf 8265123215508996046876) (lf 12819325087) (lf 12819325087)) (node (lf 140202699612367) (lf 9150566957436944203852) (lf 140202699612367) (lf 140202699612367)) (node (lf 3440925) (lf 7453160222693544607756) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3244383) (lf 7010456384819777716246) (lf 10000375941)) (node (lf 11544076450) (lf 1144034161180262490) (lf 11544076450) (lf 11544076450)) (node (lf 7047028807) (lf 900825483422728244) (lf 7047028807) (lf 7047028807)) (node (lf 860261) (lf 16443326538) (lf 860261) (lf 860261))) (node (node (lf 1187857) (lf 864774700399067160) (lf 828755800930730020) (lf 1187857)) (node (lf 4228243495) (lf 837753099346460696) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 900822186766958650) (lf 14027448523) (lf 14027448523)) (node (lf 1007735) (lf 1071971068376105040) (lf 1007735) (lf 1007735))) (node (node (lf 87971199107220) (lf 102258474123275) (lf 87971199107220) (lf 87971199107220)) (node (lf 16711622809) (lf 837755296490618908) (lf 16711622809) (lf 16711622809)) (node (lf 8120868889) (lf 9371981922920320254016) (lf 8120868889) (lf 8120868889)) (node (lf 1153055660864929980) (lf 130852890460196) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 10805829783) (lf 105562445217856) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389089) (lf 94563771777068) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345490641) (lf 119853479051348) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195179) (lf 6272613637970259607564) (lf 3195179) (lf 3195179)))) (node (node (node (lf 221195) (lf 3424615) (lf 6272613645666841002010) (lf 221195)) (node (lf 162734700625956) (lf 136348770959460) (lf 162734700625956) (lf 162734700625956)) (node (lf 99739700883462732043010058) (lf 1035937872303685684) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040878283) (lf 720657312494387220) (lf 16040878283) (lf 16040878283))) (node (node (lf 1812111379) (lf 1143997876691730443) (lf 8191246172719034187814) (lf 1812111379)) (node (lf 4362477615) (lf 7527172385566955733016) (lf 4362477615) (lf 4362477615)) (node (lf 6510223433) (lf 1008908577555529786) (lf 6510223433) (lf 6510223433)) (node (lf 2023635) (lf 87970862596116) (lf 2023635) (lf 2023635))) (node (node (lf 120409073868947) (lf 123154631229492) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816351084699) (lf 837755299309240348) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439131) (lf 981894675970048072) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249067257) (lf 104465416306736) (lf 17249067257) (lf 17249067257))) (node (node (lf 53330676293649) (lf 112159514869836) (lf 53330676293649) (lf 53330676293649)) (node (lf 4765294659) (lf 864785692227010604) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 1117012562409111638) (lf 1859747) (lf 1859747)) (node (lf 3391803) (lf 8781415867995595816972) (lf 3391803) (lf 3391803)))) (node (node (node (lf 112710479126669) (lf 3424633) (lf 7453277323980437848090) (lf 112710479126669)) (node (lf 24741897609229) (lf 8264843990133075312664) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 139646433132596) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941709) (lf 936831193717538838) (lf 1941709) (lf 1941709))) (node (node (lf 29139004497941) (lf 1008892084880637963) (lf 8781541988576371720240) (lf 29139004497941)) (node (lf 1466419) (lf 83569595285528) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 900825484362317888) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 104463671476246) (lf 8523800679) (lf 8523800679))) (node (node (lf 88521223397525) (lf 918836583665713163) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823350956091) (lf 918820091662532636) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832738461) (lf 1144024264971419720) (lf 14832738461) (lf 14832738461)) (node (lf 3211535) (lf 114362363281476) (lf 3211535) (lf 3211535))) (node (node (lf 123705863905425) (lf 9060515924) (lf 123705863905425) (lf 123705863905425)) (node (lf 55530505183301) (lf 94563772039212) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777123) (lf 1144034160576069722) (lf 131407277777123) (lf 131407277777123)) (node (lf 3547567) (lf 8781541968785162420236) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155659) (lf 3260743) (lf 8191291194421656813580) (lf 155659)) (node (lf 8265006124671624773784) (lf 136347495596043) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 112713432342723) (lf 1116987273641623596) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777063) (lf 1117015860944076896) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112711552966797) (lf 3219847) (lf 999900282681540634) (lf 112711552966797)) (node (lf 11068532859376786292748) (lf 774702702281457688) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912724082885) (lf 136347495612468) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735119) (lf 936833392740794394) (lf 8523735119) (lf 8523735119))) (node (node (lf 83418980732527781374738436) (lf 1116978477548142603) (lf 1071967774337515594) (lf 83418980732527781374738436)) (node (lf 1466531) (lf 1008889885857857560) (lf 1466531) (lf 1466531)) (node (lf 14698569923) (lf 9150485886046581620800) (lf 14698569923) (lf 14698569923)) (node (lf 2040055) (lf 87971265249306) (lf 2040055) (lf 2040055))) (node (node (lf 103914386186389) (lf 981886979388424203) (lf 103914386186389) (lf 103914386186389)) (node (lf 11732696719070832476190) (lf 981870486714220572) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 69825364451415) (lf 1008918473160163404) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195157) (lf 114362497499206) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3490133) (lf 8560009907512451268628) (lf 1335435)) (node (lf 15235080355) (lf 136348770959446) (lf 15235080355) (lf 15235080355)) (node (lf 927851487757353094) (lf 9372062976718496792620) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7047274597) (lf 16442900502) (lf 7047274597) (lf 7047274597))) (node (node (lf 1695889) (lf 126452897726475) (lf 8191120068630932701216) (lf 1695889)) (node (lf 8707655931444491223180) (lf 83568655499288) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 1144050653250650164) (lf 1695823) (lf 1695823)) (node (lf 7449747505) (lf 122058139672670) (lf 7449747505) (lf 7449747505))) (node (node (lf 711652314142883974) (lf 94564711235591) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16577405079) (lf 9150620972045170425880) (lf 16577405079) (lf 16577405079)) (node (lf 6510272585) (lf 8265123235300205346880) (lf 6510272585) (lf 6510272585)) (node (lf 208915397509228) (lf 91270471270436) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 2214846491) (lf 105558753935371) (lf 2214846491) (lf 2214846491)) (node (lf 17114325151) (lf 9150593952646429409308) (lf 17114325151) (lf 17114325151)) (node (lf 9371954918371161129118) (lf 1144026463994675276) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211553) (lf 6125012663782550487052) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221798021) (lf 3490145) (lf 6493992586751244533782) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 1035951068658057312) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128106595147973) (lf 1008911876090232884) (lf 128106595147973) (lf 128106595147973)) (node (lf 860233) (lf 16443621486) (lf 860233) (lf 860233))) (node (node (lf 5436088337) (lf 83568521052171) (lf 7305703376888051138596) (lf 5436088337)) (node (lf 12819243183) (lf 9150422813661565763608) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 8265060181606887161914) (lf 14966972619) (lf 14966972619)) (node (lf 1007699) (lf 90169349013516) (lf 1007699) (lf 1007699))) (node (node (lf 50031738724379) (lf 109955995041799) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 85767678754844) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900407449786155080) (lf 8265060189303468556360) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 14093884496544902398014) (lf 107763280150566) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14966579355) (lf 1116998268757737483) (lf 14966579355) (lf 14966579355)) (node (lf 106115557105825) (lf 1116987273641361452) (lf 106115557105825) (lf 106115557105825)) (node (lf 1013431976714698912) (lf 1035951066443415636) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3440941) (lf 7453232280287582666764) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1400971) (lf 3408241) (lf 6272640667264605274138) (lf 1400971)) (node (lf 102816082665643) (lf 1117019160754192486) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410282221763) (lf 1008918473160097844) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857723248810) (lf 134702523645972) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 12013707411) (lf 85771235524636) (lf 909828291207708714) (lf 12013707411)) (node (lf 532529) (lf 900803495069286424) (lf 532529) (lf 532529)) (node (lf 123709085573321) (lf 9150566947541339553850) (lf 123709085573321) (lf 123709085573321)) (node (lf 1108019663920054450) (lf 104463537258516) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 8043618172539877081226) (lf 126453166161972) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855786745484361882) (lf 864776897073512476) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 120410684874907) (lf 1144024264971305032) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248821441) (lf 122057602613296) (lf 17248821441) (lf 17248821441))) (node (node (lf 123705863954589) (lf 1035940071326973963) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624713411) (lf 9150449846254446313516) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 126450683117654) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162431) (lf 8560081960708442816524) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548883) (lf 3244363) (lf 8781695091172493295628) (lf 548883)) (node (lf 1335331) (lf 119852807929867) (lf 1335331) (lf 1335331)) (node (lf 918844288368394372) (lf 1035922479141011500) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 127008828350631) (lf 9372063005305799114848) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7527046286980976582794) (lf 3441021) (lf 7674701303260138422298) (lf 7527046286980976582794)) (node (lf 103915728511147) (lf 774702704428941336) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713566560397) (lf 1035947767908483124) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 909815093511405600) (lf 16040911055) (lf 16040911055))) (node (node (lf 85772108734610) (lf 837764092583575563) (lf 1071978769453793374) (lf 85772108734610)) (node (lf 1387172460461703204) (lf 1143997876692238360) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12544308434414017740820) (lf 981890277923520576) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2039929) (lf 96767358402586) (lf 2039929) (lf 2039929))) (node (node (lf 103914654638229) (lf 102261292744715) (lf 103914654638229) (lf 103914654638229)) (node (lf 140200686117051) (lf 1116978477548601372) (lf 140200686117051) (lf 140200686117051)) (node (lf 105785658228184424395685918) (lf 1144026463994544204) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293463) (lf 127557308317776) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597603) (lf 3359067) (lf 7010555462912068419604) (lf 1597603)) (node (lf 1351717) (lf 1008926169741606923) (lf 1351717) (lf 1351717)) (node (lf 1035941177349128326) (lf 102260353220660) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032807) (lf 16443031590) (lf 8121032807) (lf 8121032807))) (node (node (lf 1302663) (lf 774702707851493400) (lf 999900283084193824) (lf 1302663)) (node (lf 3288719403) (lf 1035911484024455192) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 8486367067296275890234) (lf 7449747535) (lf 7449747535)) (node (lf 1657385143260479568) (lf 127555697860712) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 2214797335) (lf 1035922479140667403) (lf 2214797335) (lf 2214797335)) (node (lf 1107989974287270054) (lf 7527046286976412385308) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 5839069209) (lf 1008911876358930496) (lf 5839069209) (lf 5839069209)) (node (lf 2105533) (lf 104464611000356) (lf 2105533) (lf 2105533))) (node (node (lf 2080595991) (lf 105562445103168) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028272) (lf 9150620974244193681436) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510338129) (lf 119852807929940) (lf 6510338129) (lf 6510338129)) (node (lf 3260711) (lf 7010456379322219577356) (lf 3260711) (lf 3260711)))) (node (node (node (lf 319495) (lf 3391845) (lf 8781442895090918227990) (lf 319495)) (node (lf 1035923583015338118) (lf 1144037459715145824) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114362699792580) (lf 1144019866924613684) (lf 114362699792580) (lf 114362699792580)) (node (lf 15638249672) (lf 936825696159399948) (lf 15638249672) (lf 15638249672))) (node (node (lf 14026940557) (lf 1008889888475185176) (lf 891813892295540772) (lf 14026940557)) (node (lf 16040452267) (lf 864774696976515096) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 102260353433658) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 12349177868) (lf 679987) (lf 679987))) (node (node (lf 102815008792731) (lf 9328820276) (lf 102815008792731) (lf 102815008792731)) (node (lf 11585104751532957843482) (lf 1035913683047710748) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12765696389844703002650) (lf 109956934828104) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 140204310388927) (lf 122056931524646) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1318945) (lf 109960223178824) (lf 1318945) (lf 1318945)) (node (lf 141300197630113) (lf 837764094328520748) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214430625952) (lf 136347495727188) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3375413) (lf 828755799320117260) (lf 3375413) (lf 3375413)))) (node (node (node (lf 80999653353768227677749252) (lf 3506545) (lf 7010528444612839030810) (lf 80999653353768227677749252)) (node (lf 12550774955) (lf 1144050653250650123) (lf 12550774955) (lf 12550774955)) (node (lf 14698537163) (lf 1144026463994478644) (lf 14698537163) (lf 14698537163)) (node (lf 1941613) (lf 936830094205911060) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 918820090991050763) (lf 7674755355251759988778) (lf 14161207443)) (node (lf 106114751766673) (lf 918817892505059352) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085524113) (lf 9150593969139103825978) (lf 123709085524113) (lf 123709085524113)) (node (lf 958549) (lf 122055723565076) (lf 958549) (lf 958549))) (node (node (lf 15944730714125) (lf 139646432870411) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559213) (lf 7527172387765978988572) (lf 12953559213) (lf 12953559213)) (node (lf 990912328639266970) (lf 9150566955237920948296) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3449251) (lf 13289062470) (lf 3449251) (lf 3449251))) (node (node (lf 88521223381137) (lf 5772050443) (lf 88521223381137) (lf 88521223381137)) (node (lf 14161600707) (lf 8043681230626878980140) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 1144040757645852758) (lf 61029942616103) (lf 61029942616103)) (node (lf 3350935) (lf 7305766414088694906892) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 6272586620770541846548) (lf 1204357)) (node (lf 6644097059) (lf 9060515926) (lf 6644097059) (lf 6644097059)) (node (lf 56630687899719) (lf 9150566939844758159404) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 9372063008604333998182) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 253963) (lf 3359103) (lf 7674755346455666966554) (lf 253963)) (node (lf 95119232770189) (lf 8486276976612030644248) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 1035951066443415604) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773452495) (lf 1103503965503078436) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 47830836387863) (lf 918828887084204043) (lf 8560199085085080240196) (lf 47830836387863)) (node (lf 12819308723) (lf 9150566928849641881624) (lf 12819308723) (lf 12819308723)) (node (lf 7986667591) (lf 1116998268757901376) (lf 7986667591) (lf 7986667591)) (node (lf 9445854497302812360888) (lf 90170691190816) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914386137229) (lf 1116994970222805003) (lf 103914386137229) (lf 103914386137229)) (node (lf 140200686117039) (lf 85768618557468) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025195679) (lf 1117004865827684428) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293467) (lf 7453151215494289850380) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 8781587009179482718228) (lf 4630618117)) (node (lf 6778429477) (lf 1035947767908483083) (lf 6778429477) (lf 6778429477)) (node (lf 57729259987013) (lf 1035930175722176564) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274569) (lf 16443228222) (lf 7047274569) (lf 7047274569))) (node (node (lf 1695903) (lf 837753102634795032) (lf 6494001601647080685604) (lf 1695903)) (node (lf 3154468903) (lf 7379535382582227583000) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 900822185827434554) (lf 6375989319) (lf 6375989319)) (node (lf 1657384043480219696) (lf 936857581996605510) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 101715631349911) (lf 1116987274916986924) (lf 101715631349911) (lf 101715631349911)) (node (lf 1107989973884518550) (lf 774704904525938716) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6510256153) (lf 1116998268758032448) (lf 6510256153) (lf 6510256153)) (node (lf 1941725) (lf 114360215797796) (lf 1941725) (lf 1941725))) (node (node (lf 6375596055) (lf 1008911876090232843) (lf 6375596055) (lf 6375596055)) (node (lf 175926222913568) (lf 900814488306352172) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401457250336) (lf 136347495612500) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424553) (lf 8191048000041778364428) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1630343) (lf 3539301) (lf 7674737329858134196246) (lf 1630343)) (node (lf 7046832165) (lf 136347495727111) (lf 7046832165) (lf 7046832165)) (node (lf 127557309112516) (lf 981894675969933364) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040960203) (lf 1103466581033435156) (lf 16040960203) (lf 16040960203))) (node (node (lf 936845490254913676) (lf 1035911486239457304) (lf 8560289139485441769508) (lf 936845490254913676)) (node (lf 8781505959783715651750) (lf 864774698050256920) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436448841) (lf 1035930175722389562) (lf 5436448841) (lf 5436448841)) (node (lf 2007251) (lf 127552744914956) (lf 2007251) (lf 2007251))) (node (node (lf 120409073885339) (lf 119852807651339) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276715) (lf 7527109337371195686940) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610379350227) (lf 1035937872303784008) (lf 122610379350227) (lf 122610379350227)) (node (lf 1153061708849987774) (lf 108863060230186) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 53328528777233) (lf 1008916276754251848) (lf 53328528777233) (lf 53328528777233)) (node (lf 9445602264933595480224) (lf 9371783753541599313964) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504007363) (lf 1144050653250650196) (lf 15504007363) (lf 15504007363)) (node (lf 3506485) (lf 7674611223571009454092) (lf 3506485) (lf 3506485)))) (node (node (node (lf 95117487743109) (lf 3252619) (lf 8191120065332397817882) (lf 95117487743109)) (node (lf 1417261) (lf 7526974227183351070744) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 6711574580) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693645) (lf 1044916485665652756) (lf 7315693645) (lf 7315693645))) (node (node (lf 1220629) (lf 85770967367708) (lf 1044936280431722544) (lf 1220629)) (node (lf 864788446912544912) (lf 9371864807339775852568) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322190992) (lf 9150620990736868098106) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523817079) (lf 91269531746326) (lf 8523817079) (lf 8523817079))) (node (node (lf 1279039888305635340) (lf 864793392365174842) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1564735) (lf 900805694092541980) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 9371954905720602493000) (lf 14832853149) (lf 14832853149)) (node (lf 3195149) (lf 15973417070) (lf 3195149) (lf 3195149))) (node (node (lf 123705863938193) (lf 123154362794068) (lf 123705863938193) (lf 123705863938193)) (node (lf 1613893) (lf 918828888695078956) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 9150593986731289870426) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473729) (lf 7453376395475658784780) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 6272613642368306118676) (lf 1204359)) (node (lf 12013838499) (lf 126450683002891) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 1035922479141126188) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076843046387410583718) (lf 16443179131) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187979) (lf 3473791) (lf 8781650062872800903194) (lf 1187979)) (node (lf 103915460010125) (lf 864774695634239512) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 136347495727156) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976913) (lf 101166881873968) (lf 7449976913) (lf 7449976913))) (node (node (lf 10256777031044749778950) (lf 94567328825388) (lf 8560289158177139441734) (lf 10256777031044749778950)) (node (lf 12819308695) (lf 9371954879332323426328) (lf 12819308695) (lf 12819308695)) (node (lf 6510272597) (lf 105559827857472) (lf 6510272597) (lf 6510272597)) (node (lf 1040507) (lf 107762877497376) (lf 1040507) (lf 1040507))) (node (node (lf 8117414157133615939732) (lf 900825487650652224) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 17114325179) (lf 981870487385358364) (lf 17114325179) (lf 17114325179)) (node (lf 140202699612319) (lf 1008918473428697164) (lf 140202699612319) (lf 140202699612319)) (node (lf 3473693) (lf 7674521151578461880332) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3277151) (lf 7674539171474529533974) (lf 11074117765)) (node (lf 11074289796) (lf 1144034160575987723) (lf 11074289796) (lf 11074289796)) (node (lf 5436416069) (lf 918839882200645684) (lf 5436416069) (lf 5436416069)) (node (lf 8121032805) (lf 16443375696) (lf 8121032805) (lf 8121032805))) (node (node (lf 2214731789) (lf 864774695634010123) (lf 8560054952304818077732) (lf 2214731789)) (node (lf 7449468967) (lf 8043618169236979400728) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 8486403096093294919738) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 1103509466953613406) (lf 974947) (lf 974947))) (node (node (lf 101165338640532) (lf 102263909990452) (lf 101165338640532) (lf 101165338640532)) (node (lf 136902151184537) (lf 864776894657495068) (lf 136902151184537) (lf 136902151184537)) (node (lf 8120967241) (lf 9372062987713613070400) (lf 8120967241) (lf 8120967241)) (node (lf 2089087) (lf 93469628776486) (lf 2089087) (lf 2089087))) (node (node (lf 12819112095) (lf 1035933476472012864) (lf 12819112095) (lf 12819112095)) (node (lf 106115691323553) (lf 981879282806980652) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025113761) (lf 1035947767908483156) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260715) (lf 7453205258689818394636) (lf 3260715) (lf 3260715)))) (node (node (node (lf 352267) (lf 3457383) (lf 7010483408616565243930) (lf 352267)) (node (lf 1400875) (lf 139647037456484) (lf 1400875) (lf 1400875)) (node (lf 12175202411205714526218) (lf 1117002666804314164) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040878251) (lf 1103472078591655956) (lf 16040878251) (lf 16040878251))) (node (node (lf 1812127763) (lf 774704906874748956) (lf 8560289140584953397286) (lf 1812127763)) (node (lf 4362477613) (lf 900803493995544600) (lf 4362477613) (lf 4362477613)) (node (lf 5436416017) (lf 102261292974138) (lf 5436416017) (lf 5436416017)) (node (lf 2023603) (lf 90169885884436) (lf 2023603) (lf 2023603))) (node (node (lf 6862900449933387776138) (lf 9060515892) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855787295844221098) (lf 9150422815860589019164) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 121510733373595) (lf 1008916274136924232) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249067233) (lf 107763951239216) (lf 17249067233) (lf 17249067233))) (node (node (lf 87046200935750735069642768) (lf 981896874993221643) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033730115) (lf 8043645201829859950636) (lf 5033730115) (lf 5033730115)) (node (lf 59930162274341) (lf 123152013983830) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440955) (lf 828759097855049740) (lf 3440955) (lf 3440955)))) (node (node (node (lf 112711552868493) (lf 3449251) (lf 7674638252865355120666) (lf 112711552868493)) (node (lf 26941055082509) (lf 702645111464624152) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124497688531386436) (lf 119852807929908) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1941677) (lf 765696606900404250) (lf 1941677) (lf 1941677))) (node (node (lf 46731190542357) (lf 85768618082311) (lf 8560289146082511536176) (lf 46731190542357)) (node (lf 3959857203) (lf 1035911484024717336) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 8043681241621995257920) (lf 5839167571) (lf 5839167571)) (node (lf 8523800663) (lf 107762206408726) (lf 8523800663) (lf 8523800663))) (node (node (lf 88521223397517) (lf 102260219002891) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823350956079) (lf 8043699236229295472668) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826911) (lf 9150620998433449492552) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 122058944790596) (lf 3244303) (lf 3244303))) (node (node (lf 123708011454617) (lf 6711574539) (lf 123708011454617) (lf 123708011454617)) (node (lf 55531042054213) (lf 981879282807242796) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643271) (lf 9150621008329054142554) (lf 128108608643271) (lf 128108608643271)) (node (lf 3195205) (lf 7674755338759085572108) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 286731) (lf 3293511) (lf 8781587004781436207116) (lf 286731)) (node (lf 8265006124671624773776) (lf 139647037456468) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 112713432342661) (lf 1144008871808499756) (lf 112713432342661) (lf 112713432342661)) (node (lf 135805324288167) (lf 1144037459110953056) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 6346382602072256233604) (lf 3375485) (lf 1044936278955327514) (lf 6346382602072256233604)) (node (lf 11068532857727317475340) (lf 6862963498122637312024) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 114912724082829) (lf 139646433148980) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 1103509462390210586) (lf 8523735087) (lf 8523735087))) (node (node (lf 86321931657363) (lf 1144000075715018763) (lf 999913478834339920) (lf 86321931657363)) (node (lf 1466515) (lf 83569595301912) (lf 1466515) (lf 1466515)) (node (lf 14698569875) (lf 918839883811356736) (lf 14698569875) (lf 14698569875)) (node (lf 17114783975) (lf 90170288537626) (lf 17114783975) (lf 17114783975))) (node (node (lf 103914386186381) (lf 1008908580172857402) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575611) (lf 1008892084881096732) (lf 12953575611) (lf 12953575611)) (node (lf 69825364451407) (lf 112156897607756) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211543) (lf 122059079008326) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3539285) (lf 8781370836397368541204) (lf 1597579)) (node (lf 12013887651) (lf 139647037456470) (lf 12013887651) (lf 12013887651)) (node (lf 8486430125394151096454) (lf 900822184887795764) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 16442933274) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302667) (lf 702645113813434392) (lf 828759099197227040) (lf 1302667)) (node (lf 8707709976289488486540) (lf 981868287690702872) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465227) (lf 864793388674187322) (lf 5436465227) (lf 5436465227)) (node (lf 7315726417) (lf 134705074077790) (lf 7315726417) (lf 7315726417))) (node (node (lf 1253401) (lf 94567060504620) (lf 1253401) (lf 1253401)) (node (lf 12819259559) (lf 9372062965723380514840) (lf 12819259559) (lf 12819259559)) (node (lf 8120967255) (lf 981890278594658368) (lf 8120967255) (lf 8120967255)) (node (lf 2105589) (lf 93469494558756) (lf 2105589) (lf 2105589))) (node (node (lf 2214846487) (lf 105562445086784) (lf 2214846487) (lf 2214846487)) (node (lf 9371810785588751483038) (lf 9371954881531346681884) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1144037465621381278) (lf 9150621000632472748108) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244321) (lf 6272586616372495335436) (lf 3244321) (lf 3244321)))) (node (node (node (lf 882795696851353733) (lf 3514795) (lf 8560027923010472411158) (lf 882795696851353733)) (node (lf 11745419427) (lf 1035951066443415563) (lf 11745419427) (lf 11745419427)) (node (lf 128107132035271) (lf 105559827677236) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915977) (lf 666609718919331852) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5436219409) (lf 83572212531224) (lf 7674638258362913259556) (lf 5436219409)) (node (lf 16040468655) (lf 9371783742546483036184) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 918836585276473402) (lf 16040714443) (lf 16040714443)) (node (lf 1007667) (lf 91268860657676) (lf 1007667) (lf 1007667))) (node (node (lf 85231410240267290920763402) (lf 112155286732811) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 32439015923739) (lf 981870486713958428) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 918844281857867848) (lf 1794139) (lf 1794139)) (node (lf 14093884496544365527102) (lf 108862791794726) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12819095703) (lf 1116998270033264704) (lf 12819095703) (lf 12819095703)) (node (lf 106115288670369) (lf 1144008871808237612) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214564941984) (lf 1117015860944044116) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3457325) (lf 8191102043237306908684) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1663115) (lf 3441009) (lf 7453232287984164061210) (lf 1663115)) (node (lf 11745468587) (lf 1144040757645852683) (lf 11745468587) (lf 11745468587)) (node (lf 13758980291) (lf 112156897542196) (lf 13758980291) (lf 13758980291)) (node (lf 130857723052202) (lf 1103486372243030036) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 14161191059) (lf 837755296490422283) (lf 936849888971980842) (lf 14161191059)) (node (lf 401425) (lf 8486403077401597247512) (lf 401425) (lf 401425)) (node (lf 123709085556937) (lf 9371927876426256826426) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007157) (lf 107762072190996) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 136348502523956) (lf 1286173) (lf 1286173)) (node (lf 12953559227) (lf 8486367050803601473564) (lf 12953559227) (lf 12953559227)) (node (lf 999920078253867210) (lf 8265123239698251857992) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1157564758855778496) (lf 127555160834096) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 106113677910169) (lf 1117004865827602443) (lf 106113677910169) (lf 106113677910169)) (node (lf 14161584323) (lf 9371810775139363586092) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304034852) (lf 136347495727190) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211583) (lf 909828289194442764) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 5903633724897170210836) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 123154362794070) (lf 2617548835) (lf 2617548835)) (node (lf 109964384813188) (lf 1116987273641639980) (lf 109964384813188) (lf 109964384813188)) (node (lf 135805726941383) (lf 1117019159478976612) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7527046286980775231620) (lf 3473789) (lf 7674728324857902694426) (lf 7527046286980775231620)) (node (lf 97318390292621) (lf 774702704563159064) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 1117012562409111604) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911023) (lf 936836691275677728) (lf 16040911023) (lf 16040911023))) (node (node (lf 83572884127876) (lf 837764098019508268) (lf 8560172060188781084734) (lf 83572884127876)) (node (lf 1387172460461703188) (lf 8265123213309972791320) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 5839151175) (lf 1008911876090396736) (lf 5839151175) (lf 5839151175)) (node (lf 1693419988264583272) (lf 108861986488346) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 121506840682645) (lf 102263910334522) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953575599) (lf 1144000075715477532) (lf 12953575599) (lf 12953575599)) (node (lf 105785658223678075989245982) (lf 1008918473160179788) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326231) (lf 127558247841886) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7674638249566820237332) (lf 7158066364012550996100)) (node (lf 3557072931) (lf 1008926172627337306) (lf 3557072931) (lf 3557072931)) (node (lf 1646665) (lf 981886979388424244) (lf 1646665) (lf 1646665)) (node (lf 7047274569) (lf 16443064362) (lf 7047274569) (lf 7047274569))) (node (node (lf 1433735) (lf 774702701744422923) (lf 7453340377673756033056) (lf 1433735)) (node (lf 3288719399) (lf 1116976278525083672) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 9150449853951027707962) (lf 5302214727) (lf 5302214727)) (node (lf 1657385143260479536) (lf 134706147819630) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 2214797333) (lf 1035922481624170540) (lf 2214797333) (lf 2214797333)) (node (lf 1107989974287270038) (lf 774704903452196892) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 8120885273) (lf 9150593972437638709312) (lf 8120885273) (lf 8120885273)) (node (lf 2007277) (lf 107763145932836) (lf 2007277) (lf 2007277))) (node (node (lf 4228112411) (lf 981890277923356683) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028256) (lf 9372062967922403770396) (lf 175926223028256) (lf 175926223028256)) (node (lf 6510338081) (lf 123151745466452) (lf 6510338081) (lf 6510338081)) (node (lf 3309863) (lf 7305604284502109274124) (lf 3309863) (lf 3309863)))) (node (node (node (lf 581639) (lf 3424613) (lf 999900282413105174) (lf 581639)) (node (lf 3288653861) (lf 1144037459110920203) (lf 3288653861) (lf 3288653861)) (node (lf 1044949476249747652) (lf 918844280247222324) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136355080093896) (lf 1071933684980760588) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 11879587985) (lf 1008889885857349643) (lf 999900283352629284) (lf 11879587985)) (node (lf 12819226791) (lf 864774697110732824) (lf 12819226791) (lf 12819226791)) (node (lf 8781650092566125297862) (lf 981886979388637242) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111830139851395718072385586) (lf 107761535320076) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120407194837147) (lf 9060401204) (lf 120407194837147) (lf 120407194837147)) (node (lf 11585104749883086422042) (lf 1116978477548339228) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12765696389844702937114) (lf 981894675970031688) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 140203773386943) (lf 127554489745446) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 53328528793629) (lf 981894675969933319) (lf 53328528793629) (lf 53328528793629)) (node (lf 7121298999747529801888) (lf 8043618180232095678508) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1859683) (lf 139646433263700) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 7010528436916257636364) (lf 3391797) (lf 3391797)))) (node (node (node (lf 81000833945388945089052676) (lf 3539313) (lf 7305676349792728727578) (lf 81000833945388945089052676)) (node (lf 12550791339) (lf 6346382606463792283672) (lf 12550791339) (lf 12550791339)) (node (lf 14698504387) (lf 5772050484) (lf 14698504387) (lf 14698504387)) (node (lf 893029) (lf 1103496267847827476) (lf 893029) (lf 893029))) (node (node (lf 12013756563) (lf 85770967351324) (lf 855785096081817648) (lf 12013756563)) (node (lf 864788446912544912) (lf 8265060162915189489688) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322191048) (lf 1035930175722520634) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958517) (lf 127553281785876) (lf 958517) (lf 958517))) (node (node (lf 18143888187405) (lf 139647305891892) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559197) (lf 900805693018800156) (lf 12953559197) (lf 12953559197)) (node (lf 999919527894007962) (lf 1008916274405441608) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3482023) (lf 13960151120) (lf 3482023) (lf 3482023))) (node (node (lf 106113677893785) (lf 9328836692) (lf 106113677893785) (lf 106113677893785)) (node (lf 15235342531) (lf 900814490185564204) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 1144050653250650198) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375425) (lf 7453340366678639755276) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 7674539170375017906196) (lf 1335429)) (node (lf 3422904355) (lf 6711590923) (lf 3422904355) (lf 3422904355)) (node (lf 98530627489893313900199942) (lf 1008900881242652716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 2007163) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 385035) (lf 3383707) (lf 8191291202118238208026) (lf 385035)) (node (lf 130303739125901) (lf 9150359763266782461976) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 1117015860944044084) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773452463) (lf 1103509463061299236) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10256524826167014998022) (lf 94563637493771) (lf 8560226106682844512324) (lf 10256524826167014998022)) (node (lf 12416606375) (lf 9371927857734559154200) (lf 12416606375) (lf 12416606375)) (node (lf 5839052823) (lf 1144019866924777536) (lf 5839052823) (lf 5839052823)) (node (lf 1153058410315284664) (lf 91270202834976) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506572181645) (lf 1116994971498381370) (lf 121506572181645) (lf 121506572181645)) (node (lf 140200686117023) (lf 1035913683047989276) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202833862863) (lf 1144026463994560588) (lf 140202833862863) (lf 140202833862863)) (node (lf 3375389) (lf 6272568601973985820684) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3539291) (lf 5903651740395191353366) (lf 2483200005)) (node (lf 55528894341157) (lf 1117012562409111563) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416071) (lf 1116994970222805044) (lf 5436416071) (lf 5436416071)) (node (lf 8121032805) (lf 16443277380) (lf 8121032805) (lf 8121032805))) (node (node (lf 1695919) (lf 837753097467133963) (lf 8560036937906308562980) (lf 1695919)) (node (lf 4228243499) (lf 7527109335172172431384) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 8043681238323460374586) (lf 7449731143) (lf 7449731143)) (node (lf 958547) (lf 936859781019861066) (lf 958547) (lf 958547))) (node (node (lf 101715631349909) (lf 1144008871808172043) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526425) (lf 9150359765465805717532) (lf 12953526425) (lf 12953526425)) (node (lf 8120868937) (lf 1144019866924908608) (lf 8120868937) (lf 8120868937)) (node (lf 1941693) (lf 122056797306916) (lf 1941693) (lf 1941693))) (node (node (lf 6375858207) (lf 105562176782400) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421873) (lf 918828887084269612) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025212113) (lf 139646433149012) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457321) (lf 8559982881516640485388) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1138699) (lf 3359079) (lf 8781541974282720559126) (lf 1138699)) (node (lf 1333122667527847972) (lf 136348502524004) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1663051) (lf 1008916274136809524) (lf 1663051) (lf 1663051)) (node (lf 16040960171) (lf 693635714730115092) (lf 16040960171) (lf 16040960171))) (node (node (lf 1204243) (lf 1116976279532273688) (lf 8781695104366632828964) (lf 1204243)) (node (lf 1450033) (lf 9150449835259330035736) (lf 1450033) (lf 1450033)) (node (lf 6510223437) (lf 1116994970223018042) (lf 6510223437) (lf 6510223437)) (node (lf 2007219) (lf 82473304375316) (lf 2007219) (lf 2007219))) (node (node (lf 120407194820755) (lf 119856096297012) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911276699) (lf 837755298235498524) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350219) (lf 1117002666804412488) (lf 122610379350219) (lf 122610379350219)) (node (lf 1153061708313116862) (lf 111062083518506) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 53330676293661) (lf 112155823800331) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933327044768) (lf 7379562415175108132908) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504007331) (lf 119853479051350) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 8191120057635816423436) (lf 3522869) (lf 3522869)))) (node (node (node (lf 112709673787525) (lf 3375481) (lf 8781415875692177211418) (lf 112709673787525)) (node (lf 26941055131685) (lf 702645110390882328) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162635) (lf 126450682986548) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315693613) (lf 1103512760522489876) (lf 7315693613) (lf 7315693613))) (node (node (lf 46731190509587) (lf 85767678558219) (lf 1071957878195994672) (lf 46731190509587)) (node (lf 105564995960976) (lf 83568655761432) (lf 105564995960976) (lf 105564995960976)) (node (lf 1008921229322158224) (lf 9372062984415078187066) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147495) (lf 96767089967126) (lf 8121147495) (lf 8121147495))) (node (node (lf 1279038238836817932) (lf 900822184887795723) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356244527) (lf 8486403079600620503068) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305037) (lf 1035937872303915080) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 108864402407486) (lf 3244301) (lf 3244301))) (node (node (lf 123708011454621) (lf 123151745449995) (lf 123708011454621) (lf 123708011454621)) (node (lf 46734412128323) (lf 9150503889449974857772) (lf 46734412128323) (lf 46734412128323)) (node (lf 108203214782563847118798918) (lf 1035947767908565082) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506497) (lf 8191246158425383026700) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335431) (lf 3342673) (lf 6493974571253223391252) (lf 1335431)) (node (lf 15235063971) (lf 126453166162006) (lf 15235063971) (lf 15235063971)) (node (lf 113812943986883) (lf 1116987273641754668) (lf 113812943986883) (lf 113812943986883)) (node (lf 9076870068535266164902) (lf 134705744666728) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187975) (lf 3506559) (lf 6493992592248802672672) (lf 1187975)) (node (lf 130303739076749) (lf 900803493190074392) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 139646433263668) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976881) (lf 101166881923120) (lf 7449976881) (lf 7449976881))) (node (node (lf 10256777031044682629126) (lf 981879282806915083) (lf 8781650087062056714310) (lf 10256777031044682629126)) (node (lf 16577454265) (lf 1035911484024848408) (lf 16577454265) (lf 16577454265)) (node (lf 5839167561) (lf 1035933474257289280) (lf 5839167561) (lf 5839167561)) (node (lf 1007707) (lf 108862389141536) (lf 1007707) (lf 1007707))) (node (node (lf 8117414157133615939724) (lf 918839882200645643) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 140200551866543) (lf 8486484144393913319452) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144037465621479630) (lf 9150593979034708475980) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3490077) (lf 8191029985643268849676) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 7010483406417541988374) (lf 13221601413)) (node (lf 94569074278532) (lf 123152013983751) (lf 94569074278532) (lf 94569074278532)) (node (lf 7047028805) (lf 105558753935412) (lf 7047028805) (lf 7047028805)) (node (lf 7047258185) (lf 14899126366) (lf 7047258185) (lf 7047258185))) (node (node (lf 3288473613) (lf 864774700667502616) (lf 828759099465662500) (lf 3288473613)) (node (lf 7449600047) (lf 8264979098121896673304) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 9150485882748046737466) (lf 14966989007) (lf 14966989007)) (node (lf 974931) (lf 81373255860236) (lf 974931) (lf 974931))) (node (node (lf 101165808427158) (lf 105562176487476) (lf 101165808427158) (lf 101165808427158)) (node (lf 136352328261784) (lf 900805692213329948) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510157849) (lf 918844280784126024) (lf 6510157849) (lf 6510157849)) (node (lf 69826438225983) (lf 96768163708966) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14966595743) (lf 1035933474257109003) (lf 14966595743) (lf 14966595743)) (node (lf 141300197744817) (lf 1008900880973856812) (lf 141300197744817) (lf 141300197744817)) (node (lf 123709890896033) (lf 1117012562409111636) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309867) (lf 8560027917512914272268) (lf 3309867) (lf 3309867)))) (node (node (node (lf 614411) (lf 3285391) (lf 7453205266386399789082) (lf 614411)) (node (lf 90067113590792198824411146) (lf 139646433263627) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175256455500754599946) (lf 112155823800372) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040681643) (lf 1103475377126588436) (lf 16040681643) (lf 16040681643))) (node (node (lf 3422740499) (lf 774704900767711243) (lf 8781650069469870669862) (lf 3422740499)) (node (lf 401453) (lf 900803494129762328) (lf 401453) (lf 401453)) (node (lf 101553310987325458780586000) (lf 1035930175722405946) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 91269397528596) (lf 1859795) (lf 1859795))) (node (node (lf 8043492070650799079562) (lf 6711312395) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295844221082) (lf 864776895999770652) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245066955) (lf 109957874368584) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249067201) (lf 108863462883376) (lf 17249067201) (lf 17249067201))) (node (node (lf 87046201075363972785569808) (lf 1008918473160097803) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 5033746499) (lf 8265006130714777223212) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304280644) (lf 1035951066443415638) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473723) (lf 7453277316283856453644) (lf 3473723) (lf 3473723)))) (node (node (node (lf 95118293049477) (lf 3473785) (lf 8191147086930162090010) (lf 95118293049477)) (node (lf 11068262641749675245580) (lf 8486204919017992585240) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12249124497688531386380) (lf 123151745466420) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906480301) (lf 765696607303057434) (lf 15906480301) (lf 15906480301))) (node (node (lf 46732801155093) (lf 85768618082315) (lf 909831590682116158) (lf 46732801155093)) (node (lf 3557187619) (lf 1116976278525345816) (lf 3557187619) (lf 3557187619)) (node (lf 6107603027) (lf 8265042170506912530496) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 108861718052886) (lf 7986798679) (lf 7986798679))) (node (node (lf 103914654638235) (lf 102263910203450) (lf 103914654638235) (lf 103914654638235)) (node (lf 69823350956063) (lf 918820092602056732) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690034775) (lf 9372062992111659581512) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260687) (lf 127556503011396) (lf 3260687) (lf 3260687))) (node (node (lf 123708011454609) (lf 9328951380) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042086981) (lf 1008900880974118956) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608643239) (lf 9371981937213971415130) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162439) (lf 8191264172823892541452) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p36784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48d638f92348e8b1c743a251ad80ca46b28d2c6f123491c6e378871aa2e71bc48b9516b81a245aa238c06708e1023e030808e81170184045424d80a60932139c06504e5451e03291468e271bc4389442780aa109a044c0610111021e0308086811b0184046412580a2049238ac6f10e291c6637887188e2f1bc438b512f80c644ba0afc06302bd0576031815c82c7018c0b1442980aa10a2215c055085546161f59184a4e71d7439d51778bb200ba3e3c7d3033721ac3e3419983361ce40cc47938cfe1262216c5bd22ed052602d814884c70154216414982921e4c1315225837e169a3c9d2250f2549c606884f28fd720fc3f543d78e561ce41e843cf87ae1cb41e7480f8fda203a937c059017e09f4019806ca4db0aa4935c0cb05ed49a60158410a4cf018c0e2925ca4cb06ec05c5263843208f2930c0a1014a16a208bc04d022d497e06984bd01714976069925b897e02e28fdd1fb00e1496605c80230249495e43787fb0ff20ed292ac1350669202e442880aa3e7019416080b88137026c8f98118a4a7032c928c053058602e2927c0a5016e0bca926c0a505ed1e0e3c1809aa497028405982f28fd30d0c8a4477f81361dfc42f87e907091de63bc809a8f230d141c247898b6228420a3c0b305ed045e06e81ad00ba0d140a381170f121e42924c2c506591efe41f87bea48f014409281c70659491602881c90249490e07e80fb18551e560d7805b0f29490611e923f84360a9a404c7ed10111e561c181470fd620fc3ca51fba3f6026a91ec03d052a48ee10d8238a2bf026c26f915f0ef148e606582eea46f0ee419a411781ba045a12fc34504bd48d6280857f0a9948ce2bf8e06a463070c917c2c5074d488e0599222a42b1ba490a522d81c6068a915c2dd076948a61bd83aca44f22643edc88b0fb51e9e3c487a6a44b217c3de522381420bda910c0cf05ed109602a84bd07c6109290fc041021d48760fe85cca43721ec3f952198e1e485e3928879111622223dbc86b0f6d485637a870ea4272264417c88b105d484622384f2a41f0b941d6487b90fa21ea3c0c781013520864458820a3a31bbc17e830e8fb347443ec520d83ee0f523a2c6fd0b061d12905c2fd061948263139144912b225c44a91dea40f130405c47bb8dde0bf4903477b84c2026c3bd87baa40f0c348e3834aa40b225c3ec52038dde0c348ee870e8eeb22143ba51498d9e1c948a48870a4031dc43a251ffa262212a3d7c6cf0f5e212a8fec8850f7547ee3bc88830ee51df63be809a90eb026c20c877d100721d440151f981ba47c28fbc06723eb12ec05c51f1a3e2026a3c4c8750f1147ce3c488750ef947c63bf9191022d47be11a8ddc8fff220c3ff477b910a1dea3d1c7a303b9058603181608f171e2c42f87ac8f0b1e9444287848f5f225c43847698ed21eba120c7af01361da43c0423b8476005c120416580c603a40b248698d5e1dbe3b78868a3db01541f18428a3d700640168238a3d31d0c3b8c8950ee2221e4438724a3cf018c0b251358dea44d28f2c4c90b85478e05a83a6a38f471c3ec42238446089437251b186de15ec8d851e180f6128a8efc6f5239146ee8dd87d8a3bb21e43e7c88b0f9d1db643d876d0fe60eb28edc2d7075947660e583a723af02dc2d351cb8e4a16d48e58888a3ab1c14378876306721c5a8e9c21d005d47463b887eea39f07641d751cd85ca454a8e5c88b1085472638e87448fa31f441d7876d0fe5471e44b87cca38b0c3c8c3c725230e1f428e1c527181521ce43986ce904721f4411482d905a225c3cb51c18e021d4a8dfc835108e1f828dec897105946ee44b8876a37307dc2e651b78f3646d643e87d0a36715ec03d81f5033d46c60f9807b033d46be1b7873aa35b0b2c13951ab8cf646a62b984690931469e38e87410d5a13e644a889710c513be27780a509f146963ad8714a3470054015840aa2b70fac8ad51a18c4a18dc6d3471b8ec21c6a8cbd1971f1a10ec7c2519f86d20d8a8cec0a1014a16823f2c8830fc9466e3af919986da1cea8cbc441086e3e228cac0550849464e402919190be1e2a8c7c0ab016200ba8c6c66f23171bac2f391898e4a213c8c3c87d1119087610e821f0dc9461602a84c30849460e380859ea30304dc085517f80aa1c4c381842ca2fb133405c517b81ce14228bcc577093d45de25f9175837e16828b9c7030e3145c60158110a2df15dc251420b813e02b4103420584160284102516d8de21c0438b516b8b7a45a625f84f6a2cf0bdc8b2c0b3040d458e06782f4a2c3033c1e382f6a2bf220c40e515d858e1a628adc067098611c22e0c5c10b7e1cea8acc5bb0b6e1cea8aac06707ca45522d1c4bd00aa110c1f184268b3f168c05a859ea2af06fc2de84bf0b49455624284bb08e1454e39283ad1112222c3f851518af60dc439d514f8af61cea8a6c54b22971c944169149912e221a8a3c22104e54516374870f0bc2450e43c884d911621328a0c281227f1c943e3886b111d44f6040872d0e561ca427581f50946010c0d144b38e3e161c2a984b30e8144ee07380f1033944e627284ed017144de37486f50e3a187431086230d0244d63878743226721dc898c897112944be078815ea25b19cc17086b4a2571c7c2bf85010a9544a6338847ca24f449c293852b19fd449e67d853d1a35449617086730501) (ReplayFast.packedGroup 6 0x19f449652ef8e3e229441b87e31066066c41a92e1148e15dc33d92eda5e2016c02c805d25f61cec976892d050a0b8497789bea5db016c02e836925d94c4e45288330336016402e82df05094c3e1b4873aa61707d40f280b8a613016402e836f06e226fc983c92d25ef0b8414248a5a5c2291c98392ff146a0d4e2c98a010dda4c2c4f283530ad6159c36a86db0dbe1d543a881c305a64b8452388a500ae017c02c805d0d2202e497b86571fa6033496d85c8a5ef0dd433892e1148e19a439d835113221c8497b4353a61627943388a010dda4b845238593261e1d543a883750d02195432f835314c61bc439d930925ed4c460808176a613016c02e8721261239fa97bc05b00be016444687250f3e20643f1847f25ee134448085c9039a05d21a9c67106a6219432186ad1c3713442e1435386ea016c02e87db10260d3470d8e7f13220d4c39d530f8e0228742908a62a6174b84523859326164c362348566a61711a49708a470b26229402b856b0db61d540e1875105a61b5433d86910e7602e41a984eb258207d42e4530986a6264297fc05b00be4bfa983c05b00be15c497f8a34a60705dc4b1810114014b8697892e0a60348143cb52f584da1992978c66f14a14ba641a8550a5c34ba497a9303137e4bc44c8930100b2017497083690f3a24b44b1819b04620a1a978d2f10e42016c02e9306a607016c02e930313221c844b186ef26094c1e4b19305910e0bf4902834ea6074ba497a836726031cec3788a010a66298a97fd2dd14014bf6136835ca5f71b9c44652f780b601741b5834d13214bd697a92fb12014bd697a89bf00b6017c971879d0f2e1e8440b91bd25ee28d438f85510d6e1c9297ac70900b6017c97a8991071a1d542be92fd146a15cc2ac855713ca3a0c740888f25c94bf602d805f0e3e153c41a92f111194bee02d805f0aea15ec5008a3513ca4b7497292f9902e20ca97ac7210e12016c02f805d25ea0d341a783750d721d5443888870afa205c8de854f146a4bde972857313c94bd63f192f38e4a4bc63768a00a5df0d9c976c99112c64bae17e834ea5d319b497392e50cf62792972c05f00b24b92973ca5110361f2c336805900ba19f44968233050d4b9626b847ea5c7016c02c92dea5c3016c02c836b12024b7e0eb8174a5bb13fc2a852db80c2032405c52d9802a08e296bc57b23620dbc05c8061033d4b5639b873909314b4e2b9856ca5a300fc04452cf808208f292dc1bf01a2496a966c5d30cc54b2e2bc81a2a593400c2fa8ff4a58f0704074815ca58b19fc25052c38ac244ba2e5c5cb0e561712036c06d0eea0772038c0e3037205ec0ae4035818200d423d8070a58305740b080f10acd4afe01d810ea57b06f410452bb81a60bca8bbc5db22ed4ae62a385a087df12fc2d343ed837a08020a3c14704010f361f783ed0dc90f161e683c50e754ade25e8426a56b13fc2a552b383760492958c0d305ed4abe33d8668a55b1a443a852ab874e0dac95052a9858e0bba932c05124c94a9e06984f2a54b0ef41629220a547033c27952a186060d8a1c5c38b01714a7e16281cb24b945f60e5917ca53b1a6494dc5d30cd11e960ee806f0eeb1dd43d2529987d2103a947c4cd251d4a5e2648262a2fb0b4c8be5295899210aa949c5d30c394a462649194a51f1d3c93e528d8052043a945c2fd06914a267fa85ef20014a1e016823ca50b1fc41d652838b660772940c60304c50a7e14f829d0e7549fe1f191948f4f16bc28981dd0f4e04623d1c7790f4549f61698698a4f70f8c1315279803e08e293bc4cb07c6109a93ac3db08310a9633e82a285430a9439b82a0a4bf19bc409520185a61d2c1d351fb903a137a8bfc191010d45c633d873aa2db46242f251678cfa0a9a89ac66f22531c9444bc7f9075d0fa61f483e70dc9224e0d8877891231d6c8b647718ee21d02447c81911191f9e0708124866747f43f3432b86561b74199488b803245c2444c05923f5221638e920084bf017412f48838e3a44d243ec6f122fd21ce311919690d7033c8b3486180aa497a3ddc7210f75217e02082388aa71c7c2a9454f8e3e153a2a5c71f0a95178e37585e28bcb1bac2f2407180b201c2130c05d04c1106e027841a8833013c20c406d80b201b222ec05f08b9105e0278416883b013c20e4245809a091208fc04b023d046602581188237012c08d411d8096047222dc05f08b501be02c806e90bb135c89443118dde0c42187c6ef061d0c4e37783128a1b1bb4286430d8dde0c3222fc05f08bd1c3e374870e8e831c743a043498e420d222a8c71f0aa1153638f854c869f1c841a7434d8e420d321a5c72106951d0e38e87428e8f1c743a345e78dd6179a2efc6eb0bbd178637585e090b721f4439484f90fa216a3dac87d0f69211e43e884e9027222c44447fb9116204a3e1c88b0f851e6644587988ef3220c3bc47f98ff61fe23f1c7fb0fc51f5e3fd87d68f971fec3e547b98ff61ee23d0c7fb0f4121164238844906b211c41a4825908e209240cc84710311e7e423879e90af21ac42e481790d6205a428c86b10a11b3e44b86ce9083225c42b47ed8fda210240fc7ed103d20fe41f8860907b217c41e47a990be1ea23fec8850ff91c964498724911b2244392488991121c92438c88f0e491dae44687248d9f21c4367400f8ed6003a905c6ef2415)) (q (ReplayFast.packedGroup 6 0x4e1e3999386a8230c0ca07c36906bd50362ba81a2a8170f6c2198416a813132c21354078ba619aaa02c60926c1500e34694018ba6185a9ffc3e508e14ff63848752a7f715848f353f9810e022c8a7c36b229d4fde1f986e4a7eb027c04e83e5008600ba098c13102494fce2b1915aa7e30ad412253ef808610429f6c1ff09d617229f5c371033e4b2c07191e6943b0d9c50e53e9a7d24fac53e80ff17114fae07d810115f54fa65558b4b01fa31d29f3c05103fa04ea9f2c8a71186040445853e39292238407f88ee929303f407d8948a7c308cc118895ca4b3014492c53df80a6093401280b8a7bb21e442685dea7b720b40ba53d986ce1cea9ebc7070ea146663b29198a7ab1c14326871286231b2c18853d38af217229c7c70907264e3a906c7370e5248329e8c1bd25e14f3e43286b4a79b11a425048539032214a9e5c871102e120a9e4c72b0e52118c24f485d911e21729e3c3710cfe02141535269802a49a29e2c67704660b74144408f807e023a94dc06700ca4a6a9e1c3d127830b5c35753998dde4e629dfc84710cd4ef637793b6a7771c0c9dcc7630e294ede3b591b506194ed62be85b4a7670dd43a953b18466179a9d7c4d50d5945262e886eb22914eb603380630aea15aa9d5c4e70b994e7e0338061004e004c33d939ea75303d428653a780c2008c0098063021e06829d2c57b093d4e8e3408742a72b15c49ca53a18f9e47429cfc4a1093e139c207539d80c201949bf82a0a73721443e948c786de018403188c6a6674ccc3925399a30e482a9cbc8790f9e482a4b0c231046625829c9c6e927254e5603380630b2615aa80ac065202a4e540b5816d20394e5680a806100ca3e4c0b48fbaa727485c479c6430e1d231e2bc81f7033d22ce31d85e0915722ac47988b30202231a479c0fd01f62532455c8ab11ca03fc47948278fae209a9c8c0610046004c031810f03314e3e3af8754a163075c858538d90e21dbc356538b86da4e26030801300ca00949c3c23d055121a64348870a70b21c442885dea02b018403280631f4e416c0b79014a7070a9c9c0c0a9013a0bda9bfc013004a08f29bec8710ede1ac24f1c6710cde278a9bdc72110254de6338888ca6ef0bf48e253758b0215329b9c1ef07a54dc603080630af207c40cf536f81520274179536d8ede21c29b5c84d10261b0c2f0536985920884126536785864d829b2c03f01154d8e11382290dc94d8610c824ca6bf169c9aec0a109e94d6e06984f4a6b317d420e44b180be12c43bc53578b5e16cc7c553558df61d0a9a9c0cf26a306f405c534f8aee122c39d534d878e0bc29a5c0cf269306fc05c5347899610aa9a2c2c105e54d0e337892c912b225443b534189fe153299ed2f10172018c1b1533585c2454a994c6af26131dbc43f5213a4261532981c7f9106d4bc603282cb01714b9e33d8664a5c303bc8f3409b8096026a94fc045005d299e3ae87508bab175438586e494c7130c99a4a5186ea09741ae4a47874e0d5c95542f98196022a178c2f901460bc251ad1b50fe528761c3830306b928062bd8085034526fe321863b19390f664df83d893cb1a0c31886ae937f4a7c2e6492d8ba21782480c5d10d9d044e3b1873a821b044c00a810c86a70d4c3cf8059125a240402d930286a70d4c533871d14021bb4978888c925b24b44df866d14a21bac1a98a670e3a2232496c92d25c228d24dfca51143a298c337835314ce1bac4df8a470af21d84378871d0e7621c40cd9308937f294450086ed00be016c1a98a67125a28d497f91bd0e3a26463378886925b294433786eb143a298c2ba892d0de24b9c39d8763137e0d4c533871d00b601744f28991260f0dec979c7250fc60d324f2ca1d14c615d449686f125ce1cec528866f0dd61d8c4df835314ce1c7402c805d10e227940cd930693cb055450e8a630aea24b437892e70e761d8452389e500b6016402e934112c709b47d3492d80b601741b8836b125a258c4c882fd069e1f7c0cd8673261127962ba8a1d14c61bc41a98a6700b60174973873b0ec627944df81a1034605540e6899106f60d343ed87f105ca0ec2973d2e725e54c8e3768870a5e719b402f80590cf64ca452849e58aea2874531835314ce016c02e87610ec6291c4df92f3125a02144f2867125ca2044902933d02aa4c8a979ca1d14c61d8c4df835314ce1c7402c805d0ce60b8414287cb25e54d062ba8183267b0d4c02d805f00ba4cf4234867b0ada15ac83886df0cc60b3499fc4cd0d314cf61a98a670b561c7402d805f00b2279433884d708fe20644468e851d0212ec99dc0cd09e94ce63b19337867a1c5a99ac3eb084d4cce3d0817688271bbc438440988120064209533190e21dbc35a532f819a022a996c82511194cae38e8812a6532794500932787fe1202992c5850aa54c8e4c8932186f60d3298fc05900ba4bda98ec6710ed54c6e33892e4943b28042908a1c8fbb1f748da91d0a63309b48cf531783ee0f4a986c57326194c4e2ba9312a62b1e7c446531382aa15a297fc5810a9d4bee366834ea5df0b2c1d352ed89ae19c423f52e1906a4bfa452c6bd0bbd0d4e1a9875d148e287428e8a0086a74b8452388a5146a15c41a948a5a5da1c7c452883525c2291c2bb89e5140219c4376888ca5db4bbc4f288a5106619c438f88370fc6066c41a92ed2626) (q (ReplayFast.packedGroup 6 0x3d0477c8e33096a144421982af036a3dac248945509e6124c7668f1d08e6007400885c1031a042c4518049024e07f44d482e105d22224001809a8b7751540369357079216ea880c43b087e3de22ddc57d282a10bc058809f00aa014427985bb1c723d7c77f8513220116ee04f842f016213cc2be94150a2210cca2685bb1eba44068b887652201505639694670b8d4d5e1e4806d0afa10bc02a80511dc23ba47718e231dae14642198ee709224404058809f09ee1d9439d83c30b8d0f2621780b1015e027c02a83c925463ba471184331dce4ac424884f723320bca951c05528ae3ba21e4c06d07924a8c9ab8f8a9e4316bc790535787824f92951c7330e5a1cdc2be842f016202bc04f84f70b8e0f1495843c9885e02c404f805500a20f247c58f6d1df238cc2198f6b09ee12442e08f1ca267015443984371f190f26036913307924f92899c42f226651342dd51338afa10bc89985c727ca10bca0a9357285e10dc19e86512545517e28c8a0ea6af10bca0a934f8afa01540288f1f26ae3bfc2898a0ea54710ec7c651338e7602c405780ad013e04dc1e382090b864a8c33f82f4a1b30c4c776d39b0bcd1246058809f09213b46295851f1405045690a86f50d0a44cc3a0406da8be3bb42178055003e01b47c5946921b23e1421e8f79259e3cc408a876527ca24661278f5e822b015400f92cf1e6251040288eff1c723e140578049004200442e6813728ce1cec8b0840d1ebe11cc9a784970cfe031c1578f831da2129c019827d111222b408a8918a8d33e2c2178053003e10dc2198f4b1ef64b3c79a94690eca4f941278f62912b225490a5469a88238f401080110b9a519c39d867b0819519e09b801d002206340855441804200442bb840a9f1701547b2cf6d086e3dba036ceed28be3d9402a80510b7a01b47b68ef91e3b3c6c09f945a80db10bc058809f00da13ca767cf8908663dfa036d45f1dda3d94a20912300da16ee02a8e39086638da036d4170b7a16ec2db80af00aa01b4798867b22b23b3c7af83c125613b3e0298055049e3d1a036c42f015e027c0298051086610ec7a28efd1e3a3cbc7bf812d00da1cec33f82f328cd01b60288efd034e3cbc057809f003e1944a34816706e206541b7836b05ea09cc7678f5d017a3e2c019806ca8d3014c7a280af013e0074008810b067a0bdca33c24f1eb951963808712a8c73cc428b8ef2a24710bca264f8b84f209f47934f7d8d161d4a7b2c42f016202bc04f8055003e3dc47c39123086e10cc7c58f7d259e5194a3187290e5a1d9495889a909e63d9424982e105562462a32c0210022123e247840aa8c701547c384331efa10dc7c591231c8210bc05880ad013e171c09b88c90a86288419c8201031a1cec248c49109e551860aa830306bd50663849418a8bf51041aa8a490a6e27d2a1fc6c1061d436602a8053287e4362776ceed00aa3ba2a2cc51f1185515621794149ddb3bb42179455285e014476b945928b63b6aa2ec7690489516e0968517119151662de9457886e3baaa2aceed00a23b5ca2094551db610dc28b8eeb0b7a283aa2ac051039a04eaa29c70b0c415146402880323221df40028118a88316aca205423803a00442bd81109e9f508c7a7544f8ba2177a30fc7cf0625186e30f86d90c3551061aa9440a89b0084008840ea8971bd43a0544988d2198aa20c53d0a4a2882a10c67f010a128a8efc37b23bd3c164988967046e295a76cc7cf06193b0e11a920a82db05b476d8ebf1d8305ac76c416d9d823b0c0b68f049d8305bc0b48ec0a77308dc33b85e6a23b02b404f8127041244729d8c7d123a1469638091a4948f0daca1049fb8cee4ec245dc70506724ee21aad1d51176134402a8011003e0d54a17944908a627ec311823d28810d5638280af015a014c028833b0e2e04fc19583310eb6082c1d38355148d512645889590a52253a4fdca4113f6147450a5441846a027c05782f709a2015422683f528823a448c6544180aa014477994411e61511e3f8944585ca0ed2a21c93f046a26daa20c517220150fe02a8053287b10dc7a3543980a63d2a827d04f13aa147c507504f8a3a14c44e648bba09e0cec45d5431a68650b69cd830c917750b4a1888bb015e027c008801f11620bdc11e88d105ca08d47945431a85a50c4008801f047a014400e9439021e50ee76e812b1de550e6057809f00a20074008824f021e0bdca1bcef702563b82a18c011003e08f4a1994310a52256411a8a40a86b014c0288ef500a604ac76f543380a63c92a18c011003e08f4029894f142a08d4792542fa85e50c4507853f139950c6294852d13a950be46688c10a4a2322a16c339209d50ae466851d1185448e02a80511e02145c7c3510185ca26a2827d123220e1c1402a910100a2413c28b80af0e2e1d8c4d492b105ca43ca891c0b1015a448c3ad85a6a24702c405687170e02169a88fc12d1df1447678d8ee300a2437e0948ef88f1709143c5811ea1bb0074008810ea1b7447486e90db0bd6437a88ed123223a17b488f51238bde17d489154298d061d02a13c3ad284b1fe44505423849e3d9a500c371140150862ba81550339507e1298f28a7cb02bc04f82f6a7c74f8c9f2541d846208d4493541b8aea1ceaa0cc05300a20e741818334a82f004400f823ca82b02c404f84f6a827014c02883930655) (ReplayFast.packedGroup 6 0x1cdc394805f00b201742b1888f1d36392c7c9808d21da0324065835907a9206e3e5881a911f51a433681551d0643b497289f688ff0a0c377866d111e0a0c40a854f28d21cd4394866d00be0164972847f13ee13448dc8f938cda1ca439a828328d220542a7805900be120497289f708fe134490e867d08e604342e681ff011a3e4c9f483ff11e203ec462454fa8d21bbc336805f00b23e5433e854f0e4a21c43e58817263e1204a4094748a9f19b4a348f950a9e19f4a3c89f700be016438e871f28e21204a358a5f07fe2822a35c59328de51aaa38c81b102e1f2ca3d931f28e151e6972881b0f421f2c971931f11bd153e33e8f9528d21bbc336805f00b2153c98f947528f221c440b848129030ffc48b54798cda1c7c3908e7f123e0554a3c454f8afa51a4377866d00b6017c02c87c10f921f2c0cd91bd10321c94a41854f25ca120438e89f71cfe3a0c518946f87fe27ca741c59302aa266273fc05b00be017474186591cfd3e562be94690dde19b402d805f0cfa521c3e087c9033646f440c854f25ca26bc4fb859313961c74438481585063e5440a50ed9036205c3e59480902b51a439a87290cda017c02c90ed102a386c23f48158cfa1bbc394866d00be017440a881b102e21ec3e5948710e251ec98f946f0ea2195432b8e9aa90f016402e891128ff51dc4dc50ed8cfa51a423987290cda016402e89f709ae4b9440a881b102e21ec3e5947b21da51fc3a854858e3a1c7c51e50ed8cae017c02c805d0caa1a44876933b1fa551fea378285050e0b8411b89b89f2b0a0ca34866d1f2a27dc972881b102e1f2ca3f547b8dde21c438e947aa90319f4a4054838dde1c8443854818dde19b4438872128f151fe37787370e5219b4438871d0e4219f4a3c947b071a1d5c3aa865728fb1b741ae547b80b2017449b947714bd51e602c805d131a51dc486547385ae0f527cac28328d21cd439485c30b8e03440fb81fd1f2a51caa3bc237050d3e562398283021a19f40468f9301fe04044544f9380be016402e8f930cb23e52a3ac67d125151cea3487350e5219b402d805f00b2017433e891713fa08dc14387c90f3e206423f84d10b9207340fb817511e127dea34866d00be016402e867d1246290c11b82870f92206424083ff13ed51c62c9891ea8df1bcc383870106a624cc316870ea8db21ec387546ba8d6290aa34d4690cf62782a35c593146151a6a35867d28d151ae336805d00b208dc14387c5236a1f2c377830d0d8e1c92a34c67b1229519e181832c916708d44594283850619f416f890aa8b7206443642838cda19f433d82831216257c4a387c5046618ec423945b0bcd0a0e336805900ba0a0aa2dc3ff12950a0e33e890b12be08cc1415459871a1d4aa2bc39327f9515631582330cee24b2a26c84d0f6551060148015047945fe064917ea85f19bc2ef54238dc2187204cc099083950563718330a7f713340e5874f0b494fc610993f0a7cf1d743aa53dd808204429abc6ff0df21bf470a46418c7218bc3208e0ea69f31646a9810116e94a8e32286431af149e66e883ff1b4d460631286390c6e35f2899cd790c5a35da891d3bf0d5d413e07893fa8183030425688889f1703c42b291e69e4313142b185a49e3f19ec2ec84670cc52d2e5a58b29046a2cd25a5c23104662d2a78ecf1d1a1e14846974f1d8a3a149c68a4eff84da0a8a77ec1ef06de1d7c1e94ee9807e021a773c5230a5214bc6e34ed18cea177a47ac6f70ba24f7438748a3914627d429389ea914714cc2908a0e8793233428e88c880070f240018051085e10cca268efc90e715ec0d147ed8cde1ab2205c03108151e9633785e68b83158c0af448f8a121b92001c3c90a2e000c507853d0b8210bca17833b1441000e1e48433086e123c7bd80030256145c2e080f5085e02bca2087a514421d842e688c927ce26a417291611ec51e961e485170fd9123e001812b0792145c24788c928aa07c43d288f48fdb14dc4f547a58a2e253c08089ea891f04ac28b80f500a2123a2e2c6db0dc60cd22e0c0030b8204ac0288ef88b833e2c21780b1013e13dc2e083c9000603d402885bd027a3dc428888c88b83014477c83c9000603d409c945b1e3506460c8873a8b7719bc392458b8ae6127a248c01124f10f2600183c9092113c60b780bd00dd12464f580550a16448c7bc448f827623221e4c055085e0f247c2843d289a3de2205c16f0f490f26001805500a23bfc1e4840b1e3e04a407a813b28b1102e02a80511dfe16f42898f86879301540288eff0a26149429583551491082e2c587ed0f1d063e34185f680db0dac0af40218fae0c4a001c42f00420044001806d031e123c02a8f6d08663daa0c7c003085e0084008818f0aee15e4205801d0022044402a8ee908663b9a0c7c06d000610bc058809f00a213c42bd83c9285e063c09d833d04150f26001842f00da02c404f942309e1063e217904f1da227aa036c00300da15f47c592a30792063c9a7857d079210bc827851113d5063e056809f031e04dc10143c9803a00442e585792301000e03680031f164a8c24891330afa10bc21b8511079250bc50781371e41124602a88730afa01447c28eff1f1216b42898a0f0793170c2e28711026e28842a188c885d31c3c8ee830e80070f24036842f0162027c02a805300a24d5c2dd8f591eda)))) (q (q (ReplayFast.packedGroup 6 0x315c29b8c729183000c46054bd80c6006cad95465aa6a5194a5e95c0ab8f56ac1ae55c3aa6a5194ad78aff1dce36d2a9ad5c72a6a570aae3cdaf1b8e14ac6a855c581a24782ae1cd730a3e3782ae0cdb50a4a355aadfc525190956f62938c7cab7713142639528ab7356e4648857f190d56e62c1858118f956deadb8aa90a5e31faadbc5410a4e2a92adac36b2b420d7c0de819cab670d7c1b080652b5556c6031806506c145d62669174ab5f1504293853d15bd56b6ad6852f0a863572ad6cae30a562c12ad5c309061600baad4c06300c20682ad3c209033d471637791c4ab4b0e341e955a389b644b2ad0c19d03420324104559f8942567606684f6ab370b841d655998e3e454aacbc2cd0ea556563948752ab270d743c2c65d0dc90416082878503b956463af838d0ea947e602591f8ab1f07cc1ea558d86ea562ea138742aabb0e1c181955cab1308c41865587a6524852a47c0f5291d53de28094f6ab0b1bf43a1558382aa55faac0c1432aff0c0c1ce835eaafb0c0c1ce835caaf7204caa0c7f10769105634086ae831f10540c755298eb654a2a35c36728d61d7caa04ed9a28a21e43658ed8a85b1b04a1655798076021aabbc8352aeb19d4446479b8dde1e6c3d091b50e4a1b1c1875573a73624b2a79c58129e555c68da8310aadf175c372556d8a0237aaab5c5850b023782a59c6f70df237b2888c1d7296510ee220843f08764442ab4c6e106b9559e8c2861aaacb0c0c1cc835caac71bc418195618e0a1b92aafc52517f55576a338335066e0492aadc6ef102555662808bfa8edb1db4387555786060d92a95c2d72a5555562808db4aaa719dc40951e18af64782aa8c6ed102520fe41f8806aa971f5caa5554f839a172aaa6c5851bb9552e360830caa930974154554787fe4cb2aa2c0fd1561550e36886d30c2d55061c6947caa7f160c3a0553d908221da904c5d10dee48228edc37523b55396a728dc2aa774e6c18955398ff248aaa9bc51d1ac954d629085371ab954ce2b286e4aa6302cc100552186d60554a90552f946a0c4aa96c06902f154ae0e683b4aa531c043a855278902214c2f246278dee189a4fbc57506d627da9fbc3f127ed00860108724aa4b14842998ddcaa47034c17755218ad2547e36a873aaa3b0d9c181838706bd546e01e8088aa33149c5c1551783ae44a2a8ac5271b01544e25d85c2aa23148463f52df8a3a36521d8c7a10ff2075c1b4919f06ba050c1ba92df076201a416b82a6aa1f1b34286550d846a24b2313c6270e1d1b163ea87d7104a1c94362850caa1719d447a5509873a1c243aa53cda79a143244bc89711414a860af92a0a8fb51f43aa55078a422e4aa82c3032a070e6c1ae550186ba070c0af54ffa3121782a7ec4bb09ed53ee3818620a9f3075c0e88b18a9ef16142a554f58dfa16144425479a8f22d92a79c5831bad044e1b68112a9e31d6ca34499d80062672a77c2cb29db070c1d352eb82864baaa75c02b0032043aa74c02923cd13a627480b8a9cf1bc43b0873aa9cb149c6d841e183c202e2a71c0f502860682a70c14d033d537e3ae93d6a38f471c94554dd8e424dde3779376a3770dec90a91bb251547768e891dd2429536e3838620a9b318b4a148e719ce2226aa6bc32f29ab0704074815ea9a7034427b546b871a51aaa68c6370d5d523638e948ca87f204c3b58879236a50fc38754cf83ae05e2a66c5d10c4a19bc9c254cb82020c4a996d32d0a19532643286aca8531beca1454c7a1da1abca62c24f0bf1530e3818616a98346d418946a98d521a7c81a54bf820203fc54154578a6a515aa5ec5270a7a3532a5dc61f10f151bea37851f18fd52e62c28ddea96f040407f8a72a96b28d41da54b3876a486c38754b1a36a20c2a57c019047952b6368873aa95706e41ea54a985da0aaaa35c75f28d5044e3788112a94f02cc10454a5a5d6471c90545f7882a17daa51c37b19e1528631086190c8e4652a4fc4e70b85240637f8900a93b191c30c549b808a128aa4cc4e9292f101c2514e7190f64852733ce711cce1cfc73b54958dd21bb463c54938d064d52a48c1b90171523e1168312a91b204c43c9214a91703fc0808a7aa9130dec3dd548785ca4cc2a40c5330a3a2882a3dc2c105ed51e60e98ad4a8eb075c0b954718a3a33eaa37c5310a3a314aa35c65f0ead51a63808754a8cb14c4299851d1ac5515e298851d15bd50c62938af6a84306e410353eba44e1d0a9e6c6cd061d4c163909304a6671bb40809332a73f14cc28e8c84a70f14c42998c5ca6bf1894a1853598af24faa9a9c04508211e9e0d587a691eb189c47a440b817a102a9a1c72f270d063e37d818ea64b12fc9af4791856e1e42459c66f11653bfe33e8efea63f15cc9e652e5896e4d62961c2c526a53c86280932484bf0adc12f48838dd2220a725c5751c9517060e28f2089e307142e04031806213c28e0c57b284146e61639160a28f15dc9cf4131837604c2876c6252685413e3af94569f2b07148274f938eb65192799c1c525853a6e3ad91c09d070b248a34e7f8d921542725c1550ad527de0aa85690dc60d8a447c05b00ba4baa40dc4cd102b0b3405c454f9e66093c7b0447f850651a4336805f00b2017433e847f0e3e153c48f8a3113e608dc1ff8287103612022a7c283102a11fc73f87210e3a19f42a7946908e6) (ReplayFast.packedGroup 6 0x228c501851d149159f630996a4a93f15dca4f4791835e1e42ad2c75f2b494b1604292c4aca315dcb2856658aea599277fc3691dfd4c7e33d931ea8a315d4b3e4ce78e3a339a098c0e102614ee63828761277147c602591f0893b012ca28449b893a1cd424d44038a16100aa5ad4b523a1554e3759552a6d71bac9b5570f85da0bac05c570d86ea483ab85c7070d2e1d4ab84c501028a1532b83c10123a15c162cc85c8ae07034490351b7a36e4742b80c3d1072f0b1c9a54395872e0e5405c520d8eba0e543a982c7241956961b395a4ac1f583cb5c54a980f252a2b7fc6651d061882b7ed6cd05e5569e03180612b4d5bee030806709415be603180670ad91f4617e837b0fa152f61b5806300ca029c05492ab29795bde0948ef6a6af1bd49ab46118c221b92965c36f03ee4b2ab7ac4ff0a195bce0e583a6ade31c2c30e56efa5de06f40e1819ea94f028ca5356ed8372479ab75c1a3033e038c90f56e9805e0544ad956e7864a1b9286fcf1b21be3b8ab72c2fd2da55b8e0e28198adc31c8461c4ce78e3e1c8467356df84ba4a2ab6ec06300ca0d8ab6dc72d03455b661bd959aa9d353a413955a7813a029cad356c380ce5b0ab6bc5a50b825b560e5835eada70dec1a556d187de15aab67c09d01520bbab3ec1532cf95b3616082c70cc95b2e1608272ad93070409256c785ba096ab62c1c323cd4b6601492d8ad870f9401750b38b5a42cab60c0d902310fc61f88470a48f491c1985663aad6376c2c18df48fa31f4418654958dde52529abd3572cc5036e15b80daad7f0b3c12656bd82fa060c0a040db868a036ab5dc4c9084d5ae61bd83aead6f053c2b456b58e165aa437256b38cf20a22ad7c231294934866908f2aab5b56bcad656b18ad61422b57cd1506f6335ab56c0ed0dc95aae05180a1074d5aa618296a8ad0b014c05796849a4334847ac56a9860e00bab53cf5f0a323bdab52c2d10499489e1bd91c9244e0d32b51c1c7074d34861278f409477293451d857f144d281e503851d144d33ee67d8d20ad4315f4738569f98f2529466b53eb810a4e92982c6e30659449e1bd93eb069934be37793049a0b449c6828d150a6234bab4ec53719692c3e1bd834896072c0c58785851609578ea2b95e2962f2c5cb4dc57f16195a66021810ead2f072419556958e0a5a3ab49c57929cd039607280e70dc95a4605280b504115a3e183832c83c307b40f0568d837a0e9ab3cd6791eb14b162bd92c4ad1715d42b3568986760cb29cbd39724295a1e1bd9492a8df51bc639568580a202b41d3832aad0719c4392568180f2067a9acd30b017201e49ac567fabfa1acab3ec5070ad1187e30f8864acf719c499854b38e1e4854a59567984a63d02b3bc2e510d159d61728c4a9ce339c4a25438b84da28721c4c389071559ce33e8579233159a61b8807905da0a9a690cd211a2933eeb3485212cd214ec5674ac99592148c67d56718a462baab37c2c70ea559b62648452acd3342c2978accaccf59a4b3385390a46358a690cd210a462b5ab35c5370a862bda6d6cdad0a6e14846ad4dad9b5a14ac6a756699b6a2bfc2968d56accf2ba428f8b0a9ddb3bb4186566582aa15b2b31c6fb1bd5598661182371941597e2e185cd0b2e4c2ab2ec23317ed4f4e2be93d2acb70e749fe56598df21db2a64c84d2991579eaf38886acaf50943a156558e061d84b29c6470e25484e37e85850a02484c3a056518ec24eaa99bc761266d593e1b583a1029a0d7ab26c3fd0c7e27eab25c3ff07fa350aaacc4ff2ab1555627f9554ab2f0e7cacb835cac9313ac27180b88f2b29441d640db81b61e529dbc6eb276d50b6a1685e0ac8f05541af56458a5e2c72b21c5270a662feab20c527177558fe385955cac7b0554a8e4f1d8f861fc268dcf1d1a3558ee29d85211609209e413850cac73579c3e65637ab1e02e2b1ac855109a1fe443283ad2be21abab19c6fd0a02161490991c8a8d31d6ca34960d0b4158c60408872ac5f211c876562d8c8e3e4ab15c2372c4958a60a1819cac4f4e6c4595625846a2f1ab11c3fd1b1958860978312ac3f0b9431d86ae960716042c18b02ac3b14746af53b986761c5a143c23727720a1c3e58854ac37188c0e69257a4ae1ad2b0cc2e1225a57f41d65617a77e1ad2b0ac2e1266a584e409841586ea219420a8e9aac230b3474d560f946a0c3ab06c75b1d361334a34528d802e4a32b05c4c50b4113a627084e8a76f08dc9db56098c5224b2b03c1552b69581626b9330ac070f3413154b1a9620c3ab00c2df0d6557fe26a847cabcb067495f819eabc7578c6a6852915b951bea378c569abb57946ae852315c5560e1b59582abfb1dbc3fa55fb8c463e4aafcc6810afa54a2afbc5b3225957d63838752abe7034410480b509e957c634083751d3557be3f8922aaa6b19cc31686832a6957b60ec9539aa721c92af5c2df0d5d57a61708868a6fb0b849be55e7a37a1532af2c51f0a722c12af1c5250a7e2bdaaf0c5832851577e1708bfcabbb0cec38c55db86360d72aecc2e10d5d575e014802d0a1157562be94f0aba731e49cf8c96aba302942d355cf90fe215c2fc55cdaa2231caae5c57d0ea957262908d8eab8307641da514ba2964d029bac4ff26e956fe363830caa6b0b7cac3428185be0a029c3d38718ba56fc64b5387aa6a4e1c29e8c50aa6b)) (q (ReplayFast.packedGroup 6 0x1cc4399872f03420a9c0a1825d04da5a7abdbc6f12f895eb6bdb97acaf8f1bc4be197c5867e38cabe1c1f71c515efe37897bf16155f0633785e710aa1f5cadf918caf7f5efc5525637ae1e58dabdfcb07046a5e8cbdec66f1db15eee90b8626af0319dcbc057b983ee171a3d7c7af0bbd5ede378853b01fe03f45a75799af325ecc29d8b8301f631baa46c48d08214f4622184471d652c5e33785d12709283e06782aa83db5e8c36986d10e4e1bc4373872f141e2c5c6d78de11bba07b4285866f291a23d46f18ddf0d161d4c3a886652ed24f42bd9c6f12f655e96bd28c80af6b19bc3388d90af6732143788db502022e62bd8cba50202371abd7c6f10a6a03fc64b57ad8de231e457f80fb17195eae5c680ff169d5ea63128dd0af4f19d49e557a582022e52bd1c6f10c8618ec6f357a18a762c1abcfc0cb03455e76398872709da5e6e0fd85ccaf332a9453c810115ed5e5e39886d501565be42d04b17972631fc0808dae96072c0c58b8b1caf2b1c2c19a57938cfa5e462e98664af1f08d49cb578da71e0e5c8275701871a5834a788e9b06ce1d7cb80559386b63cccac95701ae025692bc5c5d32f131a2c33257878e42454abc2c45725995e0e1c683d0a7670eb434093b2af0308dc76c577f8dca0c9c310577d84d2467abbdc68127195de634086acaeef1a2c30b5775846a3b62bb9c68b209d5dc638f876aaedf1a048274397899a0e5abb6c68b2a51585eb0b85e6aed711a47255769899a131496656d5838a5b52bb3c7070d1618627a7cf4f1e715d960168025003e005c1b595c6aec70864967410581b2069c08257618ae215e40af4bb197a208d45d8429185220bc2a99d53306c55d7e33e826d06c20d7437080ef09e219a2baec6ed0dde2a8a8d3c6250d061bec8d3570380ca0b34b81575b8a1629dabaccb250a463742982c6db26095d5e0d480c50f055d5612e8143068a0d8466b57538ebe0e543aa575187f63b42ba7c5c301a2171a3bac6430ee95d3611882331939290652086b48eeb18ec3188e0e83bf19cc9984031817a05bc018877503bd5d2e0968ef6ae9304b47794323849a0c8c11157478052042a08cc0dd02315d16072810aae870dbc0cf5741a6c609ca7c3c1c306b24b027c1cf870a923e0ab9fc4c527fd5cf62a3815eae774d8c8d657398e1a194281dc1a920755cde1ef84af08315cd6339866f17dd5cce0e2815cadef5bdc770573180ba016c7d3572f86e219f4b4956c98ec21732941c0c52505509ead081bb033934c607496c8974f130c1f5826296c3524c1729426959f2b3c0ec81d714f12b3e56781d316c12dae5d38d3115b2074c5b54ba7ae5e2e9c0e88b1cae5f07640eb8a82ae5b0b1c926915caa2711a4969542d8b22544c2b34ed99db21af4a164ed99db21c3ab95c045047d5ca62118616ae4f13142385723ae462a442998a8cae4b301460c8535152d5c8e2a0853b17fd4f0e341892d23fe21341ba886527855c860f38391079d5c7e2378566a3ff524c8ff90ecae3b184c228571b866e07bc1e757198dd25232b8ac0452d854cee243933aac0f1d8438955cb8cda198aa64c36b06be1b5c8fac67b229d0f160dc806301a247d20c9c203040215dc1e2419183260642a63c67f05e152060c1815ea81712d4a05542b80ca0b2405c511d895e0f7c20b504784e608a43314a1b89ae472a501d0470fe1273630d8a03119227342a08a20939b186ca6383c91406253c00189cd06aa1d6c2be87510d0216b47c986230c8e285450d85d10cde53244594a4d86ea572a501ca032855292611a935e94170ddc1d64a038a52186a4f5c5d325e90f26a63861b00a2282c1e4813d13d6280c29488d7140f29341aa4a0380a204f451088c90e2e1d8c88e49eb80a204f4293854111910f26451861b140e0f242c1851d06aa280a1e4c61b144227ac29a833b07912176338885c9417282c503ca070c35282e30d8a0b0b060d54b884a0b803a004408781110c3602c405685a7298e27ac50594810a66292419d857500a6014409f817b282a15a2a40d4810c35282e30d8a0b29030d54a4054c78e0a51ae45197111441517ea1296b8a8a715d4b03530982aa4bf61b5835ea0af115c33150478fb60d2a535c145246928eea35856686970bf41a54a0b8c3628ec2c185811415293646c8583119129265358583144129168c48ed094834c2438749f582523c8a4eac05300a21b8436c833093673d042fa8f6c930f1a0c82b495980aa014c02889218e165bc43708334919b0da497e461bae2a000c4ea89590c3601540288011003e0d543238a41047a18ec11a904728be434a30dc61b016202bc34c8a4512b229042e88235116621543eb920b2832261a30dc9b3000627544668a490c3629143188a4106aa15f4a948a4d0006275430d8a450df61a0c44e949306ea014c0288339065522762e8866f1132226c44e884d109e1dbca63461b80aa014c323861a919b26cca298a45119a413c52648cd8dee23cc43b913110f21f3c02980510d06524c1ba971312420cac19b8959119a474407f89f4924324844c383672e2f4bd41369568ae27190c16f86732b0d514e02a80530ba6514a97ac67d25e926ce02980551366186c00189d50c8e5c524d9c9b3013e02bc17b8a452e265c564518a48ae270b9402a805106aa15f4a948a4d0d0643eca2f904cae23) (q (ReplayFast.packedGroup 6 0x204a4cdc33b0655263e2188f7e8aaf12242ab973e9313103c016972a93070404a8791c492b70decbc3494d929a14842998a12929b27bc29389f88037190c00d48e982024712472c1d1111a1e7c0b948bf8af249ca45cc6f523d1008e2be938e8037271c00d80ab004e008c13148ab8e561cb4ad340238c4622ec38186232bba263c4c48997117e029c04e82090026008c087806100c6066445588e9129a22e417e895b11ca075c80a8347202522e64c1897f0a4622e2474c06100c606643908e571c8e396c0b588e8932f19b494d48bf935a22fc29189a6929b029c04e820900c2018c0098023021e066445591c512a6256c28e894c93271424ab1498f8036188c2c780ab004e1cb443e4989803602ac01389c7232a5954131497586ce5b724b7c67d2535259633f915092c346fc2a8494380ce0194a03493d8ce64cd2497c2fd2c1d24ae17b939c9077074407d901e90734a7433347918a02153238ac72103ae55ea2c7c3032db9116e03280630606467a199cec11db50bbe4cb82ef1d8a09dc76542ef84f209ec794425f8dba508a00dc06500c60bbc00d839d2aad006e17787150036163cbd785eb0bde1cf405480610026019401280630c464694126823d1e4a3cf47848ec71ea2084413d845b1e861e44199825e88b71cf418e874f1dea116c7a6458f8152004c032802500c6188c5298a65132622ec4e0824d047a259411a920b1e0e3c9c79287cf068a094c94242ef8e2a02a4053862305de163c5328a69132622ec1d389c106f602a40098025049a08f47a182511e59163e17787150036188c2f7862b0152029c0128a5b14c2263c45d83a713760dec1268f4285df1c5400d80a90026019401280630606467c11f82ef0bde18ac4958961049a3c92177c013004a01940318303233e08fc50e80a9013a294c4b2892f046e0934177941f1e49116e0318f09035a019c7a483df095e009c00985190a92163c41d88391006202c20b845b085e10d4239840d1e891c5638586232802188c7879293127a0c6c05580a900ce0194311929d0e521c544e3493d9e1e271c3818623127a1c54394929a927b018c03295570c4622ec053809d0026009419d823d2b6625bc4a1898f117224f44ba863f046a25e4b2a89890412076478a49438026009411e806500c60dec4dd8f83128525be0098025047a01940318a61133625bc7c1c2351f0556ce0098025047a3cb4054809d04aa0bdc7ad4f839e0e0d147934f7780ca018c7aac36706c13c3eafd89c78c76296a4cbcec91e4e09f47a949358e0e174cbbb401b8c465e94b678f6d00361cd494d401b80c63c3c0328f551c7202a404e8f832b661c1ca0087490e9e3ddc00d83450e6e265c9ec930f138e0bd449a82e11ebd56ce7c195b32df202ac05385a8ab671b6c36f86e30c3a0c6c0318f0f00ca3d547bb83652f853e0e0318f0f00ce3e0a00dc0631e1e01947aa801b004e004c7bb95b32f870d144cb56cf80c202a404e801300ca009431188bb047a3cc4b6797b385ee0a82b67d6cf04aa3d7abd7c62b14b53e0e2b58f8314715e960548013004a09347a38251047a3cc2a5dc63d046a52ec90a556f8e0e55babd1c02b0a0a4b4cb998566aeeb0da414782c506c6070c05c569f8c7a5dd2b1bc3712c6d595e23085910acd534613683691dfe0aa40658088a7a31d6c380857d0eaa0dd42d783b2a2870decb2b96b89d4319bca684e1f898e49f20f6c1ed18f130268a190ec83db0ffc63540f781ee1bc40f697cf18dd07b6bd18e1f0a161bc40f68de7046a1bc4be08de683db03dc604969f0a6607b270fc6f11d4236d270ec5e90c9503e6928861881ef3024b4f80f9026a387407b81f12f464f4428597a5046a463208dc2351b9903e607b8c092d3e07c409397a32f664f442858537020203e4bd28b71023608d470f918ca7a303dcb4f8c0903e25eccbd18ea19b625ebcbde4e17898a133433140f7a7a23024b4f81f103fa073409397a30de231bc6408c8518822d14285853701ee314c08d8e1f0cde0b94aa89540823738dc22284490dce385c71c8e3d1c4a12a408d878f10123a829e8cc092d3e04d47194ea1962e1072604d69f2f4603d40a0813b2f86142c60497cd0e4e1cc42e381c90b9a014436986d10de20cdc1908c81190a254c620853718a64eac9e8913918c20b94a858c832de2188422482c71d415f3e9cf8c7eaf9b5f0c60497cd0a6631fabe6c6f118123212be5cc9304662efabe4c66f05ca585a943c045250e103aa2dc2350462305a604d7c30a165e8c60491ef2f493026be1850b2f461bc460485331bce47be11a97c098131ccc07a8731034601a4b4f8141066e5f0c28597a30e4e3024be491ef0b9a134411a945aaf931ccc39881a323de1cc439386f12f961732604c7330e62068c03487270de230242e697c92f974eac24986511d655f2639887270b9a1344be0945b9b223474bda82e50d6a516c2414c098de237746f08ed90cee19d46048a011b1d5f1e14c823aaf8b1b2c18657c3af465ebc6378db10de25ef46da57bf8de21942bd7cdb1046a31babd6c23317715e666e19755846a31cab4fd7bf2d3e14ec2a0812f0de238cc19f97992f8636bab4fc12f01ea5eb4be397af2f6e38a43788c791b9a08d43998e331c560eec1e38e352d3e05f491e8e272eaa38bab4fc6f118f2373411a8e2b0476) (ReplayFast.packedGroup 6 0x1a7c1d658278cfe4c3ac12c6730ed5438e26090e2b0470e8c9fe58218c8e45cac0fc5932a510a063398280b03b5d3c27985c282e704040b9581b8812103c01f9178b03301ac89f8288afcb0b7cbf258178d164b34335867d1d05603e37586ed1aa55b6e33c8812acd719a433195e3859a1a626a6c6832db52b7e56f852b2cd52b7e56f852f0a76353256fcadd0a422b7a6d7d5e31aba354457c852d1b5d1dee02e877ab007010c2075643819e0822aafc7f1245108ae138822aaa7754ec4965483aa7643b28c6c2352a7622ca601c32f06620b3c1594bebb0061d52188d80f231a2fac28e8c0b23aa147431182f106222eea5f5d18d301e557c3118beb0c8e3004601866f0ba2590c60398190d023a6c1ba98170d6a16cc5dc88b310aa21443fc948307662f341c68bd8b033174433786af302f219442688b31771590e37d8683113a54fc5fd518dac86463290cc6e9243160561c698032b2159ee26b967aaa834cc440985b32a810c4611a8311302308ec748518db02a3012188c2350cde1bb4438876b231a21448da850b062222cac07d80f302214ccc0ac51d181d604e11a980aaf071d7c1b39782a76b1a0435293b50eb1604628e82e523aa2f6ac07c2e517b24754b218c04aabf14c4aaf580b8dde21c439288510fae602ac06c677046e21343e7980baf8a17829d1c5cf0d7a4e8c33258098392169a3a2c37b0e89601e7a8847096bf03ec07f8b5e9ddb0bf47764193819e064ac02c7070b2e1a543a858038ebe0f4c1e883970ea560060ae8163038a159abffc04329d6103abfec3cd23295d1e00b9746aa63028ca984a6194c25ff407e810115595ff657e80fb18ed0236064808caff700fc94c57f98eca4f629b9c33726e55fde25d8470a6bb02d49ae57f5833e00ec0ce57f3808200f40d057f18ed61b0c2ef57ef81c6057abf6c0e30372057abf5c0c92fd300ec0445133acc63832320c6412265512626a92569e9f16547a7539b8cf6512224ec6d109393c6611a939b06253c5e2ed96ac9e2b3c5478c824f1e2d5f9e1ac8f94afcb18ec339868322465152bf1c67d04da0da415457e189ae1ab2befc84d0f9e0c442f057dd8ce25c6279bc6ef22a527be79189ef1e2a3cdc2d88f3493df27bc1288f4d0b623d2a791cf8d1e4616c47c757db99162ef4a2a8c8cafb3547450e838701d24da419a57d78e0a1c62768c3ff1da145163619144afab1cac25157d383a203eca5a57d18df2375c37c97cd18f95f3e1b8819ca7374e6c2f157cd8cde5a7abd2c67f05420aac39c865f093d01b6036835ca693306426b8bf69fcb3b9cbd2853b0a8236ba7dfc067098a4d2213cc2791fca3efc13b8fd8af871ca439b83d0af4b3b9cbd28de0af5f139c8b757a59dce14d46da57998ce219bc6cc4dd99bb2160c6f9563b86ce0f4a58dd63b16362bfc28e8b0aaeef0714b05572b838a479a77cc30325c13b8e77c812b1dc558eea18963b15f150c62999430ae4b1b6c371832eae475a9433253178eca0dbc98b56e79a620cbab6dc66f0c4a174435693bf0bbd447e88f8f1a8f8f09fc3e3830ca78319f4bc982a30d024f02b67c1cb0b4d5ade33e826d0cd15ab623492aeab8b027cae280d12e2a127ab3cc72b0e5212642509557819a021a8a5c71f0dda452a9f5c67f27d5520637086d906594d466989556a1c70b4c9a850bd81c65202006c0c3001909ee1b783d484f309e4871827b219509e613e82792179460639596daa2674604899560f8d32131c33455b380c20dacad9534581960a3c9a255dd890e0232ad9c0812dd1569e23195458cf64b329b2c48d26c9543e19d8890a4eb149c2998d0a893b19fc8cc42b384460932006c2b30ef9002625481a7025a10dc28b849d0012003224ec12d086e069c28b849c886312a42189274a40f13cc2bb84f6a32719f415544b1835612c230ac0d3240d090602e824127e1183630686150dc9184608f91932239182e30586108f0b203c22f474d8e9a1e12a5fc30701da5b9a903c2c7240d127624e8416a817207c26f4f2b825a3caa41ec5d30cbe186220ec78f101210722c6c5112816163441e8804a947033c932478b894e0f7422e4007800a001c3c5548d81d65ab294fc3e9253d508e3ee834a86a30d441b891aca83f0dc403c81a2a80f566ca00ca352b11428e2d890a2a53b19dc33a8bf8a52714ec2a08dc2a50b528c69a50439a220dec6695041a08216b48214b4d86d22d328cfc3ab1c69454668a8b690202312a80ad7232e493e0e5098b009ea3128c023857b02192ca67a88f83165e03fc5944f8381f603f45dc4f51951a29bc0808a849e9f15d4b5b4f438af6126279ecaf101fe319a760ce371d8238ea796c4cb2cfa184c01682629e57069c28b811c81b303648f84f2783163c9601d81109d8300fc7604f0f80860442760c3e52919330607b811b8de2046c660851d0a4e31e2660c11b0de23304bcc411b8de2046cbcc8521046a381208dc6f10a3a149c08d4e578996098a723c5211abd33062908c9681374da49b382a8801b026c24e800d082d2e2e7b98f4104a23caa5a6d19f03860d72534c1e90b8d298653f8b8b01fe2d32529d6791ee5284ea5f954516a127be1288f1693833b8477782531dbd26ee7a789c11376270479449c794ee147c53c49c19e9e09541288f3e9377094c79249ad8e3a1c8466049a78cea))))) (q (q (q (ReplayFast.packedGroup 6 0x19d42e88a44827b26f44db88c3027a268c45149b7937a04f4299861b1346148446449a380a226da09ec9a3137a014451088d7027e04f40f89710936f26dc09f49bd80a200740088127021e3b8a4dbc1f10279268e0298051282a2754ab188912d092676826851721f525c60298d20927f1744ae743c9936e26744de85d10792272449f9443116621543eb920b283225c24cec99d1346270c1e4962d139126a602a8053130f174c34594da87930f2439e899d016202bc02a80511352268c4e19655319226f434c85110a26261a4d1c9a90a42268ac64c9a9133a59544de86310dfa60cc4db58c78ba218942ef43c98e7a0f22b40c1f32d0163161388362b1870c0c98c54cd8dd653321adc6e506b65d02c0ac367071a56c4c0a443988723e327c4c6630cd20b34ba0443988723e22c60d36928cd4cb6af883ac8d8b1b1418786c70d9a4cb29d7c671275d5f2ea2d97cab12719bcadcc1451a5d52460319490a54756e4c498c88883b18ec951411d8a2e107408e4fb180b2017c7d851f980b647e2c5fc6e5317b157c26283f0896316c425858bb9c0a379c28e8dccb1730514b1958b78c76368ac5ac05d00b2017c7e957a787fe5e9ac59c6712f0d43e61ed887496373f9458d4b818a2e144c87c4875809e12dc43a44039702168201cc03907b6100ab85c75d2e1562c637298ab8a0e62aac57c1f1315b15e4be758ab8a0a00bac54c6f92725629e33f97ae970316a43ae875296f72de45c0852116f5107625b841cb14b4ac405b8d72b14719c426b95fb0d69628639096132f0d627e2e681bf0b856276c2d966aa1c71d749f385c721c6170a58bc71f162d626eb5b84c725e9626601e823cb12f07ec06a505d8e3a1c8467b503f8cea34ba109c213056a098281dd03b1ece1a947c6503b8d421a8c7b150378cfa176c1358664834b06940d681a7036641720d2d037034a06bc81f5037a07640da8fdc36904da459a1b2c6ef02020082036c06d06c9206e032881a9127016c44944b1894e031425891fab12b028405a84f6b12732642c28c7eaa9b55347035891871a623e1b3835cac4b08ccb12588d990e148463d55ad9baa14d47064d7381a613da574d5ad1ae614a4574547586222ffa7e8c05d00b23f4298ad31528e9225e44b9492961756b45858d630a7e3782c45c49f1dd21262c44d8891b4619e460f58898cee19d45fb557398ba32fc6be82351d8618acab9588786e20da45ae8721169e2ea4c42c66f30ed620e11a863b1dd94ffe26393feb10319c4443587f8c521744ba84e1b8e12164c9f3447d8afa386c23e587d88d25512c3dc6930cc961e60a18a02b0ef18ecc0951498cde4522c3ac71f0e4230bac39c6eb0cde4deac38c25d069946fe8df92feb0df135c35a543f8dd250fac36c45730d71a2c966521b86f6486a501ca03075d61a62638470b0cf07348945865825e3b5e0968ed6b0c7018415053a185a60e9a8f2c7390e5a12f48f2521b875e486c90a4f838ce219bc6d24a1394263e0c5c780fb18f540c69d087f08d531aa4817869d206161863378671198d04f6008801d0279617ebe882e8b0bb19bcc0941bb8b8e04d40dd974e82e705140808172b0b71a3c9665243828a490ab1cc67111d1490eb1c91d0827b044409e4f0fa3463c3a538d24314e22a6aba7d74f0402171ac2cc0c904015eaec2c97ab01fa03ec63c585995fe2a040808aaeb0af0dec38e8887110a481436096d2b0ab0b9469e58538c6e3b62c28c6832fc1613e0eb96b8b09b1bb43778c3e98071b84601537782024ddac25ccc30a663312c0ed6a5066946de1bd8b6082e746dc0b94a71b03a2d5c07f8a70b03b040407d8ab8afdb0404bf658178cde2bc2c02c6610dc952261169488a85b50b4c0e580182d25ae2bf6c1d7125d5faec00856cafb303bc0b157d7acc63802aecc6732bb15e8e2e99816a1c70344871553f860e5f62a18c541286100260628008931f1bf4a9f44398872263a232c4652f455d7e1b4975eab1f0dbcac751a78cde469abc7c63d2f1d50b62b8942ca9530dbca54478b88ea1e2abdcc7652f7112762bb849caf2f0cecbeb52a981a64aa2b2bc5712cad494e0309252aecf174cbb35721814e5e5a99dc4bb267550ae029942aa97b0cdcb9053578e7a4d5a013c02729794fb62bb93eca93f1d84a4f57318eba6012b74c18b2fd55b5e0bd97ecad830164b98416583820592b33c4c52dad549e1b596e8a6fb19cc9be46c58dda1b12a90c6752a4d528638194a0850f19dc14354778cee51daa5ec0132979515e56f9666a75715dc9d54d5da8ae3572a4cc5752a414fb63b293ec80ef01dca4c420b84165b02212d185084a127a40ac6630cd2132c40a58498dd21bbc64757778ac65dda8e9c04123a504660d68118b08f079c1e75845809606cc3c043bf83864bc21dbc3b7077e1cea3d3c12d0f4d505636d94149ef33de421b84331ef53de67bc843d1f09610e3bd834eb0830b5c26886b4b07f19fc8a7583d85ca55eac1dc68327192fae3af8beab073115493d8452a777191c9dd537386de4dcabf0c6712fc113e6a14868309f21acac1bc6232c0d60d619c9700b0671a0c44e9428a89319c4a2454258dfa0dec9149425239160c69dc812487b31d942bc836f07b24c5ac17c57724e560b60a295e6a6534ca4387562981ea58a2c15c68311055ee62bc97b8b053) (ReplayFast.packedGroup 6 0x35b41ce84a8916b1c7c3458d6b0d0218b446044a98e3e1a2c6b58631116a1c7c34986811192359c4588cfd0c22236405081bf038a12a413688d717da0bd4b2782e11d12075c5b944a98e3e18441b0836b09522dcc0eb88d491b32324a3448d78606184245ac71f0d161a0445a94f1118235b2464c7090eba184446b88c90b2e4ab246bc39f0d261d4a46ad22b2bfa5762464c71f119235b438f93b911a3356c6a7852315c123263ae871f1192232e31b8d689193000c38f88b119fa274c30886bb0e1e22043fc88c10d021d443a981cb06ea02e41d682d705c22fb433e826d23f64bd4333807d0bb25c9a460c6bb0e3e22c467e872305ca4ca2458c0030c221aec391871f0ebe0d9c1c68f77116223242c985990b2e23046b687090ea61a0434586931ad602e4316932903fe51ca464c71f119223046b68d670a4e356a464c8b10c22166c46583391191232e001838d1eee6054bc195a50dba4d2c137989091930cdc5748b0a9183000c308838d1eee60d245ad4f10e3e35b43168d6a916318443af9508915b564436d85711475229e2c9938e8f0f1a2c9eb477f87263bf23bcc5930eba171a3b6ccb50a4232ca308c7210c2232cc65c876d0a6a2ad23b6c721135a1db4a878cbe8c231c843b68611197d1db63908cb30e42186e2908cb48c23000c38f8721196e15c44d6859312f21c04871981e89531c8438f8bed06d232da248c00313ee4c4c13498aa8793174c34586650e524f5a1ddd6ed03450cce0d4932914820afc25680c50efd0b663268f9284731c7c8a6421386b205820bdc0030cfa47ec13696b70cce1b845a68614827b033ca3d412581a64942085d48d024900462e9867d0cd63a0ca7d40038022475400140af8c4a4f0a056c6d70669027e3b281fd07a5015631b978080a711d42a54051849e38b200fcf1b1ee216c47b7401d8cfa1992008d46b000602bc04f8011003e02b40bd833700aa01441798239003a22b445882df04623ca200ec00302f602b419b805500a200749f18053003e004411c80af013e0bcc00181f7025e3c5200ec01f002208e4001801d021607dc087813d283a3b72085c01f002208e400e88dd021623841188edc80ab15e445389030a7623ba028c00302f60cdc02a805300a2505c33e91990dae1b4436990dd066a0dd41dd83b907263c544dd864b0426235c89b88d88427014471281291c4505ee001876502f6084c1b682d905c719f439d42d9934602b42bc82d9114d084e057809f00a6004400f82f3047234820bdc05300a21b5c3688330815b084c0018337015a234446b97cd116102b60bd8213282e25240088003066e00740b3810b013e02b417180890cfe388c8cc42e38022000c19b801d02ce042c056867d00060db4029805123320aac36b86d1246d02b6001836d02ce02b404f801d00221cd4bb0857701120aac75f83c70665084e001805300a2268c109822d28260cac1c382e311ae22d446c8643272e22c2171c9a302ce0b660088051003a042c771421382ce25c40298b8b0c46268c0018051003a0044a09832b077a0e1c08590df11ae22d445888d927c647720bdc49102f602bc04f82f312623c14109417b815e027c179817b27c2084e16f8f2882f72424be68926827b02bc04f82f300a60144008801f116208e409e96f71e2904f616f8908823f153c7a440b185ca3a82001c0af0c36505c910805300a2000c77b80499dea093c7794003815e1db430d80ad282e02c4910809f0402062c0bd8167027a0f2402a80530092000c79f8f471e123b1ca1982e305b2016c0d6926f0ee61de425489a90b7a50e2001c0af0eda186c05694170162488404f8201031605ec02a88c1049e3d7c786851701ba06b402a8f5f0006047c30887870f1e153c8fe880925ca3da432f82ef04263d4a460c0af0c36505c91083c905ca3ca2058c0b1015e0144a1a92211182093ca1d48c180a250da30dc0b100a2007c30d92cf30ca259a30dd3e50162014c02883559e2a5d2c0969749049e3bd209ec76d139902c64c5876d11960dd409e89c90162581a09ec3552baa186a058c76d027a23044c588cb06ea232446883c90c461c4432393e511aa19bc17285d1016223643a986810d5e219442688b31161232e3b689cd0eda23241e4805500a2232c9f282e52d4d2726382898a91971db446483c900aa01449f282e511962e0482548cb8eda0f24460898b2caa23545b088d905ca234433786eb0b265664465461b940e186a4e1c36b28c126f62a38470935301540298f4d096a3d1a4c5c76d067e04f24b3c0511de204ac76d49598e0a581a3b6c01f002204f411e876d067602bc04f805305ee253e32589ba8edb04f44ac833b0792253c52b864305ca1db437c8a14929f0f24172813d12b20cec1e4894f12ce08d41d687f112bb21343e797c51165253e02980af013e0bdc00f8011047a26ec31183c912b219bcb4f9659129d25661e482e500a61c2c02a805106ea5e5437086210d022564311813d0676262c4b3895d129e19bc4de498b80a6015402883752f2a007c008813d12b208f4057809f05ee188c18182fb06760f244d4898b046a0c3486290450fae145c4408a21242a289a4c5c98b06f629724dec6f9265126de1b880850cfe0aaa4cec75d2be9230e33782350ba258d42f040b1816202bc02a80510e7a1a0c34c899c9147)) (q (ReplayFast.packedGroup 6 0x5f0c1eb92d5093e00fc8bf474b866e570a344c3930aee1a241e797c3262e07fcc454689866e515a2f9c33327d6617459f42d985b20d461a88d5287e7066c428866f224a178412e85cf0cc90d466ab866f2d3e31421a4c67f010a0aa21a3c66f10e2214434442d985b236b46b642d992e219bc20e84ff301e00444b882d90cf60ccc38487250fc60d1c1f98d7d0ba661ac345866508ae097411c857d0eb20dd41a8834887e713fcc0783f31a061a2c2f98d0487e713fcc0783f30be60ccc4388851270e1a26a1f92190a1622922f9c0031e3e1c2433d875d0aee451c9fe875107460e942be96490472115cc0d849887e70ccc438876f0d020b9435743478bd20d1cab9435185fa31721a3c3332f750c9e034819885b31db465f401180220d1c16c87010de25db42e98f95038a4b843724011864e1b5436d86df0dc60d1c3ad835107e65db4345986b2f4600441e684c929410fce16c8347868e194449a976722b65e8a1a3c3330c821fa43208671068e27221a8c6db07e262f495643478e960ffc19994cd1afa14846b04327868e1cd41a883f30ba661ac8ad832687e70b641a8c3470e621cac39a83510e0e174c345986b0ea6456cbbf4351866619043f48641068e19c44e486490c821024199897107fe42441f983ff0c3605144e7835087e753346b5435196ee15e42778d7109ae445a1a3c34722b60d443ad95bb08e20fcc19393d488fb57a4afc8238864f1bc438086e50d1653ec1938e9a86a320fc1a3915b06a2194449a4351868e0ccc4b386410ce20ccc4d684ff0ce2115cc0783330e960ffc42e89cf1ae21d744468239103211f21a3c35108b20b641a345498d2254a21a3c35108b20ccc2a48641068e352c5f48d490ce6268a1a3c45908120ccc1a3896688b3174c345866a868f19c4c0783330c8219243a589ad0e7a0ccc27f83ff21d625e4848911508b2186c1a28347221e1d3c335911b0b9e176415c87af2d76444c2f986892e6d186e30d8cbe8a930ccc33e986b0cce19042a487e99a96351c6a486f70cde48622a4c33312ce19c432486410812603c1998549135a0ffc875897921221d3c88783450fd1152632083331af2268c6bb435184ba0d444e685490de21d6c3808e9b29e24d8c34986570cba15f4139873b0dca0dc417d89011a8632c46a38c4f31262db2480c33312ce19c4c07898b120226a427f83ff139e0cccc168cbc939f0ccca66490186662dc45b78b77310213f4480498b93162dd22a4c549107f352c69f85211a8115261a88549107e2736383868b2b2a61aa41fc671066619043a5883f135b355c6aa89a38dee486241fc3ff13451a2641f868893470ccca66918b17e208dc62d47e9962e32f23a5c9711aa5152612e8549135a152433e986b0666259c12e874a8a9319f4c3586490c82603c19985491a86352c6588d3f1a8e2db46a484ff0cde0dc437b85d113463a1c3f48eb0934749cc2998d448a9319f4c3583330a92259e6b48d4f1ad6592ca6645498cfa61ac4b386710c921904204980f134615224b3d88706e2259a4d1c67d30d60ccc4d189c99aae355437b83332431268e33e83ff1d6625e439d87490cc6173c8c48ed08a9319c43248641301e0ccc6a98d7916ea0dc42a487270da23ae4759875308ea5dea2a4d2730a6635ba1a8c25d06ea0d442a486f10e025cec33e986b134626b66a18cb11a8e624c62749a3b01e19c44d68d691346353a4d6c671301e262c4d189a9996656e462849a387fe0ccc44394cd240a32f49458c5a931719c465d95b918b115261a882cb06ea0974c078333134626b41398227131615244d4498baade1cbcc354549859609cc2ed82270c8219242a486630e5e262a2a4c74f0e9a3a1c75c85491d7926b6c07837513460ccc33e986b0e9626a66b48d4f1ad60ffca66474b8ce2603c3a589a92b7232ca4d4c671066613fc080954712e1268e1998d431962351c0a2866f25e513ce06684f286a30b2c1a8872f0cfa262e384974092f3446488a8549212125c66af85211af11d2e45a8c5c86a30b2c204835104e6411c113874f0d161d34378897086a30dd412e980f066609ac3a586f10eb61cec1a88b5316da2cfc945920531011d2e204874b0da6198c3a7868b12e319043248eb91d0e3af475985491ad2592c6a7474b84d60dd412e89710eba1d2c966833312f2350c6a58cb11a7e35246a38c4f09fe0bf437b914892f3603c19993870ce2221c902928b196632e42998cbe92e31cec1a8988712cf2dbc2908b70921309b4ab496b691bb19841b143338e3a0ccc484871d066635946ac88dd1afe4ee4b3848dd8e3a0ccc46e4949ad9a48e2498c92706b2544a493c67b08d25ab433385d3251d24266ba95371ab12386986976b0dbe238246ecd650a42356246bc4cd0b4d0cce19988d711ba1c043ad8717067636ba481c75b0e021c4cbb6864c91df2194aec48e18ae611a4b568f870ad5237619988d728c9236600198ab2e3e00ba46bc5710eba164c30886db261a50b23abc6570ead232e72594990cb227da464c6e51183000c8bb46118006164c9ca90e30c2122d6629852118a122c634589ea8c23164c53344a98ae645c2199c4a90c220ccc1ce8e9a86671c7c6b688b50d761c3c44087f90e3e22c467e89d1139e1c84391871d05ca0eb419983b4916b1c7cafd88cb1ad912a638f8611116a) (q (ReplayFast.packedGroup 6 0x4e8629585371b613be66988ef906694e5672b92970ea14c4e9b49312a70f01f424f5377959207fc1b683d4a6c703b419753598df231ba9a5c03d0082068a0f0c1e1034529a6534859717d54cf69b08334a35f15e43b291ae81cf039cb4c53178e6a1ca42e65313849a0b0c151530b85864aea979c0a3016e13d2978c70d28c94b963868b1aa5b714ccae452d798620dec62252d5a6d25c8a66cc72119b14b0e666852719a14b06a838b86a55b070c9d0529faa360a9a937c0a5016a081a936c709074a16643aa50eba1d65e846d85267a4ce36cc2978afca4cf14ec2908b08a4bb474cc45525b963214cc57d52518ae21cea91bd725056547f6aa68df0a08f411c33351f78dbe159a8f9c36f2819474e05095d0a31304ec18e8140a2ff0b5c8a4517d8ace1cc4372517788421424306449b880e020c24d5175874602e28b2c399073602e28a6c5a7038a15b28a4c2a331320a9a89cc583181544de24c97fb093d446e022844e961b446c6f185411619446e29396448817102c1445119ae6232c45345115a71e1334827511386060e1ca6b951c8eff0cdc3bf510f880a12626b1c679303129a63ae8a690fd2358a308c5710c2143ee1c3963aa1d714bc2908afa946b482c51a922897d71d745f550e38ce25dc286ec3df10e9424619b83d8a09b16643f4504b8eba15e440d8a690fd13efe2c8846d0acd3e1e69883349ea70924b7846978d2e1a5405c4d65872635927a6c71d23d10e461c880b89e930da4b8b4f09845a55221e2c38915c104a62bd83c4820b04a4082482789fe209c8e84e479c8e354a782c5770b993bf623786629de70dc4771c0850af6067a768c58111093ae63b281f704f53ace337971887b307dc46383d92f713ac6346868f01713a86346940309864b32480c90125993a1e153821d3131392ea6a83349b5b1bac9c24d7f8cee57b26bac38d06ce1c249c7904f2b262872534c59914d135c69ed85509ad70e4c82783370c2a0f3a6b2c709066e2ed26b1d79b017135860e8983c97d72fac3a84d5b85ca5f4a6abc4d72719355605191649a97029405a82009a8f19c43378d469a9305345644d458d4a3dd21ddc3bb0341350e3aa91750ea535068f397429a7f4cbc2e64d0586d60c0c1ce964f2c8e51a2681ca5d103533fe2bf91ca997f61048e04cbd845a03d45eb4cb7846e3bb265ac63b219532c61d1970a98b71c045f5952888fb11a423e4bd7940254ac4db434986e20d224a2d26d054500fe69894268023251401f8011071a3ddc19c8bd6915b22b4384951d271e54fc2cc815e928b5194008803f28ae07f419b95a4915b164c456481b8af22512001c0031035309e001949097e3000cc584bed800662aa5f5c00321c52fa600191d2902b000c40a4bd780065c021dfc003077d0f6600183d8976b000c5f54b8b80063efa5c0c0032b652dde00191f696e7000c94f4b7180065c5230ac0030c292dbe001977496db000cb1b4b5380065ad259fc0032f192c2e001975295d3000cb814ae18006571a564c0032e1d0e560018394872f000c1cb4ab58006549a0f0c00303c1299e00196c28713000c1c44a5d8006592252bc0032d512916001935889d3000c2744a3b800656aa513c00323e52886001934a942b000c9784a0780064cf24fbc0032585275600192da93a7000c98549d180064b5a4e7c00324b526b6001917c92cf000c933483f8006497205cc00301711fa60019138805f000c01743d18cee259a1a3d3d10b6900fe1e8803f107e00fc1a393b9159100fe01f83470fd2543c199866f135a14d4337833330ee315a3f4c03f0fd127360eb944493930b94c51403f807e0d1a4d6d877153d00fe01f866f301e3e4c32689ad06ea1a2c74d49ad866647324b8c36912e100fe9dc803e935307441da48cb8b26232a4d1c3ff15b5262ec3385c892f3230497a497184da55f21a3d80f068e25c24b3c23706c90d1e1a3866f06661484c3b8c5c868f0ccc1a3494580061d74b2f43479ac618dc1a38c5292034614310401180220f42452c1d101f64ec241fd47119fd1fa6b0e8d6e8e974b042b540118e9600443f485932a1e35723f4c9030e951ebe33f919a878b000c0428a0123824b141e281a08edb0eb412e82d7278d1d2ea3280110d1315c43848610822719fc089461b83e25b222f9c5d32dfd12c605980a105e652f21f9c67b2f1100fe57285231abd004600891d5007d004600883d19aa631441a8c66f066661da008c03f2bf600fc008980f06a212c41e88d6919fa31545f682370cde0cccaf488710d0219ec1f943d189fe0f44b9a85f306662f5c61d8237301517ceb9a83330e4a1f5c2f98ec3176917ce199961488fb19ecc3543d1ae6a0ccc6808bef18b211f4af4888708ae1a049028e9b06ea0f4494544b18de21d6c1998965096235a462a8b730cde4dda258c6f10eb625942f98473301e186c0a2866f09fe0ccc4388887305a1dbc8de92050afa4b74a9494f10d020dd49c686af06960d341568c3b128a12c4894461b8cde1bc44b2833330ee2cfa2f9cd0118b22dd42f9950f15c917ce0e8817287a3097433d866686a30ccc65d866f30ee309a16cc375127900fe1a8841d301e004416c89710c3600fc62a833330b900fe337875f066613fc438876f07264e3c827857d0d0260b411c938d0d5e115c26882d70be61a243a583d1079e) (ReplayFast.packedGroup 6 0x463c260988aa81f01e403f8efd9d623bf2725ce4b281d576e9b495da84171d9492841b5836a082a5e5c6730ce22f2a21cc439089e004295bc0a7013a02a405593df13750fce2e983f3256d470e3398add2c6e19bc8e157238cde3072495c8c1013a24aab8fc09d015224aab8ec6052e395c5e2748452a56f174c95b86e48a9f153c833571580ca018404e80a92f655c4652e968113aa3c1295bc3c9317a11627a3c3a522e910ee21d80109d9f4bcc958464f8c9e004476792b7087e004248cc9191e8d15062a08af09203174c48056fb85ca5beab87c4630171395e5d38e56ae173c7413f53298ce64ca272bce570ccd5c0e31d8c1eae0333b466b851d19c11a463498691017121d63188e0887c30f8443a56ff8c76373214cc03d05315bf63388d9cadf70b7c5f256f78ce219bc68356f18c7633c2b76cc05181e147460c56e38dd221a2b61c7e90b994b7e96f8d9ead6b11a42b995130ad61b7c3a4939a91470ffc45156b38e3e1c845e74ba5974a2e3428e8b98a6530b7c99456a989ce5fdab53cdc707fe367a3c3c7070cfa174c3c398bf30d558de3379636ad0b028c27b55e98ce657a255ec71f0e422af2b40ca5d22f159e627f8238a3cb1ca4b3c96fb23c958beb17876aacdb59b4c1c516d8dd645b2364d2851c2517964468871104a21442f286c90ba214346e856719bd6374428e8e08acc71c2419792450ea9597e0de8754acb309cc8d680b3016e1a4c2018758abf7199433385d908e105860b081c3038a1d5256dcae715b5123e1f4848e95d72bac1af529da53a57ea77ed53700ca230477e802e9a47348c2908d1696670764599564f8df21bdc6f2564b8d7a53fab24c5d10bf1591e266966aa8e751cc24c56458cde19cc5e852c3a58658ee290853319b558de3398c168eaf1d5c1ae561d8cf660ba599c1d116655856339866f17c157f633a8724abf7369433c8c209c031c7438f8e00abeb074446a55d59e9e02e2ae8c5d325ce3a0c30c55c581a65712ae7c76713a6067aae4c463099d3bbe041802e95bb19cc3378c1e93eb27d477749a395ba268c57251338bb644caae3d1d30e955716b6682f4a3cb4fdc017442ba3ca10aa533ca6722f156e6339866f152549761f7925ca9fb53f42505133918244cc0329536ab672fb42b4518f8146029434c51339182197432980a9231d1dc638e87709bb337648994dc18e3a1c7c6e055b187d6107cb3555ad8ce23642ad5c67b255e551c33155a589ce19ec8b755998ce219bc6d155958ec21c5aac9c671302d53fe37594feab231c7c3908ce4aae71c7c3908ce2a46748cc6fd51e98d0647a28c7c5d92a6e463c34c556f88ce4abaab4c4c50ccd553e2ec866aaa4f56b459352778e4233ca6ffc6730ce219bc5fa4dd99bb237fc2bf8deca26737647055101acc644ccbeb857f1bdd3b7e76f843e9eff49dc8cb4edfaa4e103a220c06b2d6510fe7bf843f08823dea767d1011d9d3b7676e824f1dbd3dfe7bf843d1f192bbe015840e95c73ac42f949f593ea3c0a56dcadb09ae2b8a575cd3106551e163c2878295cf136c26a8aee95172b945758ae72fca2a2a206c04508193d167a384331e895536b07866488d711ac3315549819e5bf2aa3c2cd04e554f6a9b915d2c1e17648c755378cca199c03388c0aa57010cba2543da87a3d2aa93c3e3232d549605180b3040510ee8ca8f78887310ec21c551b897e171aa8ccde71bf216147095515a52a4d1ca94551181a213d2a83d53d0e1d53e6c4f9858a9e753cc6884d919b2214846c354f38a423472a72c39d1c35536e181846514ad535eb72980123a1534633a9718a97b19cc90c53b586ea4ed2a5cc70f284f21e443d884d284d4e0e0328061270552662be954e8ef315c43bc54918d921432a46c721243151ee0328061055151c61fa9470916b373c2908de88a5722d429b852b18dd32ce659852b19993616a8a8d84a8f304fc637852718e54e869d08e46a8e72e9c2265471845a32faa35caf121c62c42a34c2e524512f7e0e98bde97b70b7c5ed54619402515e4db813d06912d7ea5b8b5f1599510e8e08a6727d52ece11a8233176532fe65f89b6a5af4b5c64c5417aa6227526acc0111ab14eb6a0b94f928f234b2248d3ad092150ee1b69680a8731bec8a2458d8d761632003c097000d084e0e18212a86b19bcc63461b8af2186a484c36912110f9e1f3917a88cb15cc2324d7b802235ea936c75d24d93ec602d8fb0a8670d64ac9542d8e4260b2a13c6eb2fe1507603d95c496df01845b7489d8c7622728a2c63b306516363919144800f025400344b5896a1632a0cc67d29a14e66390939895c356c4570541796ca29f40ec8ba2a5834b042999518a82b5054290853b1575505655c852f19994ece4e9819c95db0ff41fd8aec940f22043fc887f0ede0b849d995d88743173458d439f87420e7c50352cb83ee15e496580e32e85504e513835c85f31ca439682a285330a6417c540d8a021614c16521d8eca4872a01c76503fa4eaa9f2c1fd028104fe299951081c30504070813ea3fb53cc8fe53e382a200ba0e3c1c9038e1d529f0c45308aa108420853db82b24f6c2b586e32da94f6e0ac856ca7ab5b8c2d053d1aa4a53926eccdd90b0252e2949cdcf0a762c8a92dd29324b50f161b383c4a53f4a7c15153c3a4c217229d8c6f50e854b4e5f6815725a5)))) (q (q (ReplayFast.packedGroup 6 0xc4c2ee93cc9d3346747768e990cea190c2a086bd07fe30fc5a1839d0c8647e47598c7329ca2674638871f2ecd47e616b82e11dfe2ee274cc643233a3a62776d19d1dd947ce2e98b52a33b19d4b4f4eed8c8619d435e83ff18561c849ac92189d67075c26b92569d3319d4b8c8eb30d792ede33a83ff0d7918f631e8bb71d323bb287dc54722b53efe12e8b0e8d7b1ba4a5c86bd0d764e127aac71d0ed52cb6bc08b2c9aeb19bc6ba4ef9a5a211320c7c5d1031d2bb65788afb07f22b924d1caed13453a6633b8675176d386e08082e9a87e1aec36382e89aeb19c463343f38e0e0fca6abc75d2e0908ae2ed822a968b00545a2412986e204a26a0c5d92add331638f95e6962f1bac58b40af8cde02ba634c57927652fe604e937683c356a40f04bb58dda5e9a5b7c57b28392d1605392d2967f35d4a8e49318e42533246cc06311b1238649888e0835b06b48fc4a718cde620a456c16714e122560658b6e8a832254bb985408c9f4454463926d1489150644a904f115a0b1c88a86430a820dbc386864f0cfa2d1459f81e313aa01941544b458ebe0e4c9b993912ef62c6a327c895115a413c16383930c8615049c7870906de0bcc9b7924b01962ed43278b451a8246725a2c75f07264dcc384836f06065474aed8ef88c9f22541c986430a820dbc456904f058e0bcc06580d303e61d7c9b9938f0e1a15d48f9819f02a6192ca7596992cda193a456c895209e1a2c44a86430a820e4c3af958f209e09ec0f1870d0c964adc34845418a8219bcb4f8895209e15044568b45071619bc34086e90d162fe437b8c95186a33146344b458a8222549c7857d209e44541c988ad0ebe49b470d8d571eaa5a7c374987524321afc37c97d1185a50b45a24541912a413c34088ad06da3efc1c5854121f61aecb7182d7273a3a6287dc70f243221fc390876f19d25f846634541adfa278c3388d650a813efe9c7857d222a413c1c9875f24da386c6ab8f552ae61ba490c86bf0df25f4466e942d17293d564f1977a9aaf116c50e937700052fe633786e90e1e21e4ba9853318ca0ffca134b7f84da5d7ca3e48ad912a2dfc8278681115a37fc7aa969f1bfe2f54be58dff17aa1ba45fc82330d76355c5db4f55912a2dfc4568dff271e413c384870d06ce2874a8e94331eaa08d47df8e969eab3bb47aa48ad912a2dfc1c98e1b115a43ec6ff969ea1f737fcc3a8bd5046662a45dd4f55ac822efa776c23317a92fe690c8bd50e4208cc5d84b7f912a2dfc8278eed17f133163908d5697f337fc34086e91eaa331435d8bf910e24e643b797cb04625f845fa4cc58e1a1a046ff8f55198a3efe345864a998b37fca468cc49eab2f0461982df2f353bb61b3858f1d33359492d4bf997a20b7cb714b7f912a2dfc5fc4cc597a208c474c939297f337fc1c98e1b133a55ccbb34b7f912a22b61c688ad133b1a2c4ce4b3999a62ade2908cdc912b190c44a97cd17f1225644a8ab71c0e14cc6e74ab7912a2fe459c8f83156e33cc39082fd1b9e23a429091c5175603dcb394ab7912a43ec9494895956e22545fc8b7f29a23d542998cc496ff2254aad4ab796722dfc33e8eff2fc652a4030807f18360e24c4d86e11182054498c489597f23bb444a866f2c964a747aa921510f25e3c11a97bb156d22565bf921510f62ce4374867d2ce652a436a964b112a0bac7df971928d619c429d8d869f7f231c2bc8fbf2ba9592e8488b7ea53b485443c871d25393bb659c8b7f118e59cc36b86d31dd93316bc78cc4ac575adcc4d8470aab71bd438e92192dfa19c42998d8696ff2fe45bf838b16714a7633a955a96ff1c74c2e921510f21f3cb8c867116fe331cb838d86a1f71d940fe8d969eab5e3c6614bf997f26232776c67d29523bfcbf1989b16de306a759c3ff18f5365e19b90fa9a935b542d34bf98e1a26fc7598bf8983709b44848f551e92131c6a448959d720dd444a857d2f71301e33e826d25ea2d34758954c97f3190cbee8c6697ab1634b25921896735eccbef8643311a2ce4bc08bf8967362343218b392f02306a59ccb39253a6234b1586430eca5e043218c0707fe3bb45ea838726e614ec54c4b39a53a623459c8d8d0a42365a59cd62b0c865e046038b3907fe436608090d8afaf1b04beb8864afbf5ecc45a57d78f9e5622bd9c6432f65306e60d8533180d5eee07f97de9ab30ffc1fd8d58af6737fcb8c569da7d22ca4aa9887899670b4c1ea406380c6019c2b5493986de506a489ccb30a425a72487c939121e0dec48955ff86d655f27c3d19d000504861818f8706bd041e1b5830302a2041c090913b01e5546ea8d85cca0af4ebcaff868120ad287e37c86f7143d5a5e2d396cf2d2d5e8e3848369073a6304abe5767a4321be437b8c83172e5d9c6d9528fa51e5e86c5e8662af371c84b7151e3816e478abc6c9191e610926124833498071b7c601568f943a54749b4968e822304440a0568fa9aa0caa965d68f248a0caa6a0c1f70af24b2c6a05789866e0f3a45cc6e911715e0e3858303070e5474a3386e50c0a1594331577b8eca0e4c827911524da4ddc348554987261c245da43d7aa920f5abbac4490b855d9e080943eaea74dec615574b8ce261baba4c6710ce62edaba2cc7d028a2d123a5c469273615ccb5b966b099a02d43a557278e720aaaa36c6bb28d95c96234939b2cd6) (q (ReplayFast.packedGroup 6 0x184033849ea3fb190c5ea4ef19de247f46f448b98e3a22e2a72c66f2c5d1d2e2b9867b0e965c9270dd8151c364502a31d3190dc25ada9d1c2e514693efe3658fbf274550664508744a7b70734b5c48cb8eba232a8acc36b0aea19ec23494192ed64f6c36a86df22b253929d7c63907f64ebc9df85e693070ffc4c153478dd65b6a010c6ef00410a2e145823aa467180c9a350c586ae4b8277ad5d704393bc68fe92329db70b7c1728a8892334314a31824f1232145c77a4ed79dae04ac0978ef09daf3b5c76d58ab85ca0b7c5ec58a9879a4e52862d0c50a2e3bdac51c44d0b861324b015899959e2c12c49d4f11d361664348589184ce0aa25edc2e517b5493686284331eb93bee05b924c9dcb3b940958efab03f068cc0f81a09e07590c059922093832704781812b1dee094c77a4f0382563c0a577c01515dd623634188d4b1074fdc2385867ad22534ac32c2c51d35618e21b8f62a18b246486255958e0a565294ad295268e1d42c2ec4c10d31616e384839325964e3a464c643110503ce07988c8a45f4bbc91782a687b30f6458d58599c261b24c5c8cf08b4b13142d2413d855204f4155584181ea507ac1dd6bf2d4a3a6ac1ad3692d7e0d72c19c4cb1df160b62b98112b03f06e4b214cff8e3e33fac0dc6f130354d8e9b186e4a8d751ac8e0581b8eb62592c0cc55f0b415fae2b984692fd5605e0a189d0a6db19cc318868326d96056339936da6da57aa261c4c31029600e38e871f1bf5600610c92d4972707445c957fb8ce62ca2b73c3032dce0d7abf8d7f104995f865d597e1193d5fc6aeb82b2afc304046e757df8dda1bbc63a57dda9025b32a9ed6cd2a795eee33e846f297223626b5c7750c96432a0fed26d2a9207f439c8d6b24395ee63158e14af671bac4d357ad9ba204045d6568fad1e1c2c88957a99c1a37bc28e8dd4af4f30140808b36af3f08d4bd6579b869226dc1fa82c125624702bc9c57d28595d9e1b69548aecb08d41198bbca9fb53f4277566d82de0a2291bc7050de248dc1955663846608d4542566180520c14b3153498fce00fa8d0c14506951796375866f0ed6211c2f296610c4a50d40f69349046e5ad461245e58cde1bacb3685e52f520ffc8d0575f98322a5c0e98b36aea74d5c8e4570fa22a16849c757058dd6228ab7cc6fd0b0a1dc2b59c6eb0cde5acab71c36f03de507266cc71d19b15b5618188ccad6b1c74c1d56b38dfe1a0cb594425a30a109425056b38b061dc29a4c2332691588e6d583ff1ba935666ac9622ad434c349cd96ad2a26474c0e28002acdb1bac4388851125a51f465056698b3602e296dc67b261a11a4a5c4d85a5b63612aabc46923564c7cad580172aad59962319046a8fb1baca3e549989ce15dc33d84992b4a115c0348239293205e2b2bc67b08d246ac270966b0dbe544c98681c507dd458e75892e685eb0bd48b1979e853719fc14d8590ac9709ac46c564780ca0184153426984d25d92b20c1c50ac616a2b14c083080e629aaf3c44909415756bc986690d1a0fc2ad8c5772df2595c05c51e98e3a47a2ad4c06530c555c62bc81f10b9955be33d8467080a3d0aaadc40f300658c2a8fc7cf0fb64e1aa4dc57b0102526aa35c08506e215ec500946b033d525e2bd8081292d540e75895a6a9cb19ec8bc8663255e01ec00154cd82a20d8aa5cd6470cc552be233802ea91b02141b8867b0af6515c1a489b71402067c133826b2562038c17b93a527ea128a46bd48d11ad52a60a8953691af0daca0c86df11ad523633d857b06d65234a8f9418a91b0554b5a48d98aea514446c547d8ed655c4a7f546d884256c2a35c0e32d3150fe9d98be89837306c8fd54339e3e4b9c138802ea76b3ac49da541d821258c2a0cc4692cc94ed633d92e70cc609bcb8748d78af611a49cd976b27b6235a9d9c02d295d4e4eb348388a70f4744b14834aa5a34b4455a5385847615027fcc3f50bc53f267e485f51ff14dde3758677046e45021cfc67b06d209b4bf1808300fa35040308a3b15c2540c1cf869108c6199a9acc22d1d654b4e041840ea5a309c4570529d8ba619ec2b988e124ee11a4232985b2a8a5ab4135802f168a3ac42749386a527204c9b59875046e5aca132c265017149de0418407263d242634089ea91c311a4b5b89090dbe238292fc71d24b71bac92f51f998565e045e651f7a7364c3434096a09c371a0412e92e69b2309b41d8459185d216446c842e98b220ba49e84b399902149c64942e98b2247dc32186710c7a47e417486f90e1e486438f87211c361d743848b392ae63a645038c1296731644a728b3885d3190c1748c80a3f3190cb8c8b9517561be490c871f0e422e74a728b5a84570c2411542e985d204046d851f78a821644a79519d90f222043e787db0ff2535a8bad38d10864ed2776c71d24ed3a661818eb29c375c646e78e1b193d2de63ae8b7897e71d743848a6901462de693687090d221d449fe859722e92cb61ff850c8c7b1ba43f887f328da204a2c8c5911d3219bcb4f8c5f0a6631922c8ce990c862de418185911bfe2cb431e978105d204045f94b2d965a2d022c8d7e328324c644668eff112a00540e1815f2ec2626c2c8846d23ed2de6321866f0d7a2de477682e90202330c39092190df23602776cc5f0a4231825bccb4116f2142c1744eb3919a476c77f45dd8202) (ReplayFast.packedGroup 6 0x4754023864b06ce28741388303306a06041c384892ff201cc195833728625f2a039c367030207fc1c5823b0a824754023864b091245c43af867b143a09c418189752a3a0e1c074848f0db61b6419292db1a625a3c03996e3295d123ea8e81c101d2011c1b38a1d04e20c0cc1a955c891307fc23cc6431c850f2e11d82031d2d07fe023838b23aa08ec325877504063ce20fcc38706ce0c0c5754073870e0d9c50e82710606011cc1a833729024c144ba8d6503020e2ca5c966b0ace493cb8d968e808f28741378303071654741c3836723aa1c2c2e9804700e60cdc889809f26e60544b8d872705e6034c3728509091e0f34226946480e7060450e826f060625d41c5951d070e0d9c8ea81f900e607fc3978727259a52ac11d868d1d6215041e583d52b1e12221e5d3450503034c24f41ff87161c2c2e980730c8607e4023977303022874138830312ea54741c383670dca03c411d85410cf655148b897f90b3e048469896e70c0a0f2c0ff815f0142622cc4a8281080e1284abc89f516063e3a140c02f07d247920ffd5450cf603c40a681ff1d6200bc03d94eb10e507feb18808101ce1282039d1d52ee6011c0fc85d30e16060450e825d06060e2ca8e81ff0e521c9c3b286e500e6039c0868183094211e2039d51d0606174c38581ff0e4e1b943b291d52ee6011c7008a1d04ba0e2c1c380732d1e3ccc1e5823b292a2b7439287cb2202080c85082812ebd01cea8e83030ba61c2c39386e501e207e439492cd0eca060450e827112ea0d9c8ea814d1d6207cc0d18073019a00bc1e683e9089a570a0ffc0470ba61c2c0c08a1d06060e2ca8e838706ce4754a5581ff0c46107427886e527b203c432b963f22ee185a278d1d5071607fc4df84f1047638aa278c235319907fe1b383872a3a0e2ca5581f9008e174c385830323aa07fca6a97ef225e0cd4372872f2f564b343028e7283ff0e1c1c580472ee6060450e826f03fe3ae40fb82f301a64f0a0ffc367070e54741c594ab03f2174c181897503fe19ecaa293b52b1e01ec30a93a483ff5dcc8ea8047143a09741c5847883f3011cbb98181143a09bc12e830312ea0e2ca8e838706ce475432c865f03fe0bcc278873b29560f5405c96d7171608eca81854103f23ae423c44f1aa3a0c0c2e9870b0e4e1b9407893f7008e142223cce013112525480a820307af0b7c8a04203b19a5d3411a8bc483ff2874bb98659008e174c385818104e20c0c1c5951d070e0d9c05080a503fe1c9c37293f707e244bc5c081f322f621ca0ffca1d0cbe54741c3836723aa1cec11d820324c207fa101c0a506ce0544ac781f3268a034c0d194eb021e5a64c0341ff814a02840af97ef005611c49f681f90c8607e4586871d242a5a7473341f984765eac0fc4047aee6174c3858a1d04de0c0c4ba838b2a3a0e1c8ea963d02b6056402384690cbe13c4236856501721b9411d87270b220f5cbd5810d03f3397473396253199011e50e826f07160e1c023833703f21ca4be183d705e507e68ea804706ce0e1c19b809f0e160c0c2e9897508f254740ad81592aba1b5496697831d62184c0fc83cf0c2a114ca3240478e1654740ad815908f255741818975143a09c45f6963d1e661b540c0826f07160e1c1b391d5008e1d9458d40478ba6043439d91710cae08ec2ad808d03fe50ac101804708125dd4b9441ff83fe2c6a2adc3d505e60e8606983a088f354740ac870b0606174cb1e8181143a09bc4ba838b070e0d9c8ea85670dca1cbc393823b259a5da475883d7021a12241ea9345107e127c2c897ab1cba39ac7378ebf319a11e4b2e4489821a1cbc57489d5093e1644bd58e2287af07e46cb4181aa3a0c0c0c085590ab615741eb870b0ba645f21ebc73107160604b1e8b3f0ae20d9c39584a9070e1cd450e827106064754c1a8489066e365ca4083d68913192c3ba823b021a1644bd5902b1cea1794c6641818e560e1c1b3951d091206041ea838b0e6a1cc48d7924f23ea4d6c8ea815126e652ac18195c315161c2c2e986e507e24b34a9f86052ab954fe1c383670e565474a55963f0c26114a545d51d0e560e1c1b3818107aa493c8ea894f8c9660e2244c367070e54741c5872b29561cc439a8a1d04de0c0c4ba8b3f2d1e53540af97ef225e0cdc00a802b23e654fc36c894f078e0bcc92780d32cd6098c23884891ef2113476b8a8a929f0d9c1c3951d07161caca55815f0e620c0c4ba912f002a00ac8f98a1d04e260d496c91d5129d52ae92594aab19b5d3460f5301a6024c42af5c6732bd5632e34088c8aa971c94aa59218a38f471c8e858c98a3a314aa2fd45f0e89177641087cf0bba5542c63c22d0a81630618195db0241357e1ba96d498a70ccc6af988518a558ae9d9962ab17f08d49d158bd8cee18ecaf548efb01a23babebc6ef26f54ca633993292fae57aa528c93d14a24502c5cc23505021f163e291b5108e562436588b2b1630b94c584f319e6a10dc79842498dc61b6c12458b185be2f82c0ad73124da32c405c418d831a0dcabead73f22aa170aa93c7f90fae1f8ca6b52df86d209b495052c18e0a0cfa70ec58328492e969608ba4961b2c34a934b71a5be362a305c6e5043a03bc5b8432385a20c8c18b860a8eef1ddc4018e1d08615dae39497d4ae4b5f2c0ec8bb39766311c1188be0adb730041188c74ac5f))) (q (ReplayFast.packedGroup 6 0x15ec1b8808518760d222fcc6f72a0e17e20edc64303b51e3e33e86688f1b517440344a780fe0a9a195c57729cd083e4d98f74815f31cc6e1820f094e0cac19c93bb015d0cae1078d0f06560af631d82bc8ed31c74c4244a79aa218fc0d38d0f041e0af4195d8850e3a372215ec66f05ca6214b1a86c31165069e8ea820e815f27e41078339034e2ffcbb380af1b8509161bd88c8841f370c3378dc718e65a7c6e141db9192485444087f93051069e0ed8d0f008e069c66841db85c2076c0d38cd1075209d4178820f048a1c7438f8e9f1b9236e419d839d1d36560c57c86812bea2e1a122c67318e661dc6e1420f8c76370a0edcdc70c8631ccbc08dc2834f19cc639811d84624e6208ac66f046a61dc363935e815f37146e4866f0d061894bf28bff015e371c9049587049e0caa057c36d2eaa1d8c6e28339015d022e22291ec8073022c01c8e6b0f7219bc5ea408b97660b940458039046a02661198bba81171ee401c82f104763ca4290979e807308ec17898b11e5252543dc8e6b1ce6194401c82f13162192c045823b17660ed43f9887b242a1c3c35d80992f9639bcabd89970ce6446461040998a665b6a01cd8b105e200e4045c33f1eb100ee5498231155500e673986510c9662c473587b904760bc47948bb31eb207342f4803b02760c8418e8127039a10bc11d8ee11e7e3d6c10781a9057609143d587ad0f621ff43d4881f011600e47b185b325065f2c0b38e6f0b9617342c8857d0eba11ccbf0811509bd00e62178449088e3d7401c8f5e81173b840628f63089239d47ae403b813202ec06280bd03b63d8c76597cb0076139c0454099885e3d6409985e9023a069c77b8f691ebe181479585171e7e1e343c7820f0ed2202404c8244834f180c7b4411d885e3d6409981270bd23bdc0d3811d1ebe11147ae81a70096049c0e6842f0476111c30484231ec63cfc2d984ad057a5f2c25381ad1cde172c2e68f611e1a1d74b204e758a165b6a739ce6b05e262c47b34e6f8aee15e42c84e6b8c861ee63dc970305e25bec11d82030f723a4456e89bf292a1c948a093991c2a1fe43e587d704ba5bc449e922b05120c4c181837502de0d741b58e678c762ea23dcc2f104765bec1018e9115ba525439287b904b5397636395889c2b312cc428d34822f42d485c90c1022e4112707c3a30ea938263af82f3072a59ba583cdb1160e14d46ee4e018ebe51626fecf691f22095479d40f981460b1c07c4deba29a167a185c01506164c6404344a780be129c23a915e9bb312f49084dd1a8f2574a6d3d37f287d35f694b860308a9264637589909a731bc43ad91f499eb18944774ca18df656325b9c7f12db12c9638494f1066a2c349224367810a4c7c59284690cfe4e6c81b86670dbe1b8436986d904ce544c1b38b73232530ee0d0825d25d5308e369939a975b0dc490a921b06f621e444081cd0fb61fe477183ad05ae050cc3893c696a747443e6920505fa0dc41a489b704ba0b5c1a794b5028607347714b2582a6141ca894b0d8e0a5a222efc5e10bbe08b4bcd4a8bac4e0c32532c1bf2c85291e33e837105560a9403f964a92cf2fb45a9449184760bc48654403942a000c20143678af64fac4b3856681df03bcab0409f89222eb46e8809f06ce33d470796710cde3284bd6879b0d8a0fd41fe92791afa629c03481770286630a3bcc3750286504204fc491175a308c6e88ca12f5a027c1e88e0e813f027c69c8491175a1c7438f86c71c2a37f418787cf0fe2291c0e681d70ef23822523c09f245634e2465c155318512462488dd08b274fecb33866689231244704851d1bd512466508b0d06ce33d4248837506d6232c70a830306be050c2c98dfd0e3e1bbc44391bd2ada2a2c2a648cb86ce33d41b58a650eba37ac18187092b2e37442918b250a3e412c6be459386ea0d9c4e18cf48923027c69c86ef0af20d9c67a836b1bb237f40aa88cb127a308c61d8da70ce244a40e68a472fea03d424891c50d821bbc2be8593110a3852465c36719ea1c744658e149bb31c7c04f8d391876369c70786751b2f0b9479b4c3b8dde027c69c893d18462c3437791291e6e1c940e682d70fae2804a4789b695d71bbc3908671310244a43929205039a2baa59fc3750eaa1d4c2be868123960eac3584a0f8e561ca41b88079141e507a3b6cb3f01ea47443e687cf240a1fc43b6928a967f15ec0428371140206840e69878961b19bc7074b0386e20a9257ac37b010a2bd43f887cf0fb64744a71834a95eb5ae491481cd05ae3b8c4db814329111b1637686c495d71f5c9c34a8b8b0a37aa4fac67f09d2525ca21493f8eea36b241fc82529211b6e377876a86cf328439098851c1d027e6508e0f013e33d40fcc66f046a4e6204fcdeb013e0cdcbac409f943a4da41b3838703f2027cb384627a5363ac230bc7610b8615dc2e581cd23aa1c143899233091210247bc83331a8e60f41998c3b310a34022f2cf7f087d156e57a84d7163913c655586251559123e291851d1551122637597de871731141708bbe86571bdc49f8626864b151c2cf41ff95ba1dc20c0cda7285236aa039d4b90acd011e0ff864306ce011c0c0838b070e4754325823b0a8219ec0398e9721a245c4bfc83370ebe630432186db0db21bcc96d870f0b3e21e486a884d1bb243b4778407383fe0e2c11d85410cf6) (q (ReplayFast.packedGroup 6 0xe1e321921483b7076c6808e4723aa35e20edc1db18b235ec6b783872e6a351c4528cbb06f61db45ba81d7269e24ba452cd7b06062384b6a93191ad20dd40a1963318a50e1e6b7980f06660e1c181888d155a20d445281d716ea270c97e8d69028648d462948a5b01e0cccc1e4387997635ecc0787fc83b73164c078d7b0666076c4098aa3155e1fc49ed8cba83b719b4b9a8d4703b632ec1c38369065635e20edcd472e6a35ec1bd876d03b62dd46bc88a527722b92557cc59301e35ec199876b10261c948da87f10fc62a8c65d82fd06f6535cb6991d1127a2dd40a180f5315a2fba556c3750666365c62c4aa3870e35e49dc8ae518a6148c6a9488385ca39ca1c3cd7b06060ccc37a8643070e2a8c90c43879af6190c37a870f10ee44c4374833306ea0e1c44194931a021a046bb893d13d62fba551c8cd2e691bfe31a91d50dfd2a8619c976692c319c43b7881710a25d441fd85cf20ad1bfe20a8c650ce21bfc4fc8961192e1ba49bd8879154125864b086ff13f231142588c951546324cc3987f092c31bfc96b89f90e4210546328671188a02bc37691cc917305144b093208dff10542588c950ba63194338838b11620da497a96b704da626c64c86810dfe22e464b86f10e060c0cab1953307e12a9e8b296d4882b105431d8c92882b31145538c930cde51e464b82e5082a12c464a88b107152a9e64c86ff154e1a0462282e5241e1fd43b786af0cde324a553c4b1192a174c622838b13d600749cd89f904ba322455387db15571fc49074aa78e3a31141c5834d161e050c0a286b916920dc47718c93039a44d2258c4b1193231145b086ff87160dd4b6a92d6882b27e439080af0dda554420a9786896312c431ad479192d12c6a8784b087170e2c31a8c9519322efcbf28c9287171bfc622838b177e19cc31a8c952b9a325c318963528aa324a37fd5cd23aa325a31ad5cd192e1bfc31a8aa718ad18d637f8c930c720e2c31a4aa98b3e4a8c8644aa78c8e0e2c64982f12f9608ec65a46ffab9a325c19c95cd192e4eeca374635977e324cbe5825b0f662134b2680ae8bef1bfc31a85f69543190c550870e954b19ec8d480cd263d2a8e345970d1d352a8637c8c7e953f148c05745878cde5bf210bc71f0e4a1f8cc2b96d32642161c10b877a85eb1cb439582f48f8b1bbc339888c82df1f1433b823705c20a243779187062605bca9c4a9da2ca504a513cefb2446034c9588a272ac92a6e77d92a693f32a6c61880af01fe2afc4fc8ce8953733a46188a85a31a1b0cc4249f9a58633b461889f92f2e191c08a8cea93f302bc65c851f19b518fe31f89b3846a0b9412d895d0f65265e08080ae92b71a0c316958691473f24806485382fa505a308cb5f167913c626a987f07f6214c24142e988e60ba2247c48f155637245578611114613c2314d563073a0c0c2e280ed1649123e3148aab1b922abc558848f2caa2ab437d8683113a5f943a18a8523aa27e454e4629953e2aac6e48aaf15622a8c3148aa107fe13546a68aad0ce25d745548a9b0ffa475454e47fd85ca256a314c7fd1546123c4cb8ab1154a1bf4b2a949f155a15f45559145156118466e48aaf1366123c3148dc9155e2a742bb861105ca39d2308c71d0e3e2ac455387010c2139d66e48aaf0cde1bac739c72526621fe426883b5039a5b22735c66f0dd62b8638f88128ffb372455746298c52228c55646298dd618a454287fd0e02184455382330e3e53923fec7fd154118a655086290ffb2b8455746298c522a7c55089710ffa2a6a314ca9d0c522a8433a987f109a219426a82e50d6926ce19c904f13661d6c1c9985b2cc25a924d9c9b32c5a2a7a4d9c42f1365392e2bb982695c3542c1ff8aa29553392c54f8aab0c76011c54e82e50cea39acc3786af15521a04b2a8ae09cd71c74bd988649c972aac31d8047153a0b9433a83fb09aa585c116803b2fc63bfc33e85d31c135b349354dc9954a14845514dc7839a51126e2d5270e49370e08086c49adb2c546df85391ad936e61288ec69aa30c0c7254d0f8df6562a668c6790ed53306b128c210462327a639c2031d2500eeb31803a98770e24c474bff840643425f9c73b0dae0d725eac7330dae0d8a5ddc7330dc92eb67118cc11c552e1e75889ea95f315948974ae193d600e2036c39d060601b24fcc37506f65b5454d49b39546265e552851f153d228e55288a3153e147c55148a3acaa123e551848f1549201e59f893c8ffb1c148ea96072caa188c3388489100e1ff417298a112b6327a403c489187e311c624872111451ff639082e53142256c63d9705194512c60578aa90a4631fa0f7c66f0f5612c40f747ad86da4e246b241ef8f5619bc0f787ad13fe4e849e8857717e51eb633787ab03de4e849e885210aee28645f941ef83de19bc3d68d111b9e076c1ba96d520851eb63fe86430cde07bca7993a127a222d42909629242a32045ca919d0f591ff6321866f03de1eac3fe810929e622d42908bad0f5b1eb466e47fd940207c49e844b1a742500c9e841ef8ce619bc5e08c010f561c3433680390c86011c5e881ef166a040429b91c323ba500c6bd41ef808e2f4419b84b10c861dfc2bd836f03de308490a91dd10f203d4a8f81a306ea01ec1e7924f24a65f7417947f3a49e38223d6c26d1a820da4570837503b51eae33790ea8693) (ReplayFast.packedGroup 6 0x1d74164873331521dd4325834707ba0fd41f09033067e0f0c2e643e1af5629849f481ef11e90f762738438868f1ccc39b8371235e00e2164c2c9068d0e063ae85992cbe355a1a3c4e70aee1d742e18597129d0b26378961c850b0b9456a411faf1a24642a2882b0ffe447408f404983fe50dc095804883ff3b7477041d58c064a44a9441d3858e61920e7c4d705ca17dc0ec886f10da1fe44228346835b3c5448c989882d7093c797415d82ba29bc54481d7152105765998bdf1655037e392916d0fae5f1206cc0ff0d89035e1ff97c080d7482c4fc400b8b061bf439e871d0b5607fc239867109ae0a1434186850d0e073c601888526f6221c44691cb0a3a14a42928381105248143cf881903aa4c6c06b800b02860d0c0b581ad01be4bb427d850308ae01ac22f400b8b0607fc33884d70b561bf423982850d0a1a1c38e81cf110a472c2948381110e4814446881903aa4c6c39e86830a4a1e7c06b937b1052147460181670682002c976848302ee115c87c83dd01b2146c780845f09f64b1c035c80f0ade27c43c1400b8b0607fc33884d70b561bf423982850d0a1a1c38e81cf110a472c2948381110e4814446881903aa4c6c39e86830a4a1e7c06b8167068201ac0058f01258e3c4a06fc51b07c21b3a005d84523e21efc00580df04c20d3a06bc47302ce0d0499291d303a6169c26284c901ae05ac24190f91f09035e06b815d258e425486e909282bb416486e905481af145c8f8909301ae05720e9c473038a07240e9903d009603648f881770016037c035984283a7059c0b4816b035a4044bf48f9c839f07fc239867109ae0a1434386850b561cf4164859f264a151c29381d303aa073c2c585a7038a072474281ad1cf5162e26284c91d6e3ad402f804f07be1e12293c73d0b560b242cf854703fe11cc992867109ae0a1434286831d1e489426284c91d6e3ad41ef845f101a200c29284188593160c71f42858b061bf439e85ab131e1dc444f88450b6a38fc0b3932523a63aec26685a7038a3a140b4816b1cda5fa472641ff95722acc0b381ff0a4e0a14164858b157a4754699458b8cf61cf42d5857308d2595c3a584070dbe2d249868b4524ba60b428e8d1285930a1455c871d0e8a147444c925b1b950a1655181ff0a4e191c3818ab30cf64a6c2e9816706821c741648469253a61f4b568e832aae1a0412e861d0886263c389858b11321d8c03487c324b658545f098b105090b260ff85270c8e1c0c559868d0ba6160c39e871d0b56167c560814514d6484c41b91bd0d021f8c78f92e729420974164834f0d72221c389869d0d3e1a6c3b190fd25624482560c6470e0614a48b987130ec60cec568452783fe160c37e852715821bac3378c03110a0dec29291d519f92b0629281da957b1bac3378c030a3a36f2293c1ff0de22acc33d816706821cf42d5857308d2149c3a586df0dc21b6498691d322d244da293c4690ae61bc433d85d30d1a1c0cb5086e3226e13dcc4a95c683ff16aca328ab31572149c04f85d302ce160c37e873d0e3a16ac0ff859f157a226429491c915821bac3378c03310a323a560c37502ce0d046fc8b210d9205143858337210a3a9c0b197d926c52af6293871d105e496c5358df883ff19ec94d987d253a1a04a4a81fe95732acc29385e90d065784b598899105e29ac294851d1b9a0d046dd81670e7a16ac2b984690e962bec36f86d9261a544c6f5933923a6508426691d9208642c46884ab39572475455e8ab315722b043a28d090c8e5e5c2948aca95831c7444c88a124b61fe4c278d06957b1c742928c4f157762140ed4ab98a4e14746c54ab3ad6614746c34a9589ae19c4376932322a61dbc59f485390a605f46a54a8d8e06594a543cabb11662ae44fc48b3871a47541c68a952caa2b0c56085d1091e2acc5468ac7150e19bc34188b305ca448a54aca9506a12a3654689f915821a2455e8cb5b10a123a562c37105c52ae628e8ab8952b2aec28f8ab8951b2ae428e8aba950f2ae41c686450c620d445619655157614744fc48418dd2135cb0286bb14811b6e36088f28bef0b94ba5438da82a2b120c7c62528aa4efcaf54113831e15dc3788761304e19bc1a8811312ca18fc5598a730e420bf44748acc831f598c1a886392b72063c2f383fd1519063e0c78a952cc656e442a8847071a2a6438e86da871b1f5c9058a870ff226741ba838d241e2a220c7d66306a218e4adc87610ba25824425885510821f5c54785f72416063c3408a872cb62a6241fc23506263c6441f87d4993308d42474c978dde3cdc9cc872505ae08b43f196df05450d460ed8351091d325633a9812992711a46f5930c9913357c1d740538a0216148d39429113221344178053286931fe2478c3b80764e6209ec729027a4602429c1b910a525d64ba8c3a894f0dc42534c658cfa62423f6c6370fd92fe636c8bf8967b1d9459e4c59819a57722ebc5d71ea5315e8ac88d6968b00a45a24c4583864312346c68d2b4d30c633e940e914f1b7c947464f914e193a3abc7370ead300e38f940c962f189458b4bf98da6300a5f7c3172bb52efe33992f696eb1764a364b498ba644ca4c4c04513112cf60508bf8949b040427f814524862934a114ae58cfe00e255fc52318a52ac61bd8fbe955f19c4556c6e92a952a8e0eb945e914b1bbcc1282312981)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ec6d74053845a1bec02d805d0506014c2c1899f244e25ea406c07900fe015c0a68151170e25e470f96d480a7017c02c85d12a420ffc4f6805313e51bce601875b01de0a542e0872900f201fc04282750de202440498095012e015c02d89b513be293c2c38a430dd61bcc516821713f205345c3835300a62842379c9b500b60174a2881550aca2364a9b89f9043a1a04379912681df300c3ad8729010a015c02d805d07d603bc4da85d9949e161c52189f90e3a1bac98343eb80f201fc04288cb029a05441368eff170e20ac5a4953c81df015c601875b0b821ca403f808507d603bc3ad933b0e522dd41f2844c87d7300c3ad85c126761ca40be818306e22034016802b0bb211bc1f591e702ca32e432f88f5262619344f748f5a9861c4409d88f49973488c17c480d80ae300c3ad85c10e5201fc04280ef81de0be440688d91df611c2406c079010a203481b814f08da189c8ae40ef82fa062403f83710de209ac330802f227603ba601c1890de22b124bbc47f0e7505feb97817e8507285c4c089d913da0ffc498418d9f8e402c2fa8ff682ff09fc0bf4185add234fa0bfc47f031a25dcb2a85790ec25a4c1b5828302fe171c65c8185038a300c0749830997315e43b085c706d659542f68195265e005460181c93061300e09d8ed71806123a2f6c35300b6016402e8fa71f623a0c32f8fa51f7217d42f68faf088e3eda0bfc4e500ae15e4b4987610de2016c02c805d0b7a06440bf89d318b63ed47d38fb105960b0432f8fad1f523ee455cc73f126e0b844e54283ad260dac1a985790ec21bc402d805900ba5b242e1989f03ea06440bf8fa71f62000c7418fb91f4a17d45d38fae831b11fc141876112ee4eac0fa857909ce627c30d949f2caa0d4c378805b00b20174b49914f032205fc0c68c0322f23e9c75f84c50006285407f8e9b1f721a0c50442838ec21bc44a082831216453c55c497792ee2504141890b2d260dac55cc93b1972252a4bbc97715712d1602c805d177d25de9dc836b18062d1407f87dd0a7225da5a2c36b168932e639086ed189f016402e8bbf0ce644fa601c05900ba22f445788b717bf223c5eac7df03362efa5a2c05b00ba245cad7897c96672efc78e922a84ff475413f4ab988fe5a4a0bbc05b00b24c440bb80fd81fa123a13fc27f157224ca573d2dd105a4c4255cc05900ba25a45028a5915ce1f24a3b427f84fe241455c876500b201741b6867d140a2b9c3f08ac3132a09b4599925117aa39244b4815b1e4a040472f4b33920a016c02f8059146e4b7441b87a10aa52b9e13f890500b601643cf8553a62225a213fcab900ae016c02e827f0aa625a4b398a590da619bc5738d2f13292b9ec4d8acb8cfa09b49c945539266296402e98b912d109fe4b48ab91596265413f96730dae233213fcacb132a2ae475c82d703ee1d9402d805f00b20174499823104fe1f1c3e086cd05f646f4c479309058228dc95d93d30aa52b2e02e805b294a08d452c4ac7a5ba2812561c88f12d11f763ee888e9147016c02f92dd225627b22f7c35300b2017445185ef1f823f0c32f85eb1f95228e1a98ac300b201747ec865f114517be02c85ed0bde3fec32f8fd09587017c02c92891f89206640c9378958327ac1a94ab995724754511851d14092af630296a4957347545254ab388fe506a551c70d00712a46523826700f21674b344a8986e215d4523934b11b129be05b966494cf0154a3c439198f2148c642438f871e0e424f8c6731781253e24791d1150d05860b086fe8153019403380a9015620e247ad11f1eca0d42449c0d309de19fca7e487d9d0e0a8a436cf31287a093cc31978c909748fc155482b805a203633e85db04d62032414c02f14765df240ec735047a51ea406c66530d219a23ffd015265256da3dfc04508991e969f4823316511e16732873a8ec718c431d8b1e8ea30ffc3d246cf9f3e145c7fb46b9889a10ea34dc69b25211a7e76a8db91d891a76378870131511a6e26492970c8e21f230fc2350c5654ea2c5c48f238e2a1a2b7c48f046a2bc22a2c12f03fd149e79d8f350d4a3ca2164c23b1dae0b2228dc5d30c06456c33142c989de0d44573803b1e690266164809919010b2611a82c8887f465c8f6843e8a071c749b6448ba882487a1f0c61f2bd50f766f48cdd06f634721e1cde730b237e21c0c70927cd0d1e925984683fb0cdc0fe42c98462302a0c9c70906d255fc1ce957d2a1207147c3875282c347444fc40778c6e027a025c7090aee139c21784730eba1a242d5838102c21b5c370810b00ee1d543a8949f0b923114952831505a61dd4325908721ea4144884910b2fe2031c02584ab1e82137c1578893103901de0b0857709ce1d74782819301920c14183867b2b4a01dc533419382c21b842bb84e70b2e0e0434484030eba3c149578ba717161134245987a82c315dc27382c90e6e58bc39983810eba1a241a388912c0e5944a4f8623039a0f0c2be859728e60fd420383e12a62064cbf8971114c24fa422b866f289e0f74425885506ea0c741ce91bd0ff2058407984fb075e2d7c2a58c4287c315dc39b962f1a0607d41d1989283270d1c44882c92ca20f0c2bb84e70e6e51cc203949f0b2e1d74399962f07021a240c995312fe25c441ee874f073a0dcc81b823d03fd0f7674d83350cb6042a1a3c57709ce) (ReplayFast.packedGroup 6 0x74000805b00b23ed47dc80ef1f59014e04b80710cbe54a4000837100b60164084857b2dde052c7da8fb903423eb439f80f500a5052e1b88f1f206e000402b81b9029621cc01780412919042604b952900e2007400086f100b2456c2389883005604240b296c502a601cc367807300b203bc7fd85191f41054e02c8ff31fda3e6428c8a11145216045064109812e54a4038801d0002016c02c8fb51f7203bc7d683151f5503be39f8073149e15fc51e4097803a000402d805900ba025c0e281cb1f623e9c32f8e9b0b3d025e00e80710002582c04b409b862a3a6a04bd1830de23ec48f392e11f2a00a437285a100b2017c05b84cd0992174c04b835280e3007400080711a7203bc08485a50135042602d805900ba05344b1409b8002016c02c805d12c601c400081670122001402c805d02120d649e38fd701363f34b21831d1f761e9c7cb410984d201c4084826f278e0b1c7a4410982a2000403883710de247d433d81092382510ca4d80430279042602b815113ea03bc2bd8485112647ea077c67b00ae05ec9d2407184da01c4000809b80b2017419d8fcc80e3007400086f1013601c438095bb310609b408483572d8101c604d8071003a0004378805900ba03bc0a9826d2d823f5c622819f0e0a620a0cfc00100b23afc02e84bb2d223f547dd85b1015e233c07f86fe82a7000400e809b02135f8c7a4865b2c5503be02d805900ba17044b1409b8002016402f805d04da3f4a04bd2c9049a3f12038c01d00025f8c41592ce803b232c00e405393321f744b6401d803a0004029814f02a619fc1b8805700be016402e8469263e0d9c9d28fd3059a2ba430a826b13ea0aac9d9955a80a711a47d8401d86e21bc400e875b156500762ba800106e2016c02c805d0896014c00e819f1f4e5bbc7d688291f62016c02c84d708da54447d9405380b601742ec401d8cfa054c2ba800100ae007405180a523a601c436f968b00a619840774071803a474c05280a30de215d433e815300020dc402b8059012e5a2c237805301de09ac32f802f021201c40218a8901a6026c38194a10dca0c5c766409b8cfa2e9c04d81e0821311bc00085750cfa03bc32f80a50de22b141b88059283e607c50795f326a604245d3980103c317bc226864c82131bc438194a10dca0c5c7f48feb0d4a3f72077c37105520a9c90f981e80a75a2c237867d0aea0dc437881e102122364425826b206e457402982a8812f0dc4000814f0cfa48bc2ba805700be016402e85651fa63fbc7ff826b17da01cc04b93490212078204bc05f00b2144c7cd4073935628a41bd8980803b0dc4000814f0cfa48bc02b805f00b201740778017003a1b7c37185610aca3f4c7ff88150cc6099c7fa862730ba3ff40398d3104123e6c7de85190f1101ce96a8b0c803b015c000857501de006433e814f06e2025c0848073052e0074331826708da078214bc67d06e2016402e85d306a60a5c15482a71cae3f447ed93670bea3f0214bc5d306a61bc42ba8ac506e2017c02c82670cc207842b3900309923fd42f590010e223f9a039c67d00be016402e8627052e3f4c32e8072852f19f4236865f22ba0a9a077c67d02a6053c1b88b4901de00bc425826b206e5b34313954c81df19f40a98b49029e00b477e97ba812f054c0a7857500020dc410481a3243e19f41558c6505ed014e3818be880030dc437880530eb62acc0008085012e016c02e821701de27744c2903f12a903be02d805f0e3e03bc96e421780b601744eb897d207e252a077c6eb106a03bcaba894681df20dc3f188350dd6223caba897a812f000402d805f131a28c44af888f0fc220d496e89fc812b223c4b6409392e6223c4a04053810a09d40488093012a025c02d805f00ba014c0778001052e26d44ef8a2d13f219c499082170fc21adc974429780b6017c02c805d0de62044976880d133d03be52780ef13d1000600098c2852b16145084053800202142ba80531032021402d805d1196112c14b874520e6423414a828f05965bcc523474580b6017426b89e912f64c843f188a10e8a276214bc085052e135c414c9e906f625ea14bc3710de2016c02f805d212a41cc14b828f0cbe506c83e909b0d46420c388909890334cec9ae96d08897016c02e899f12e619c4697894080a7000403f80850de2277c33888cb0aea293c029871d136a015c02d805d13f24c843f188a12d0e0d4c23785d312ce016c02e826b1cfa1c92029c9b500ae016c02f8e810ada15ac28385050afa20a4c2b89f88003300c394875b00a600040a7815300f201fc5a486630cd209ac00188d88003014c601875b02fa060c042827502ce016c02f805900ba112c0b280010de62044976899f13d220364bd89dd237e4c82379c05b00ba481408289af147a4c844c24105a40a46f402d805f00ba4bfc2a892fb1331000604880010126025404b805b00be26d44ef8a4f145a27e433882170dda3a3473c81051cd1112e0298c030eb61ca403f8151043b2d24b5b40ef80b6017c02c8a3d14524bb497c923480a703bc601875b0b8201fc37880530aca2364382821c80a71bcc601875b01de05f40c1808500be0164a42880d00a627a452f8283a5da1bac40c405380b6014c4dc898d1462285c1bd963280a705948ad829526761ca4378805306a61c0c2e995d50c160a0c323844a8507)) (q (ReplayFast.packedGroup 6 0x17404b90712116420497781bd067601cc82f409780be017404b923129de0b74870409780be01647f790ff02fa0cec857807383b22a1a029c2c12471001e00e80530afa00040388007020901c6000891112e6016c02e8108800f01cc02d805d000e27e499087db16e5001e0398001000e3a0c00e8053098a025c3f896d905ba566cae0837500e222da04bc05900ba1f0c5df40738002001c741801d00a613144e58937133201cc3f887db012901ce0c38375149e0b74ae088db00e360244cd4007803a00040a9800100b601740a5801d00a61704000817b000e243402d805d20d60cec54381d905ba416c5329068800f15f402d805d244e0dec37d86fd20da072c1d382cf20d6419418e80072071014e00e800100e2007400080ef00ba025c039805300b23f5c0be90a5031625cc0ec88b7031b0cec874418b80020074039805d020a016c0c586fd244e04220c5c9ab003a0004039810506f6061a082c05b00ba24444868937244e1bf448d4073803a000403981050316248c2c1891a8317000400e8073020a062c4fc85831301062e00e800100e2000400e8073020a160402d805d069a1f7c40b8187135e11a498d899e830f016c02e834d0fbe066c02c8bbe820b016c02c805d139624dc082899880e70074000807302a6160c0384165a146439a0a9c9371332016c02e814fab5e25b2082cbd5069903be02c805d139624dc4cc8bdf12d9025e00e80530002197c7418661012e03bc0388105029e05940a98353174e436a0b2d56706a6298c86d414f830e196437881890e7605f438890ad0b66441a082c0010cbe025c07780592016401435282f11fc503be04b86610cb2197c02984bb2676016480580011d060414ae28fe30d46402407784ef031613da077c05902a6111c0c68352812f1984000865f1d06014c00e809703c20824077810580020074038814f312a52140a983530d0628f40828a5e82a71c0ca4e40ef8976198432f8e830de23e2c07787030c32191cb42974081df1984a77865f04524e6c0b280ef174e054a114cf8b0cc21bc4979870506b508260f080970002014c1788001003a01c4a7785ad00b23f8455c8ff083c3025c33086590002014c00e86f1030e06240be933b0e7601c44a485af03c216b485496bd0e221a8c79141e182fa060c2d690232152070c0958d312081070e45782e11179025e04b80528317028c9cd94e8812f0164000801d00e2197c04b8e511c9e062c26881c30b06246c9be89aa8387272c9be89368317197c02c85ad200d025e000801d00e2197c0be933b0b5e42ca029c0530cbe014c000805b00b2196433080971f6a427499d909712921a9483f409780a6000404b818b0582548a0cfc487265d062e0c5933b00b601647dc8fb70d463ea20c5c05b00b2062c99d8fa30b5e05ea0c5c00109764ceca6986470bd9025e02986610cb2000402d8059012e3ecc84d817b129241f435190990b5e4184064818b26ca405c847850b06220b844d2417b803a0004038409780a61984000801d00e216c426b817b012e272c4cf8581273626ba0bdc915126e4e6c2c0891e812f016402e8b3280a70074000805b00b20174b609075267641cc2d6805280e3016c02c805d00a726d452789f912462f54990401d803a014c03895290cbe016c02e8f0a80e3014c00e800100b6017403896c1012e41ac19d817b20b60324a538b8a82f7017402d906d00b60174178906907560b7c488414b922225cc084d5af1281025e00e800100a601c43a7805d00b641dc04b847f0cc9025e02d805d0ba6176c1a98ba720de17d4b5f906480e356ec38086f10cbe3a6c0e598192e75014e00e870100021bc4029865f2a523a6cbf3973a80a7007403897770e021bc402c805d29e254a40e18f8b1f9a0c5432d86e4803b1d6c00086f1003a014c04b800100b6017c02e90710596042423f90468213017c02d805d20e2000404b91ad0436418c1148e8320ce007432b89490211025e000801d00b6017c02e8e9b012e41c474195470cae1974833821b1292418c084c24f20f5025e000801d00e31d6c3788053830e06244bb401d8e021bc402f805900ba3f4c7d8801d29e23a6c7ca86570cba3e2200ec75b0e02016402f805d1fa63ec437891ad2e76089cbf38fff2eda3f9cc54831d1fea0bc47cd851917b63f7a000c6f100be016402e8001003a01c404b80531fa63ec408494f12a525b1462280f10e990426084800100a63ec402c805f00ba3f4c038814b1fde5aac1df414b80be014c02c80010296400c00e8071012e03bc7ff414b8002016402f805300e23ec49568fef003a05947cd80971ffe144c0394105820a2642084c01d00e2000402980970a92016402f80b71f6205947cd8fff29da3fbc08484cb03c23fd2084c05f00b23ffc077900280a701c400e86f100a602dc05a95bb098e0e9c0a5810925c23e2c330956080a7025c038801d00021bc402996c1029605ec380981b29e23114c41417b86e25b040bd805900ba4ab47e78209278e488c0cf420980ba0164b6081651f2e3f5c8ad8fd103c31464039419fa3ce00ac0719221140211c20bdc2c722cd052e00096c1012e01c41b89529029648c48b3414b80b2000402e8fdb012e54a47eb8071003a03bc7e740538e0a025c038801d0cbe54a4378805325de04249708f8b3009042604b952900e2) (q (ReplayFast.packedGroup 6 0x1564a844057800e000402b89070d1223ec47880010a3a23da02bc05700b6016404a86890dfe05940574095800e016c02c8a09012a1f843cf80efa62225b204ac0070129015e02b92e30f2e4814447894b0a3a254202bc00104fe016c02c80ef11d5001e000827f00ae052c475800711c225cc00589aa800f052c13f80570e3a267c98d8671102e001a0b2d301111d054e37595fc8297016c02e805702964b8c3cb920526421e7440b87a10e3a017c02c92ed029e2784470898c829f1bac2dd414b80ae1c74000805f00b2052c47088ed050623fa0a5c001029e015a082c00106d204140a5814f91ce014c47b87e32831052e02d805d25c61e5c90293210213260428e897c820b000413f805b00b2041447540578cfa0014378800104fe016c02c805711d626d43b08571261e04164b980ef9282223c3f0879f01234c444d240578cfa1c74002805706d2238404889df148619d4375805f00b221c440b848107fe02ba048c57129cd015e002800100b6016402b88e713f224ec9dc88b300e3074407d81710f3e1fdca22405780b6017499087db0fe251a2029c00104fe016c02e88e7264223aa00ec57108fe539a003c41312810016003827f138a0004482805900ba00144998673177e1f240cd879f25c6292c3448a6d140a1c749914005803a00143378a58800b001c02f8059000a1e743cb87a1102e48143928ac30e3a265453688e10d12279c9768a4a800b0004482805b00b2001200ec6ef12d1001e51b8a050002241402d80590aa6016c02f8797237a2b1a002c55314090006000805f00b600743e091bd000a2b1c51b4005803a066c0008007126600143448a6d0e3a19cc9918a04803b0004003893304fe2d144e24007803a232c000805313ce017c02c8a37000e20cc40b8a590cea12041ff8a0480a700740008167310e001413f89c5010a29640298a37000e20c441988470ede5f8c116866f21da587c484835280a7021402b815523663bcc7d896c103ca1184132401d8002059cc43800504fe271402b805f00b2265456187e1106a001c51b868914da0dec00e89e7010a11a41b38fef255a3ec200ec001158648143908a050dda6202003c00100b6017c56340058002292c4b48007146e007441b87e3000a223c4ca4005800225a45258007146e1c7c37780051266007441a888d08fe059cc43805900ba0c0c0298a6d0b0209b4b6a8a590b2619d47eb808513cd014e000800512e224ca00ec05b246a288a003c001000a24cc00388cb1329001e13f8001138a25a437780051266016c02e8721111e1f74a5287db240a03d411687f117ae62044f34005800225a40008005146e1c7c13f89c50dde313a002c00100b601744b480052b5e2652002c00112d21bbc13f89c511ae560c4e189e714da0dd433c871d2669000613f817f00e2001c378870506060014077800127ee0412000c05f00b23b4c002800702120d6423f809104de01c400e800106d61bc402f818902fa1cec3ad82f5290a052c19d8052829743fc85583ab21e1014e02c8711247a12240a58ed70642014a0a5c05d115e00ec0e195b92281042602d805f1e2203bc378800706061c149fb8071000a0416330899281df11fc0488007000a0c0c382807100021bc402d805f00b200540a880ef0dbe041419d90811f56197c0cf9089210625243529078820b054402d805f2b6a1cac2bd810531063c42082c151002a0294b4893f9033103be00a805706d600ac968815106061c14378805b00be558c0798661063a420204bc70506766302048c001000e00140388091003a017c02c80971f620d64b6b8fef1f7a0eac1788fde812f016c02f81831e210246003800506061c1403886f127ee1984ab180e50a110016003830300e200041b581670122001402c805d06c657fca82835d012e0c7407790bd2dae62d47cb8fbb2cce1e9c7eb40ef800208ec003836b06060d740008071012e0c6c1b181510e0a1bc402b822b01de230401793f708fe19a2077c00706d60c0c1ae800100e2025c18e836300b20174764833b00be01740c4817d01023d5c00c86f122b65fdc23f873b0e22114c164409786060dac1b195ff0e0a1bc402f805900ba43947e693f72cce05f487480972176041404097f701dd041602e90bb00be439402c8fcd033e03be0b2892304621bfa04bc05d00be439402c8fcd007a067c0b28a4f052a28b2039c0ff015d01c6003815500020dac37887050606270c039836306360cec138945310be1bc402d805f00b2014c388941b05e219642a740539376014c34f401d8002244400386f10e0a00740398071135d01ce181836b00ae016c02f80590aea4c240aa839b073242047d5836308da275413886612fea2fc2038c94100b6017c38f89a525ba20d43e2401d80022444003805d067625043778231003a26bc38f867307ad007637783032b06315ca2989cb133e03d438e94c119a1001e0388007003a000402d805d00e6025c19d80ef26420dec3ed87f1075a5ae416e892303b222ba077c05b00ba053c49b409780b6017c02e908121ca53bc87f837b01dd01ce3828007003a000402f805900ba27e4486807306ea025c0828fe721ca05f474190ab065a0eac11396cb21e1041602c805d06762a1c49d81d905ba08c4b85922a812f016c02f805d1f6241c491e893b0462418a039c05b00be) (ReplayFast.packedGroup 6 0x42661f81f91a21041663880ef9b7608d431d866f01de3b646df40ef9b76475468682bd1b826212049d0eb1bcd01c670986891c09016e5908071164e016c56b848f01262a1c04ac2fd2ee6292404f409380b6011c56b40718e3a32d202dc05b1641017e315950c80b7016c58a871f1969016e02d8b270d122c6a02ec0f50691016e247871d16420174540816f152e19bc02d838d0dde2384579876b1046260c57f405d80b60e341d488cb0f71016e1bd848f05fa501c54b805b15e61db4540920f0fe21f3cb838afe80b719c424786ef0ff90166376872480af0b7c70d405390ca17da003d525139d001602682588003000400280070fe2219443c864311e61bdc1a9805704ea014c02d83ad06ea267402c83b52bee0e2a02cc001000e21e4479805700b61b0402c805d04621f1a02dc00505c2015e000800710f223cc37c891b0002001c43c88f30df2016c02e805312e2260450b810912a1014e000800710f2014a003c057000e000402f897100a70e1c02988f280bf001c3ed800111e61be44a8888f1301015e3e1800500b2017402b805f122e08c44a5405f8ff61f0c0b280ef0295015e5df80070f9e000448586db0619014e37c8a28800f1f6c003816500a6275c082897d11c2014c003816511021fe44f9894b105e1f3c02d805f02ea08b418686cd0aa1014e003816511021fe441787cf0f32016c02f805900ba4b740b8822d02ee014c038809326220c4c136836911f203d4ab28085278e28048b08fcc80a708b4470805711c211a43ed87cf109a00041868053012a1b2c96286431ff105de02f805b105e4b743ed879900b227744a3888f262225ec46588ec82e3017c02d882f25ba1f6c00081710b222774465897b111e251a0b8c17102eb001474c809282e300141d4846911c2015c0298085136e0dc49f58c652561015e02b895e82cb1f0c002805902ca05c49e2891682e305943e1800500b24f1448a890b00be016c41792dd123e1f6c3cc8059111e4c444868c5711bd05963e1814b800a016402e8164800f1f0c002805900ba001c0a58165977e24a20a5c05f00b620bc4fe92dd08e61f6c0b2822d0295059600085911462232c04a414b92be000432187cf061a1b1c55740078ff603bc23980010c86001c4a58a092f02085c4b88916800f000432194d0800b000400388f300021bdc1a986f50df20014bb98a28821308d4a524105911e252a077c05f00b219d499340538fb61e6402d8059111e014a04ac95f111e2632049c82f0fb6016c02f8071012a223c0494095905e1f6c4be888f00e1024e96e898480e3016c02f809480a74c444734007800a21e4003866f008e014c02bd8731275014eb4f8000800f21e43ed895f111e011c4c640059282001c488867300b2017400288790f8651fa003c007000225c4b6a89cb06ea232434086831581001e00288790fb6024a002c0010c861c3c37c89aa8003000413f89a504fe000400288bd0a4626aa002c27f000200149dc89b5134a14744d54001800e014c4858001000e014c02b892325c61e7c3fb89cc80af014c000800700b6016402b8071115d02564aa92dd1295014e0008007000a016402e82e1177e1f240cd879f0fea4b8c1da81d1012a014c00e4095800e0014118801c80a71bbc170805900ba014a00ec38b2772123a000c007000209fc02c805d11be23ac47886ed11c6007411880538f8e1b1c627401d800209fc475800705ba237a003c053000e000413f805b00be016400e89551282238c37f894b09fe075c6b8401d812a014c002801d000e09fc0488105020203bc3ee8984820b27cc05789a5114620b497140ef80b6017c02c8ae6812b00740298005000e000402d805f11f223c496e88370fc6223c47380918eb6064a029c05b00be02443cb91bd240a014c00e800712aa223c4b8898481230254000827f00b60164475809112810256000805b00b2015c04a817502ee0744462409591e222a429188f680af4ee40024053a5ba154428089ec803b001c000805b00be016400e8a3d120e282496e88370f4203ba00ec01d00ae014c00380af145a016c02f805925ba20dc3d093110dfd015e029800704fe016c02f805900ae26bc04a92dd106e1e849888940812b09fc4d24057800a014c0039485021204144f680050212041402d805f00ba1bb496e84ff106e46f445c87a100ae620404a4109800a19f43b0800700b601644f981090aee2774338933312a9042600380050de24c3c4c2895502021f72082c05b00be140402c805d117258cc9098d7106ea1a040e88f4927722a1a04ac67d000a016c02c832b012a4c444a340958cfa001419589d680af0da44c040538002007447d8007000223e402b883500a5015e02d805f1e4223da029c001000a4ee4454827f11d61f843ea87f700a60c0cb6a8eb311c60dd41169621075d00760038005000209fc02d805f00ba16ac00e88eb120e23e408292ff0b0220dc3fc87e300a60c0c23f826d119a164c1ba818d239e22a200ec27f000e016c02f8059003a28f44e581d71ae21404514401d800e09fc00e92e30f2e1e7c3fb86f303ae322200ec00704fe016c02f8059128226bc97f88370f420242003c007012a00745278a090a3a28a200ec057000e26641b4801d0009025602b8689012a25c44fc409580ae042423f80050eb61bc41b4930f2afe)))) (q (q (ReplayFast.packedGroup 6 0x5c8405c958f00f60a021e7d74924162f2a1c1c40b0041069e29181a680c7018cad9406b80d61bfa167c3691aaa49bc613820707360d7a12dc53d0a6236fa104c879012501566f28055013e5f3464140559b66320c02a8b0901fe2a1202ac2bd1a3e320c02a93b90676377c12d8b97041237b4bd191a53036337c3118d930e423252104c769190501566418de5181a01546f6871d059e08a202acde5181a0af468f8055013e0b8410482cf8c76379215ed1d51906379411a809f012621e43e7920b008e337a12dcdb304b60b3c15e8dec859f075c080871d07a217744978c0d0fe2322466f425b8a66027a0c7cd11187e017cbe68d14821319bcbde94710d79017e02f8d130212191cbcb8acd2caa0f3c0574109831e096c4b8810884b7096c3378d1084b7345c38e8c3f19f21914c098d10831f34445ec82df0c7608cc61f980d0f66096a02fc05f1a21052e1b594e680bf017c68b8c3f0296345402a8bd90cde024c43c89712fae329a0a5c05f1a2e30fc0a586811d360e741eb414b80be345c0c783f312e22f6202fc5e90e7a0b3c02f814a859f1bec341889d26a9017e34186250cde0b3c02f86ac859f1a0c312866f059e1abc02fc05f10c90b3e25581b70df61a0c312866f13420ac406382cf0fd60e0c22087d30806592442c805f909a017c61f4403849e100a220c6fb0d0618942e8885110ae531487644158d0618942e8866f0bf2256c127920888270dac9684229846e08a2084c109194d100e9058c3e87e730fc1ebcca705fa29221e7c5291a150476339811c879330fca878b5f150a34421dfc7551a864f521d3c66f13e10e36385839d1ef90e2e04988790c861ba440997190e3e05da049c8f30df20e3464083a707160efcb98868b128649b465880b90eba0e3447986f90e1a0f242bb84eb0b9a07ec04943c9877e0e2c32183a7133a0dd4bb988f3071a1be4bda8d1d0c7a483a1dfc38b074e1d7447986f70df21b0435d8a1f16f2028c9338db303f614dc629904b27562e5cb1c8d92874f4f441c6c38b11e61bdc37c870d0cde5f34641838d11e61be41c586f719065dcc34589530d7e1c343748c2d007251e45bc926d0d12537cbe881e12e8a15f4662438daee622c401c438b8c8623cc37c9215190e190c90a88f30df25f346f443878a7a02ba1b3c7eb059d0d768fc8cd286b72ab435d86c724050d4e925970e800300043d1400d800200321a6c0012ead003e000800e867b00043c142f580021df2167c0010f010b2e266874f2d9d04e686f813900b50b2616f82e517cd0b0633786eb1ac10a5e2cb8402852b308c2544283b10a08d4adf4107981e1c7438f87210d8e37bc6ed8ce10d1237840838b9903ae5004915410786d6303c1708673144a37841418c570af6376c38f8c851e6e1bbc1ba88710e4a1dbc3fc922b2b82073402d8107283a2304a1992d10d021ac426884db2ade314a141cde106d6303c6ca84d71bce0a0c6f78c85052a1c7cac18dda852b08dc37582e10ce64cc49bb893d29ca188c12e8375013e24d41e4845927e60d82141c6eb05c219cc38e863b266109febc8809e84d35e2c39783f284cb160c37f422ba9a60f3a0efc2df03bd08a633b980a844f1cf410b418786720e4c0c34217820a085c11382bd02ed089e113848f0a4631f2113c0950a624ee437f4217a3aa089c0bb823b2eca19bc04a86390eb61bc42178d0d18860bc40bf83fd2186085c20491f50451089e0bb82270456255c5508c428457025407791d50a722b42113c22702ee1c0404a8c71188614c499b86fe844f02540bb80ef07fa089c9dc8091045329c4654422782ee1c0404a8531266e0cf41b68a2f2a91085e86c8b628413603447787f1265907f66ed8dbf0a46016a0e1c10d009506266dd8b9d0202617a04ac177012a0624be681c283f318dcbde41e18146029452241c39b7614846eb41bdaf4a164204ac17702fa02540c48df9022a621404f88b12b21035e11a80d6833f0d243ec8bd6812b05dc04a817d007102560bb818902fa05dc0cf8c151bf262e412e8a1d012a33920cfc19f0cde5d94c29419f9826190cbb79328831305f462a8c8f3092190c0c48c4305ca067c6318671037a1bfcbe8875d11e6290443c88810f861fe40e18591168e08b49bd8441241e30bc5de837506d22dfa0e1c4d10eba31f4ab8848f0a4631c20dec67118860b943218840833f323cade8c8f0312310cbe888f311021fe46e38189082a1d74647819f168e139cab897d111e6310c321946b177a1c24503419f98860b940cf84152fa21d7447988810ff20ed40e693aa833f190c0eb94450c7a19bc645418b8a5e31f20c4c957191e31c40c4848f03fa14cc31a418998e214ec647417d8312062c0be91d5188505f6645863b0cde0b941d48c710dda3e4c3238c8d02fa25c4c3a8c2f2e0a318cc0d8b470e2a12c42bb8e72831b5d94248418b8312062c08282bd031a148c6eb41939bee59546f8418d8eb63e4c4488a8d0c460cec5888b1305ca230a0c5d1d50312062ca878ad08317049c0c6818b1a310636291810483170e4c45d83390c8e061a0c4cd4f11a24ee4629851d1acd061e3ad87010eaa5984c1d92ca82ff0b7c1728bdc82fb5f6cb1a8c4282f737c4b028d9882ef37ec648988502eb1b0c3638235151505c633981d72a71059632197aa8297344468b94391a25) (q (ReplayFast.packedGroup 6 0x229209fc67305be1c7c244813e830f00446e689ff1542017c08493b915f631d44b88cd31ab607ec5c4413f8af239ca084c10915f602bc0088dcd0eb631d40c381cf00be0b94ae087f50ede27241c68d8719a604fc08e8c00839f00448ea8dcc830f02bc0088dcd039e061c0c741cf9b962bec0ec83a90022373424482e50c6251140e787f91b0e04fc60096db04760bc43398e910e4904fe0088dcd18ea25c4c0d8cd31ab62e22084c0112a1e3732036c2352b7e604a008c011021201b40018353027e02bc0c78b891b9618cc37b82e5222104fe036813f2c76024c43c87cf00da0d4c11f81092e0e14cc5d14353812621e43e78283047d04fe001870d027d0b1e04988790f9e0e9c9059644847f01b400186ff24ea042404988810ff201b437f944503ae14cc5a1407ba35a3a0c2e2401180da004408483530b2208ec049887902120d4c2c8822d12e201ec39182c680f7024c43c91fd00f608fa1a9c09310f210bc39e847d012a1c7c37481ef10250d1e0328067255d0a6e18498c485331bfc94589f88213000c3868109027f25c401c41098536000c04988810ff221fc3b788790c8604fc0c78299068e30ac0848cd2868f1f3c390925b18ea482c65e91d08533024c43c86430dd20d74390881324b619cc600413f853201b409f42998536024c43c87db0f9e01b414c822d068e14ccb1b89f900ba05821a3c09310f25f5cb1d4299812621e43e7829880f7190c338807b06b630ca14dc29b00da0d1a03dc72100f50d1eb1d8721012621e437488130a66161a14dc06d012621fc3b788790f9e190c057829b0e3e1c843638ccf12fe30ac661830d2e9608b416b835d06e20a9454891928537024c43c86e9102619c43378d86853314cc0354011802214dc1c341118cde01ea036c06d022208261b881fb0af24dc49d341fb92e249b434481e116f1057e0f78dfe8223000c551406d80da07bc321809310f21a24374811110261c7c3638189191504460888643012621e43ae86890dd2057c34093fd073a4a4a0ded8751025057e001887910fe1dbc374873d1026509c38f809507fa1abcaef818e80db057c2c8811100da1a242c8822d0c86024c43c9749053101b6936875d0d121c24036415f8b2204443ae86890e1206f4936806d873a1d4c181870925b247ac036815f0a1219745dd957e837b04441048591045a1ba43e7830d079e1b1c40941118eba1a2438687090c86024c93688790f9e25c40de8591045a0a6c5bc80a50222028c3aa899d0afa07ec186920b068e0bec48987e92f3a580c325845283f71644116882f053219c45a08c2918c25c24631411180061a24321809310f225c40de829b16f2164411688810ff20dd408881cd03f60d1c14c83af0ce230f21a3c591045a1f3c90594148537164411689e3053104460de8591045a024c43c87cf16f20444276829b01ea0c4c295429b96f20444276918915bd04465bc80a50d1206f42c8875d0e1219f438693b326a611c4c35864b022106f68a38b7909d61d74782875d0006451c5bc84eb00fa1c2404988810ff219f48b7926d01465a041f2829b06ea1d4c3aa865f0cb626740528a2103f60a9c0de8733008a042c52b933c85371c3414d81cd03f60ebc67d429b89d63c1214cc6e910260d6cc3a42818af22b1213dcd8516e108fe66397d718cd08ae3388a1a838b08ec5ff4111a72a10e2070c0e1022101ee374822a800f1d5426687528007001c1b782810ebe1c2488a8393271e413c00188c703ee3ae4023926d047e2b2403d93848007001c3bf836f068e000c0128013103a4e9a001c347000e4e3c0e281e3209e07cc00191150e1a0e5c34b93c70c96150427a829b27664d4c22a41c5868e001c3bf904f271e0e4c88a870906de0a043af939104f608fc5b681c51de61504a20921f05320efa1a3c0070efe413c321834680f715ec1b7924b0fe6274403d922d2e550d1e340870d0ffd001e0038353072a19ec1c982812e1e0f5419b87ad068d0f56003835325ca0e56bb9940303850d4e0498879008e0a0439e8007085e025438f82c78b2208b43e786e9102635d490598608457485c0494007a09e5dccb9c80070456164414a829ba76650242068438852b1304938422b800e5dcc386864104560db4b9c867f052a0f1c755982f28c90a56115867f000e0db4b23829522d6130406894d3093a2c2a003c007052b5dccb9c85e50021001e3af822b06da001c11fc2c71965001e260822b052a08ac1b68d73273a001a115c70d047e0a6c1a995c30726445419b822a800f4e3c1c9875f1aca001c1ea4353ae720d4c00c8edf00210d4e0089739222a5dcc2139196853708fc1408352847f5dccb9c829b004a004c11f936f256d0a6ebb9926d209e5ce40089385087e1a4c52e4295872649b459e80b9273a0a6c9c542818d121c3414a82810cfe1eb458d4281a09e0e4c14a836d05024e3c2ce859b0d121d7c2c893b326fe2b246b283d5000e4d4c21d8d7d0d710a569c2938f0b3a413c344894d0d222a941fa81ef0126190ca1393d0850315d41b7938f0b3a166c14a82810ebe19f49c594ad0d220e543a94281a71e0a049c24295a71e0a0414a867d27090a569c7875f03e60a0414a827b0e9e15d434489390da6198cbbb943b27090a561769384850315d41b7859d0b361a243af829508d219ec8b886930596) (ReplayFast.packedGroup 6 0x4c718800d0d5638f2019c62500ed006e28594dc801b00340098e3100360954715400d803638ac0098e3100a2003418d8e32801b006c7158033085e03dc05d85e900261b443938e311c8638d471c8449009e38dc1ed824f1c5a18143a98e45096e1064401800d1c8206dc39f80c10b5612d2006c0131c6202fc0068e290b7a030205fc4bf00361cc439781a9036606bc7148e251c4e03448ab85bd01d2158c27a8bad1e4e1282019c0f7003638ac0c380131c6238d471c82b1009e10cc71b8409090a124c2398e3b1c4212bc01980bf04fa22240d481b71c5245ac72040f79c861bc422386508177390c378864a803702ec00d81190de2190cb7f850b1c6d02b600982531c61006e08c86f10eea03dc719811b023204ac0968e23026e04cc36986d10c46186400d87310e4e1bc47128e29015a04bc2e38e4101f216bc28986371bc102b636880ac825f1cc439382d303965b0c165412d8026184cbb18e770d463982095c62308a103de08c801b023638cc36b87330de204b471b848b1c46142c07b877502ca04ac0978ee70a5e38947148d31063a139c27681f71b9a38d41af98152d5e588a096c6f10719046608d8119088e390a08cc11b085e38cc00986f11c6238e471b8e4307b6510432585e9023238940968e230a1603dc2888e41248a04d419b831d1c52467c0c7412d8266122a08cd4410476004c399872f0a2e03dc20d8e23100a122c96793dd2322049c42581190306389a08dc1872f7e046c25e93b3232902ee02280130e661cbc11d93b3047a1044249884a802702ec00986f1083a390a08dce431c7210d471b40bb80265efa01bc433030d004e01b801300ca0094030934326dd00de71980bb066e00da07cd3d1317502ee08d87310e4e488c05d82c32d8603e405d86f10da61cbc3258605018238ac1458664824307bc2c840bb81f200dc09080bb0da21cc4534812d00221bc40608e191ba26214c5d412d8de21b5c14582690c9502ee07c81212562046c01b86f10c960bdc2f480bb2f3a474c096828b1c5238b47208e3d1c5e06ac02684ab056a0902096ce2b006e048417b979d01810486369872f2d99046e01b812124420b1416186d10dae495419640c18de2374408d823527a2379a01bc0370182036c090c3c71c65036e0678146818300dcbdb86f1078e0f6201bc037018238ac01b86f101b604840968235072104b637881239bce148c6e6412181821bc4719833f01b6150439386f127563f9206dc6f100b6048424740c18e621cccbe396ea806f03e4091810d0c460b5c36886d70de238cc19f83a907720cd46988e232f5600440498a1310fe1dbc7148e351c5a389c0d482bb009a05a406d8e2f05160ba47158b4b006e09d41478e210f56561c06086b4824704343788e33064204b402d97ab024504b6121862305ae024c43f87b704b1048611a90ea81f311e436886d701f202cc05a922302420f1c1de94a3065d04860f380f91c8638cc91183b9024238a471286f1025a016a091ce59025a394a090c6f12dfe016c4df80ff0e621b4439986d5064207040e48123024257942b496f1021a0bcc72a814503f903e637881e7071e1cc439380f904060bac05c82f7026244541c9877507960d4475e83bf0b9244021c9c4232a86130422941318de2016c39886d10dae1ccc393872f078e0ef475589bf2dfe03fc3c28131065d03e637881e700b60e3c39887330e4e1cbc07c82eb05ee0e4c1e38eab1d2626fcb7f944107290e4e0f3838f01f20bac05c86f100b61cc4393951b1fc90bae37882c305d60cfc1c940f983ce03e41c7c6f10e621c9c06783a0871b190c02d41e7871a0e3c1e783d5079e0e5c1c687310da61b4437886d50eea26fc30e954303ce130434a84c7099a48742b3910107a63a5488d926287a71bc411a98ba83cf0f3c0f38397872e190c1ea83cf8da61cbcb6682f6872f0e341c7c0d308a50e3623c86d30e5e5b341c792231df602e4bce886101961cbc1e78397174e08b4a20828b2f16390c1e9871d07190f4e37889bf0f72033c91186d30e5e0b5c39887330e4e1b9c36a8e1507a65bc45f9837522a60eb4acc87f12d421f3c96f984106250f4e378920b146a1f5c0a78e12872f1bc43dc86d10e661cbcbf182a904d6390c3ba89bf2de220f432f83971d5e1a8475143978da21c9cb3e831b0ea638d439086f1310a1b221c7c3d70e5e1b4437883d50eea3a840f3c7330e4e0cdc1cb82ed15920e3c0f383d287af190c1eac3371d550e3637897a885e71bc473340f98da61b44378924b249e0bcc1c680f90ee90f3e398872f093e390c1e78e3d0de2135c31d8e04879f1bc4c5b4351816a029405b86d30e5e18541a843cb8da61cbc70b43bf8da61b4436b86d508da45f21cbc6f1047631ca1cad21f01fe1e121c9c6d10dae49221c6c6f107950d465bb8662866702d463441db84ce5b348b341cf86f644a20c3c187039d052e2bc814a839f073c0ed93b906a22afc62841db8666076c1c698850dfd0e360c398c918a1067e07a819e870f511492d87f086bb584c8a9435b927a57c4af44353ad0e549c450407980f201fcb6a830322ca4c64c4d81511181073e0e783330222076a11fd21b039a0dec9c341cf98ba061e1998aba827f0bc485f410982121a246dd871f0022373463a8709030e3004b0391d50c46017c9dc813f27d2))) (q (ReplayFast.packedGroup 6 0x15ec0c18017002a526c9a580812fe601142688b6f029a12843568b770d021a0c137827e8307041c394809106d6219451c8183182a48ec6a08a3b06c60544a9b86813179060e08387290cde28e4048808504da47ec6a082d714761abc98c8681295105960978c8e828f067c5a94119812a046412d8df4826f19dc9db4119801a05dc3ae810719ca02444b28c151b7e323c04a8df90ce60ff431c8cb6820f00348fa8090818313540c34091820e046406093b9012103060608b110182041c02d822702ee1c7408dc11b091d04ae1fe8186820f041c0958093002205dc0b2919d10f621e438e86e9071619bc0a3813702ff357c67141658256024c008817702ca2cc409b837506f65b545ac41658c8600440bb871d2fa252f2095c12b031e148468c41378e3a1ba443c88771102204c89887f930524ec2083cc8b002219bc1c540c1818204dc08340c1820e062c08380c10a762e12060c1070182025407d94ba820f04ac0bf8d27030604ac0bf8c4301f6041c5ee80c1030e02440b296551a52062611b948282ff062433780c103060744083818701220594b2a812b0e0a581cbb2817f0c460ed43f8884d0f9e1784be297da8313030404a818303a2041c0b28187012216ac4ac8623032662346094183820e059459880c1012a061c0489655173e04ac5b18b470d0633d45ce41078182061c04881652caa02540958107173a2d8c5cf866f0dd61bec341818316b20dec7a6418382ca041c04880c1030e0254b2a8b9f173a18943b0871d02622df4b828b84820f04ac04880c1030e595404a8107188632340e886fb0d06225c8a18375185e0da4382959517de3542083c12b012203040c38761012a16ac0c48193020e349c1a9867119c604c46cc41078182062407d86ef012a1c7408381d1125e060c67141898cde024406080950e3a1c14b0386233025059606080950e3a04acc248ba11a56323c0e880fb125e33946fc81650cde060e0e891290ef223920b2cdf9191e2e8406080950e3a30541e88dbe8183049c060842f0a8635b209bc53b1b750306060852d1721030606080fb01221d840958539031e07446ad944505ca191466787f128921f3c6c18313026208c45fe40c18a7231c2048c137025603040488177002234ac1e4851d1a31024609b80c1025602446548b6300163462060c137012203045a38c2f18fa002c29280948183024409b80c116b205945c882e51c3905960488137018205dc0b28011174105960488137018205940bb40c1830606240bb80950a7a030426d8f930c46075c4e682e50fea1fdc3b788450d6657e42da40c199ca03040eb82e5296906260eb8ce328be375a0c1c183044e339cc4241838cde075c37781830e3a1cf40e7838b19c9060e0bb809509b618e429e8ce50e1219bc0eb92570e4261cc8ba9128826f02440958d250dfe27e43908df10cde04dc6fa86432fa2486209bd8bf042d024604881770e3a04dc5a39885173904de006809102ee1c740958303026e060c4d88bdd2daa0dd41cd931925be44bc69380150056496c8f98899292634a20c1c091026e062460896d5001a06246f8866f012204dc6088a2f03061bbc0bb830306ea0e6c98c92df225e005401591f31be61bec8f441898306024409b81770e3a0624c428c128313003422d836903ae05dc38e83032daa4c64136867d06ea0e6c1d892a1112e44bc0a78015005647cc6fb4183812204dc0bb871d02560c0c37f8bbd188609b433e8c8b0762053a09bc1770e3a04ac09b86ff188605c43768c70826f04ac38e86ef310a349c38e81711be1041e0958d2681231cf404a839d026e02446fa86ff17363a6c3408645020e25c460841078462265c1f04091826e024439e8095073a060c0eb81893092323cb6a8c1502e2149408341898e7a025426d839d025653c42be85b510921fe41da897102fd060e5d08165844e2e72048c73d012a0e740958d2b1a4a3a6c26d86810c8a059443286b3012205fa0b2c12b18861bbc3e796d517ba39740ef4137826e25c409b83410e7a025409581650a7a30420b2c73d012a059429e8d2482cb025404988810ff221fc3b78643225a5764915959b2b4612b426e82bf03520e145158366826f024c43d88790dd205dc38e8137028f496cc128c12826f024c43c81770e3a04dc4408303071619b4095925b1a4e36446f84137a4b62e7209ad78f179d04ce023870b0aee1d94321867b253657443408e710afa4fb475881eb0b8d04c60068e4a8257011c098812b191504c68ea8119012621e4001925f02ed04be11a895c825b2ef45338c8a8257475408c86430256338a090c22d024104ae17e81888237621458841199bf22e846478dbf01ef040454240c1820236fa05fc2332d8d02ee2ed802904e20c2414d96ad2a0102b6316982a80ef0f0c5d44051903e0cf2027c0af29161bfa01ac43d030d004e2659280801b00d405d804f001a004c39986f10e5e014411d82a700ee38f47168e2f015a390c328842f0bd24fc43d888090d4a391430180be806b004c718800d018248f410d823d008a08ec13a80bb009e1bc471e8e2d1c4238dc05686a5006a390c72287770c0638e2060c04f00a102fe71c973708623b02028c07700a238aa05dc6f10175013e378804f0177192c3ba8e42809f01dc027800d1c8638f430286a51c8901de0098e30809f) (q (ReplayFast.packedGroup 6 0x3345bc42c5a9f2173215cd26d23aa1d8415e974f0d123e4c15c8187151a16ac0be97d5058a49a492242c585424da40c384450e1a043415d42bd8e6a5c9a15dc919023e01240ff8a790202123a15cc42f056a165c93f88910572174c3458e9b063653ea15ccf93085e193215ac6172a51044e0898a9285671a94a624175988234740ba8c41310a347202ed20b23a208b402e42818d120202006c00d05010a7e006887c85370034562428f801a0c8a145c00d1de903ce00680f2850f0034c51427f801a0aca13ec00d2fe109e60068da684d300348f9425f801a0b8a105c00d0415096e006961c84b300343c34257801a4fda129c00d22e10916006952a8487003445f4241801a52fa114c00d235d042e006810a844f00343d74223801a3e2210bc00d23e907f6006982683f70034c1f41f9801a0eda0f9c00d2ff907ae006860c83cf003493941e3801a54ca0e7c00d2efd072e0069740838700344b24191801a06420e0c00d2531039600680e48367003498741b1801a46620d7c00d044506ae00683cc834f00342ea419f801a0a7a0c9c00d07d10636006919a83070034372417f8dd635fa0bed655038505ee4568b5701fe2cea0bbc6ff169e30dc5358c8482af0c5c12f411b8cfa116cb6a826d154e26b4ab44105884a12f4ace40ef8ae6020204acd59030d0246006967280c716540ab8062810302048ea809101de061c04080951a4a4ee4568853900bd02560488187010203bc298805e812304140bb808123aa03bcb2a8d29085e025404897e52e5e2f72082c177085e02540778081020a475419d8d191a4a60842c194391a5104160bb842f012a1c7408d842f012a1cf408292a3085e1da404a4105885e02540778081020a346419c93bb28720af2082c0ef020a14a46924105820a14740d3417781de02048ea8d2681df03bc64580ef0102089c0bb866f02f6587c431913102fa1bfc4c78c7c82fb003407782e50102089c0bb866f02f6587c43787f9245230bc048876123ea318cb97866f01de05ecb0f88650102089c0bb871d268e2ef20bdc00d05ca02041d4809102f61d8414082f104765d94794417b810203bc11381770d0632340bd8647030e1a0431d82e50cde0ea437f84db0d6a21bc3fc9229185e27ac178823b2eca2aa20bdc0ef0102089c0bb8683191a1a0431d82e5075202440c6972f13d61bfc6178e1d18f903be04080ef044e1da40bb41658cde054e31d812f05ca4f3a0a6c62f030d051e03c97e2826b18ec4d9412d8a7e061a08cc63f030d041e1bd8c9681df0204077817d1bae147c08440ef801a02440778c1306e228cc0408705075205dcc0181070cda5e642bd808515ea338ca4691fb04da5b54a208a271df6488c16282f7255620e48e0949b13ee24aca0f83e70c15041e17280ef18261bbc8a987fd02fd03be083867302ee1c7404882312746338c1b5830301dd041e1708275075208c4178873d012a020411d90bf06762c442968dd681df08c416e86ef14a1030e1ba98ca8163485444087f910ee44c443c87db2dca46ec90d91df245209140d882b9018612e43bd4081812203bc083971f0162020404988810ff221e43e786430dd2349c64582e5075a0dd4b6a957319c60dec9058177045a07ec0a3979902f5041e0778038816303bc01c80b1010200440bb8081082a08b4337809106e2024c43f876f0c8603bc3748235188632349e087fd04da30ba058c081012621fc3b787b710f2213432180ef012200e433e81070232310c646870b0ba60b94058866f0d6a095c34085e709a2090c331862107ea47048ad411983f20202083c0811812024a077c0ef001a0204083800302ee024402393850cf646bc5338135025903be02380ef001a0244b3980812b7a18d2077c00d0102041c001817701225e3cb3989f90a6603ba083c107008e338a083cc8b0102000c0bb8107182608c43219396820f020400181770c860204048921523ba4e5c43c80f5045a1f6c1a497992fad02066478df9046a02046cd8df902320fec0838c8e8233323c0408d9b1bf219d404a871d02a61f5c18686cb22da0ffc6df41078c725f02040cdf902ca18ec432866f02321c740488081020e19fc65f91c1045a1344356818b04ce04a407a947d191d041e08c871d182a08a4647408187ea02046728a71191d020643281190e7a28e4048836b020e1ca40c18193029a01a40408085091a30540cf8d41255e28eca668b48833f0fd412e8287191d05360c9819f020e1ca4048836b02321cf42bd8a39274a06ac9e481b304de02e40a681af2b9d06ce08c81070e5202442bd8193033e4f249d281ab2fc63054233866f1472062caec86af1a560b5c0d78975078a09e405c86e1080e1924347866483575f8c60a8467020e1ca408c873d147202440d58271031662f20d5c36b03561d9c89e93e3236506ae1b591b103e605449fa8872833f0fd4337811909a245543568d4d0d02551404f4193812219bc08c8cbf182a064c138819f0d021a0c78f809f0d1a06ac26882df0d6906be1b581e329c106ae083872914720244bb591e122ca2e020cfc1070e5228e404886ad2bb21344695976b23c23d0c040846708c60e242094193820e1ca408c8a39012235040c586ad2bb21344695976b23c23d0c04084630789062e340868304fd060e083872901220dac432866f0232) (ReplayFast.packedGroup 6 0x3e208fc11f1c25048e0918b2083832b74470959883170ea40c2cd35012234d460f8c9d008e0474678413b9c2637342d580710e120d0409d8d35045248343278229241a19b40fb80810eba4e3c2be85970b32452cc0b81f706de15e48a58143033a5d0cbfa81848277384c6e6875d292a059c1d4818b1bce0704291813b164207c49d581f58a3e061a0e0c2091c25062e64e875d1a6a15e40b3818b310e070c5758da2831734d4390893d183d05f66e694952cf105ae0a8826d043a5adc33384a70ba65cb209dcc1f31121c846d180590ff234d4384837906ee0dd4a4a8a550ea61a04915937d02761364269800082770b8454a4117a9ba33c203bc3a90a8e059c03b8cf106d219fc13680bb0316357c8bf81172b15047e08f9495075200e46af871d241e1fe4b4188e11b45047e1d48cf1250a047c1d49285241d047e39087ef0ff244c4b43809f0ba604ec2349599023d04ee6f386fd0e861a04ae5811f80b2373208bc6fd1bcd01de39e834100ed042ea7a8de681ab0354ac1808081ab25c460f80d50eba62ea06ac71f292a011c69a82d91bce085c6d1871f06d65254c4091bd01f2090c06a857d2b021e4206ad3e70dba1d5a069c6310bed02e642582ab29365104a21409b86d255944a2408f8cfe15dc0d840658bfe181c0c1404b95364754328401381363e4c009808b07c611140ea401391223e4c04d926d06761c040328e9b00261f9cc18810b0632005401585fb0382012c208401380264754448806505e253c404d833b24da02e42d5811f0276034c2bb85b70aae023c086889106763e4c38680d5022e21b415d413b823e019474d88911f260cec8ea86890e0254c409d860504f904ee448833b023e019474d91b929e216e42de809b01721a2438087610e1a16ac19a886d0dc2061c0be97d5048a0aea08fc0651d3622447c9809b067649b405c87010af2034c0e691b903ea045c19a8919060e047cb4c8048823f22447c991d502ea3a6c340833b0c46004c46a8a8e822f3a6cb0686050275034e0328e9b1122026c19d80b923aa004c34487610b9a4aa40698edb01e700ec79440d386aa3b5c1f3828e80cb224400991d51f26045c178809b089210bc07995290e020c540c9831b06760c7405c86890ec21c342d580651e0a5b24069973f0af2010c15d4065802622447c9809b022e4754178833b063a0c6c05c891917b605d4224842f01e654a42cb83a306ea49b41fa868901021d8438685ab039a16e44ea83b30fe22084032881b02fa5f5408f82bb09fe4ea2032c06505de247208bc0f32a52224418d8f9306760c741ba80b923aa004c0c3862305e21a24436891909a210b40ba83552c322a3a079c01323aa224418d8f93063a0dd405c86230d021d3c07982b509a24aa448c817517b659fc90740f38e9e004c8ea809b0e02224418a819306363e4c19d831d01721a243b0870d0b5610bcbba949f05e215e49ff93ef0575026e4488f930e021d84079811701364a5208bc0f3002647541788891277249b405c868901021c043b08a8d0d3a4e5417d8307060a0c5c18c831506064b8400c810f2cb2012401d848f150e3b6c78382cb149a045a079c01323aa0bc49dc926d01723e4c31187610e1a033c0798187151a13b4272813b02d61a4cc11416b830e139427684e724da1a24040871f0b561fa492c8b771232047c02a89db2e0a286204dd7310c06026c0f9413bb076091c9ef40f391223e4c217816b06360c5c15c864c81d71bbcb3b40b98476004e00980b911223e4c344876101d63a6ca94831b0b6e4ecc07989870cfa097c32682932d52199a075cf9301d61a2c32640eb802602e49bf80eb0d264132075c0eb002613048ea87010ec24f9c2e387350e724e0c48184ed1e8d03ae00980b90b7a16fc9bf8c5a802703ac05c8f93276603cc009952881e71d8434d40eb819e02e4022823d0d121c0414540d38ec23c1420840cf9ef211340c340b9817203ac06580d3019e0294050809d03a61c043b0889110363c14b6480f3151a04ec9ca844d24d24fbc19d97613062096209dc02b11165d84c18813b04b33b5c247816d14fa045453f40f3a62e1d8478280f32a2a49fc16940f3830e5b243b08f051ef2468c7879761306205b409d8ed7138d03ae05c81d323aa0bda05cc7012b5202e415082bd01d62fac3448599052d03ae07984ed1f262244075864d0ec20a1c12c42b98e023a6c2fd860502165e52143c315133903ce33e95a90146206c05c98970572224407582bd05421c043b081e705a64da4079844d050e4e5417d831929d601242448f930c46475434480810e3e123cac981ff0596220ca5b40f3830e10ac7bc40eb817226dc33f84eb22de625c15c40b9858a1cd439c82a30af215dcad482e924da03ac05c85972a5260cc15a40ebab520b14174926d0e6a15dc39c82a30af20b8c38080c900ea0bcc0798e9b05d660c407580ed0cba060a175c2c50e6a1ce42bb857905460b8c06482f326d21a24040871f02763b5c24781ff042762149f440f38b962244344870104260bac07942f3a7720432175c31d112103ce18a88a701e502e605c8a152c210ba638080cd0b6e4f9ca9484c11e8d0b8eb2a9731081213cc169d655030e3e4c344851b1ef10b2e0848a4915f90b163b0800d27720b120b5cf452f1a4934219816a858b56a43b091d5058a))))) (q (q (q (ReplayFast.packedGroup 6 0xeec12e826700fe0d3c52b8143066604ca0c5c6e930c25dc2099c96f031619f42e98a451d6211aa08bc24500060c0c4b7867d000a0c1c18282fb0dc6024c44087f910f21f3c2b881b1023e0c34116859105363d3c6188116823f018c64f8c4728d230ca08bc371061a0c3c11680f5027900161228003060e0c0c37186430ba60014047811723ee069cbf54117800609142e98347000a045c0c3808f060615dc18386e30e16047c0428371291a09e41dd41178cf658a408b8a56823f024c0018303048a0014047853701db018c6e7818f18ea07845c4400580c6000c1818305048a19ec17d809310f21f3c2e9870d2b5600e4234822907160e9c163830f2db604045a54003800a000c028c70d270a00e2001c003002219ec00285d30e16060c0498877226221fc3b7864300c61c3412c811701da1a0408f8051289503b62e992e730fa575c28480ed01e204cc03d4051800609642d5801100c610bc002809310fe1dbc321811f119206dc239809310fe1dbc32180632e2607bc4928c0b0d5e1ab42c482e70562014212cc01100c600140498877226221fc3b786430ba609649cd8681023e512cb899139182d096600880050ba61c2c0c184fb012621e441780630e1a0204aeb8ef10a96153422b81432b5604cea8e803880074bc4002809310fe1dbc385864300c61c3401c86510006011cae881330d02047eaf58c20800b091412c808f00c611cc2d5809311021fe443f876f0f6e190c00893a129e622d421781ef05ca1bd40028a410d5e0ed490786870d0a031408f42598c86018c00888b52b5a5c62123c18331365adc1f883692d6e09b40f1424580c64f420f3c5d3068e028c059826722c507868ce8cd2837b485443c87db0f9e4e5c02e98c6834f024c44087f910f21f6c3e780631a6e327c907805d06ea270c6794111a3f6476cb6a410b8cfa0a8c70482a88187069c13440638c86030c5db80c300c619bc38e80932aa221e2031c01103c20444061809311021fe443c864300c619bc66581bd0606554408593590b19078608581110186024c43c86430022018c023866f03c2332c38e81e7045a09140488b5506ca30a2122c0c300c604440238643012621e40f0984a83cf018c2a041e1808e042c33e884d0a661d444fc822d1cde06c2028c05109bd06f60088d2282231c8408840c3837a018c0618cc30cde024c43c97d718bd030e0088d8d082a362408596d5018627aa0dec1bd03c20c0c085845b0cde00440498879105e2134321867d008e4c640a388cb028605ac116808108ae39fc2f041e18cde004404988790dd2336440941bd80c6164411686430b1a024c43c86e9134d062e05081e082fb0a1c98f8083047904a633f849f25a61262031d7cd00c5045e273857708ce443a031c09310f6042c0c5812900c619bcb8f824504fa02042b98287022e09642e9847d0a0e5a8208bc10b050e15cc337824504b20054008857329b62fb4a89930d2d42324c96391d90db202dc13f833480c715dc0498879109a190c085867f0cde079c1b48063045a4dfc14e85e707ea045c25184eb16f1018e0c5810b03ce0da4094866f012621e4374971500c60a1c0be40638dd2024c43c866f048e15dc085867f04b2005418381bd0a0e018c2349513261a09a413392c7124e097cc0e866683cf19bc2bb810b0cfe079c1228116850f09ac78b41298316024c43c884d0c86042c33f8371010a5234337822d0bbe179c2e783f503b6470409492b1008249020c5c003008e024c43c86430cde5c640c54117812621e4321811684fb1ba4bb8425f8db21c243a541bd8dd2024c43c866f048a06f212cc6e9012621e4123887f0ede190c33f802f010606f423497eb093e1b7c26897792735091e23281bc80c7005433f846917da018cb40807d2b610916049887902162384735808084131a94879418bb0e630e209dc36f0af6094a085c66f1546190c0498879109a04ec2f383f50bc2173c9c2887f0ede042c040939b23561a0426887ec821719bc085413b954619bc09d809310f21ba4023937b176106162b38080827704ec3408aa30c86024c43c8677109a1ba49c282330bc2173c9cd817d95c2020209dc09310fe1dbc32195ea82470b6c505411fa8160d3208bc6e910265c64b70410b8022151c1c540d580220e2a03bc235169d01c61fc8186801f62ec00780710309003e5d48c9d1b9a04040078077022d003e64e8ba900ee33c40078dcd0202035404084ff2a32490a06ad8bb0cda01c469a820b06da2b7203bc071008e34d2038cc9d075200e4038800f1c2603545d4811f010201dcacc407180e2003c7098d5f023e0204377810a81ab035407cc3a9007103560388d5f001e384c6f386fd023e54648e488a10ff20eb416b807114b601e48fd4071801e047c1d48e1319e21b2417e8de72a321bf4a1291c905ae226445087cf0fb6549c9058b0f175208b412e82771606307a007c123317603e406a8ba90eba32740388d350d1202041048cf11b9a368c38f949514aa56644748dc305f60c0417f840107ee003ca84839d27fa203c2be868102fa1e2c466937d183d035606a873d027633c207cd8bb0eba379c07c81f12756061c28f8dcc81f362ec34480810eba01c45d4820919e204c401c4071808e1d7c39e8cf101f23814038818b01022ea4104cc9d1b9a1c2452640f98b56) (ReplayFast.packedGroup 6 0x587a1a9c67b14dd0d460098d04869f04246e7434d801e22447034349b1825b9a159d6dd15390a1e37594e484173ddc60d4129816e6272028c1d7045500ce4b8800b83c605f438e949510e20d24007867d069a002c0c3863912c209fc2b9835311c211a4232938d09a204a2005c033069a03b433e949502fa078c1a4828700a2099c3fe826b06da082c005403383c605f438e94951026219442c800f013e00cc37d85d10d065ad4a7282b30d5d0a1e1a681e302fa1c74a4a881311320d2415c88e1050e119493b8bed261a15f41349429013d0d361a488cb04ce05f4a4a835103c60d321a4c355010205f4a4a871d03c6221c8de867d06921a0c04f834f25990d563408349810205f4a4a81e306910d4e0be86810d0661f404f435181223742066d39f04bd0146484836902fa525438e81e30cfa0144409820b113209ac14e80cd2b090d3e22b94f705390d363fe826a86935be414e400b80161bfa0f1c66f001d070626b827e8017002c14e410b8d161c1c70040cd86ea0decb6a826680a30334bf1867d06d251ec4658eff04da0704c4d8051021507060e080cb00d20ba4007826d0cfa1b842e988cd013e2254278846d030e199c2609832819b25c4465834d0cfa02a4116800f04da0704338836925ea5adc340846f275e4d4c0c38349253e459c03a918f019a28ec0f186010c1e113a1a6c22d001e1b842e988cd013e0dd48ff8076869319f4054826d2d6e626c028876703661574c614341a62a1de4a8b41c184fe003c13d81c10d1207bc38e8b7b046a0d94147433f8c72061a083c10702b101b66158cd319aa2f34a2a88550fae01b219ec6df2f4105fe5e095ed188d017e02f817f17710c2637f89f92f964e62180d0d3216e17d486b40d9a77a05f2062c7db0f9e482c784928a80ef05f40f7830902420c040db867521b100061be837f06ea13fc0b392fd0286452c96e84b30e7e0eac358834d018a203c000878b01b1000e00180768673000cbd8400f8006003a0e0c003038105de00181768667000cba6432f80065bb20e2c003038904e6001813880b7000c02d43238006385204fc003013d080e00182028303000c0c0430980065ee2180c0032c450bfe00197a683db000c0f642f7800621d2179c0032de10bb6001970085d7000cb5342e980065662173c00320b90b8e001985485b7000cbd542d98006621a16ac00322a10b4e00196ae858f000caaa42c5800659d215dc0032ad50ae6001896a856b000c6da42b180063382151c0031bc10a760018c84852f000c657428f8006362a145c00317ed09fe0018c6a84fb000c6ca42798006367a137c003166d09ae0018c4a84cf000c61b425f800631e212cc003180909160018c18847f000c5f2422f80063092114c0031a7907be0018daa83c3000c67b41db800637ba0dec0031c1906de0018dd48363000c664418b80062f4a0c1c00319ad05f60018ca482bf000c5b4415980062d72090c003175d047e0018c0e822f000c5e240ed80062d3a06ac003173102c60018b8c80bb1dac44391b5240a0172056c0ff29b9024e1ac94ee80c70c0c0c140118aee094a001c0110162018c77680ad0126000c3748643296621e444087cf0fb61fe4076811f01aa045c04081211f06204a090c0b10006018c0908cef30c232ac172895a824302b42ba864301260dc40018063241608fc1168d332dee53644ad857d05ae291a08bc0110006190ca598877226221ec05880630dd2062c8718da51b425a1c68340d586e215ec042948d01aa510411e8045008205f41dd40ed8022000c32194b310ee44c443f876f10f21f3c04980b1015a018c04880ed022e04840de8cef13f2578466e41218006018c37f8c9b2bc2320208bc7db0f9e024c00880b1015a018c679805d193d03b600880b100c6150411680ed19e6482c64f40ed815a024c04886430162000c03180ed022e06f437f9851193503b604980b1015a018c66381bd18cd035633e85db206e09ac0ed960e8127004405880631dda024c43c86e902be204a058c011015a0dac00180470b1e02c433e88cb04da051c03c9565288247ecaa6972d1df64ac45a4949b2bf502c60238aa2815b004403180ad008e3bb432180032c9e056490c80b1171214845ca40b1812621e43e7804700c602c46698121241502c603185212e0e3372056c063016202b445a40b18126018c0768ab7012603b443c87cf02b2018c8e897072fc22d9404988790f9e190c0ac80d504ea018c47e8b5b241608bc05840ad81aa5b541ba836904da024c44087f900c6000c33e88c90d0240dc8a482d7075a02b469941a788f63afa0acc0630022327c38e80031936024c44087f910f6035437480ad06ea5b5408f931d18ce023c59c40d58022000c031815901aa2f04a9a8c9a81ab05645518643000652cc43c87cf034e2d2c031800304623074341804717a25c1c06a41a78c86000c0319397034e54d40238bd0834f011c67741598c86000ca5988790f9e018c64f97e119820c4a08bc9f9022e33ba099c2df05ca2f8a08bd851198d035603197131801028e2e98347014602cc137916280a30da41768ac9071205641b040058cfa174c13396cd0d1e0b52001c011000a01441228003060625bc002830705f6024c43c87db0f9e21ec2e981170102062c06a8d75061a0c3c11680f50a82164473783710216)) (q (ReplayFast.packedGroup 6 0xce8a4821905f100ae08284ee803f009c1819319003e5f8c01580e3008200f2015c01f23f609b41b495652fc608b4b6a83032632541433e800f004e00ac18f8efb10722be403185d30eea00cca208163071a01dc174871d301500ae00f91fb04da0da4ab280330056488409c402b803e5f8c11691fb06064c641b4826d2a0a5b5433e800f004e03a4194973d007a0114513820305d2091c2e9864b0eea3ab4c05401f86064c6413683692aca5414b6a867d0152003c013802b006601f400a808300ea5cf417491650236301c1c586df0cce0614260976103120b3c00f407d804e00ac181931904da0da4ab2867d015200f407880e901862fe4aa6403d86064c6413683692aca541433e80a911820874aa68af9018500ae181931904da0da4ab2867d0152009c01e80150056056c03e8089014a054203ec67d015200f40158303263203c400a826902b65b540a1837504da0da4ab2950500fa459423186670982132c04d8577058e05142a68835113e5d4c0de409b8cfa02a41348793081e192cb8b403d84da009c1b4803d01763504777403d860609b4b6a831f0cfa091c460803d0135080e077838d0931045e7b681871edd015e01c8dd10e42023c2e986eb022e078c10189bf00ad08e6596800e8383090c6e8418981a602bc19c82eb0d8905660ac81010305047e163979281a7078c035c18101a601ac135829701b30ae49cc406b86be15e4a4a806b01a606248a58181023e0bb438f837b06860ae406c411f8e3e1c943fc87390e6a047c1d681e102fa0b7464b822e83135254035818106be060c0c781b706f6047a069c57906be1c7ca4a87250ff221c43b7872b0e120624069818f015e2cfc90740d38e5615e41af871f047207040c49495110e46f4035873503024ad422b986b013e034c68d82f7290d034e8a581430e3e21c43b791cb039a096c069829684b7537400d80f5064e4f2a0e0c70904be1bfc13582c5152906262bd857906be1c7ca4a8887237a01ac11c825b256a115c0e084750e6a61ac13b8189064507060e086fe84ef1cd433185cf127e003a12dc4d7015d0626340871f0d16062404f423986be1c7ca4a87250fae06042bd827f03623b0c007411f910a4d5c38f88872262221435f823880d7096c2bc835f0af601ac13c857f04f901ae338872b0afa1c243aa8375292a15e41af871f0e6a060439c806b023e15fc68d89f9192e1bfa08fc35f0e3e1cd40c08739053a0ac464b817480d71c7c39287d7110e481408f857f1a360a64035824504ee454a08fc29d02ea047c1708f3684b715e40a2835e84731cd411c87470d025e120fcc30305c21fe43e581f884af0ffc58b420b8ba6015a0fcc7952249071626389bc8303009c0b5c047007105464de883881bf0ffc06f40618dbe1b8446e838e804f25c41b58181012215e401398c302aa0544b6a809306ae19f40b581c5073201848fd922126962304aa6870b0186095c1c841c58cfa009c1f597e2830306041af815506d609b4a31829b06c2019c1c58acb0ecd0606c6181bd028606040078145054650e49098909013d06060078181038a06f438e86eb2aed07160a181bd25fe115c33e804702d506060a181bd038a0c0c2c0828f268220d444f81810e16174c12341c584da19f4042857b042e4f1c3b381f9041506f60de81b70a3a076a0c4c63101d5058eb9e816301422d344ba8038815702d405280ab0985023e0c4808f013e003c0fb81c5046a520a0e2c00f013e071408b97e502f907163ba864b0312080c11d811705be07146b583c104b5062600782e90312027c0fb861f076d062604f818903ee003c04f82e90eea080c496864b109a219411d9483022e0b7cb008d6b06020dba0c4c00f03ee1a04827868303110c068ea809f0eea0ee41dd845304064c2c18043bba4964dbc927861530710ee6925936f249e49ec1dc861508a90ee69278263005a0ee402396ca8773493c1318ba72a9d06260c4817c876f024419bd49500a106260c4822e85b7268c57640038006003a0fbc1f701ea0cdc9f2417b82f62a1a0fbd1d503ee0b6a1b7c0c104fd07de07a81f68577097c118825883ef42440fb857906de06748ea805b1a623b5a06fc6eb01bd0ae600782350016080a0bbc62312b21dd20a2c2bb037a15fc0ed40ed81de0e34040405181da078c019800b04ce05dc135937b0fe2014415c970d07010146005802304fe03b401982670e4205dc1359881237a15f402886ff050205143c8829c8573273437f417782ee002c1408dd082ef002c15c977b0066099c39081e3110e46f40bb40238066099c390800b01da078c44391bd076e089c077825f028a008c9a043b78066099c0f183b701da4dec3f886ff139a09aa1dbc00b0066099c39080ed03c60ae42bb875d0502023c135829d0a0250b42be8709070249b4707837514ba262a1d9c42f08310ec62178416830f10dc0c343ab8a72061a1d4c4db030d0e862968186873714940c343978a62061a1cac645030d0e4e2a385a88723151c28441638a8e058a040c56b01010e3e2b68080871b11a4040438b88da02021c4c55f01010df6237808086ef1674040436d8ac602021b3c5550101056e0ad808082ab055404043638a0a02021afc5750101075632381d485670c0c159414788b6051a03cc45b154d0186030807886b31d6c34e43558cde) (q (ReplayFast.packedGroup 6 0x3e02b800e8047009c6e8400b804e002c01380030082089ca4a857b0045009e04f8047004e056401c803c808f011c0014039800607dc542800e804f000c01380410ebe04ea013c02703c60362013c0030072024401382ec8073060401c822f023a078201cc769001d007e0f6800e8007000c00f823f00a201640af818f00ba08a438e803880bb08fc0ba80390e3e0a0428e8d1a80730f44007401f80a2016400182d503c6537414b8971003d000e01c800300a201640f1801f0cfa0b9c02e812105b2041a02ec05103c6000c00f82e700ba01ac08086ef111a209439287d711d25c1c3668239036101ae02886ef03c6000c00f82e70e4a1f5c02e8101111a20943d0867d11d24f3403586cd07ea003c095949909ce080a035c7d7003e016403a851d0101000e02c806b00061c7c1408ba4800701640358051008211cc39e805d0dde078c39287f9000609bc170893d245608c437787250fae482c037400392e201ac02c80510dde078c39287d7000601da035c05100ba078c0808dc30f3653741fa809b0202010433d871f05020e3407784a100d24c44a67814313f2518c01c405d80ba01ac116807d00820e7c15d407d80d6017400f82ba80d70b9402e805100b202c437781e300d606dc00f871d04b21c940108f3702e2358c3fc87cb01f60dfc1c183b480d71bbc0f1897104b201ac39280210ff21f2cb3683b480d71c7c3638281061a02bc3e781d72bdd017602c80510162060c390805d036e0b9439086ef03c63cdc38a8375015e0e0408f828080a3097c376805900a201f202ec18f00b202c40f194951b8a097a02cc05d008201ac0f181b703de0164117818103c204740be405985c6007c0f0817d29ba03d49cc80ad04520dc40698aeb06f20b9c02c87f902460ed40e681a3033a01a40a18d2f0422007c173827501a6059c14d82610ece003c3de85ab176a1ea426c81dc80d702ec0c081e3292a01ac047818a80d7060402e804103c602f40c1871d00b21f5c035800a817b017402080d300160dc406680bd06f62baa066c0bd0176060402e804101a60a3c13f81b105160dec1b8829b0ece03340e6951f155503361bd8a03125e050c07a80ff315e016a05ec71d064502ee0c080bb04d6047414b40bb830202ec0f1871d00ba0b8479b837b05a606c4007833301bd02ee0c0826704be5b643fc871d03c60162047c7fd047d017601c808f292a02ec0f1805d001502ee007818104ce023c1739884811f06040b380bb052e2b94047837104860604176408f8306525439e81e30316023c170826708e6204c49e87f1245608c4037c1a910e2066c01091410512040c15b80bd00de0e143f2877281772b9405d807d06e2070205dc1e3292a00e402ec72100b902a61c6849e811f1c7c14082ec81030a8c15880d5056a076cbf6817480ef482c0ac831280eb0ce40b040538216023a020c0770b5602a458d82e900a6537403b85ab05d2014c390808104f6135ca4a8813108602ec2be85b5039a01d40588887240a21c43b780410ebe05a41a5837527fa1a0435882d72f1102ee9c7804080eb01dc28e8074810301dc2d58b1b0efe010203ac0530e420ba4a4a829d0ed646d4035c283001d010603b85ab04f6010403b84d700a602a417e82e90b561c84a4a8887237a471407a808100ea0ad491a8a6b19fe050c5d281cd00d501d604080530e425254174807701520bf48e2804109ae21c43b78709001e04dc03a87290e6a1cdc33e8b3f15d60bfa040c18f00a61c84a4a82e900ee1dac8da80a9241601040078075046e19f411f404180ee01040c7851d02e9010602982e90e4201dca4a87250ff2010404089cd0161020602080770152014c390949505d216ac3b591b52e0e2e92020c07709ae02a402982e90e4216aca4a8887240a21c43b788170e1202042be822b039a02ec020801b04b6120c0a180690696460459f40bb80a6525403b87210b5602042be822b039a0ba426b80a9110e4814438876f0e120104035814306da0d2c6978b3f04ba1ca43a4866680d70ba403580530e42525403b88710ede1c24be7819d04b21cb4403408185d201ac03b84d700a602a417e8721292a1c943fc88710ede205c38480bb238a03d406681430102115c9768069033206840e6872d167e0eba066c0530e42525417480770ed646d4054920b045a221c90288710ede1c241a58d2f06ea2cfc12e87590d024df4358825905ae0be205dc2e900d601dc26b8053015216ac3909495110e48143b591b510e21dbc384920b045a02ec0a1834b1a5e0dd459f825d0eb21a049be86b105ae0be419740bb8e42020422b801b10b902a6066807780ee1bfc029809f8e42026ec42800e80ef01dc33e875d0502026c383868b133a174c9eb986b067a43ec0e7409b8eba01dc006833700a60bf404f8a49001d01de01c80a9013601da054c6ff01375dcc047407d81f209aa03bc2450462014c174939880a7014c0b580530362099c0c58231001e0bccbe083ff0305014e4b881b105d2099c37780532ee2208c0c184ff00ee27e43ae800d02b208e203bc18304ce1bbc02981b10cfa003c03ac71f07fe095c42e986d013d014e33e8971001e0a0417481b104ce27e41798053031a0d7c0ac8a8480a7099c11a829726d6014a031c37d005d010607a8dd1030200f617681e329b9001e95c80070649) (ReplayFast.packedGroup 6 0x251202fc06b00be000a0bfc06b02fd004e009800283a7074c001413380d604ca167c06b2e490b261ad80028297052c00142c786ba000a00ec01d0005025e04b8002858b01ac8f142c180d60fb215dc06b17b5024e0358092857301ac9c042b780d6529a15ac06b303d07560ea800285630d64001428580d60a12152ca8d00050a8e03583dc827b01ac09e429d80d60b2214cc06b10a50a5e0358a2682bb01ac0ae42918c52000a147ce7300050a2e195800285072c94001428180d64b0213fc06b316109f603595f284f701acc33427980d63c0a13bc06b24d509be035849084d701ac77d4269b036000a133c06b315509860358eda84bf01ac911425b80d6626212cc06b28c1095e03598a484a348dc001424780d65232122c06b121d090e0358ece847f01aca2b403f80d600fa11cc06b16bd08de03593ac845f01ac6a5422b80d63552114c3510005089e035968c837701ac0dd421d80d654c210cc06b1765084603588aa840f01acb96420580d60a42101d76d00050806b97800283ef01ac5b541ef80d62b3a0f6d6c90005078eb03800283c301aca6341df80d65a420eed6510005076eb498002839f595400141c1ac6a000a0dec06b2b4106dea788002836301ac95841ad80d648020d4ce9b0005068e38d8002833b45cc001419b80d60dca0c7c71300050636388800283171d6c00141898ec2000a0c2c7030005060e0358b66830301ac0c7417d80d634220bdc06b1a0d05de0358b2a82eb01ac103417180d608020b5c06b040905a60358ad482c701ac539416180d62b4a0afc06b15b1056e0358c4882b301ac62641558c8e000a0a8c06b05e1051e38c8002828b1c5c001413f80d62f8209dc06b1a7504e60358bc8826f01ac656412d80063dbcbb18f351ec609547c68647025a000cbb1936905420a9419d81950219030e19d80028087115403593810086039c061412fa766098a096c06b05ca2eca091cf930005041e4ac800281b701ac06d407580ea041c03b866f1711041e03a8107015e19bc00185790ec219cc14d8c0080eb041c057807500d6000c7b7861b258215e43b0818f05ca1c4cb0d96c880eb044408f8074824360dc001411f80d6054c0c7411d80ee2e0a088c0771711042e03b8a76820f3dbc03a800306761c74083988515f5041e001833b0b561c742948105b10a2c1a081c30325fa050c9ba815481f3000c19d8f6e80eb01d407c85350a5231ba07dc06b02e903e60018f6f0676123a071c06b2579037e7a582511f1901d637f800301be01d47b7833b091e038c078c003072a0b9433786b510ce1ed405f83ab01b25cbc5dc40e3891e0eac63a40df800601d43b08a8d02ee037c2bc96c90b8607342be82e501c613e464d40e385ca19bc92b40df800601ac06c8f6f067604343b08a8d02ee01d439e82e501be4fa464d902f0d065cb481a40df85ca1c7433786b52aa2219203ac06b00063dbc19d848f031e61341d5800300d61d845468c49188e05dc03a40d980ee2d0a06ac06b05ca05d2069c70500050336001806b060e00a4382824d06625a8cb4a40c19122000a05ec4cb0d3102ee24b819081670eac09680ae8163565400140ad80d60b2409f409f80d608ec66082c905e23ca204ec06b0476330416482f11d21026e05786ff1c0e0246095833f23dd0206035818f18ea0d3c9f4892f19a501f60df800300d6352ca9880130ec208041c9809d071a5c4203bc06b000601dc0c7807d01224ee419d80af03ae0b944e680810fde6214898839b30420d3caf08dca812301f403b8091015e0144035818f139a1fc40978afa8123000c03e801301222c043b48afa807b0e54338803c812301dc1d0800300d601f407d818f03a2004c08696552b2a024404d9651293e139ca989161267e1aa4047409b9b1a1da46c3409180d603ec0c781d10ce2023e03586ef031e511454287f126560d3a03ec08f00fa123a047c06b0006063c17293b9067602bc0eb94450ff202040a78c74810301ac745886b1d3d01f6035818f05ca07444d487f118ea0b04337863b30e61c749b58c2b011e25c4bcf40779b6201f40578c6f00d6000c0c780131b6e1c743b093b915ee08d407d81d10fa2008403b8ccd0cea2fec0988d8080fb01ac001807d031e075c040833b1122023e035818f18f604bca23408180d619bc0c781d70b561bac102810d0102023c17283870e2a3a240bd897105e1023e035818f03ae396c1c3408198f6284c542407d80d61c740c781d7070d01deaa995ee80eb19bcb5a4073825620fa037c6fb0dfa0152035d1d50005017619f89fa80b701cc37f4059ab3e13ba000c00323aa34b400089f929ba0dec2c3876d2c6d000669686ed0e3a28fc18180592c6e305c4388725110e4714170893d0ede1fe489891bd0d820ed41ba800102aa4bf202cc3031a5a1bb438e80590e4a00843fc935880b334b42c38085028e0444116952e80af22649028ab0808f011cb4d8b1c808f1614023405385ca2b62028c529153d011e2c08b048083000c8ea820506320c5c76b8026807b0304a4340398dde0ea40ef40278006475417880238006475410281ac803f098c067400f9716002e05991d68007009c005817d04be525400181e3053a13f47aa800f0046148c41181f700b61434a01801e801f009c0fa825e8017002c01380030082003c13380531ba1)))) (q (q (ReplayFast.packedGroup 6 0x13347b7808b00123db41ef80a50e823a94879889911360abc426804d0a1e02ac0d6832d05f6216c2f882150f1a0eca055d89b1dfe176c07c404d818e0abc1ef806f009a03ec02a83b10be22004401880b05ea1e2c22e845f049e0dfc2f184771da23772052c511030e0152045c0d3028a03040158037001e015c26384c1016a029405b87290e5a4e2439580b1006612649f5849f093610140ba80e114ae491c19880cd01d20c2a007c0d3028a015c0a3802b006e1cac39481170afa003c270947301165722007c1170afa015c13580b100663d04055800901aa115c87b800f099d02ae02b802b083e00dc06981450e5200cc0608e57015609b41629480822f015c1358117097a13247b782092219045e02b80a50182045c162812502364432092c02b022e030402b82c5014a0494270811b2b91049602b826b014a02c40198f41001e3dbc08d8208822f034c0a2805704d61ca405880332902198c05ec45708c6002202bc0d3028e00ac02b84471eda00cc015803701a6051c02b8447022e02f47b88511041e015208bc02b006e03041038116817b02c401980c12d2d015e02b80bd022f034c0158037028a1cb43948033018249f4af19305053d02f602b80bd005600cc81b8d2101f31efc11e40bd81a600ac01b809b828a1ca4060809a80af034c0158037028a1ca4060805701372dd41314057818200ac01b82070066033c1fa820f005600dc058805500ae380c28e8dca80af00ac01b80550162034c0a2801700de1ca40a386230066034c02b946706ea19bc37588850ed2099202bc66f0e3a1da492d89911b5a056c02b8c34805702c404d802a815b06140ce8155028a0624056809b84d6095c7b781e124fe03e2019c09b0066097c13592528067026c05e80d3028a1cb43948032817b034c0a380b126d24d140aa802a8137034c0588145028e1ca4396938901364da40aa86090056097c1358125022d026e9c482a9054e097c13582c3024a4d9ca028f6f02aa03e200bc017013609ac12f8037018202c42d380bd194604ec7088e0b0cde62140a985ad1d5102f606080b1017a045437f8c870a3a31ea05ec0b1018207aa04dc0b10182026c00b825707523dba00bc017015b06140ce8155028a01660c4802a802f016431180c1002e328c09d8e1105ca19bc74f981280b3030400b81a31c16015428e8dd2802f04bc05e80170182053402c8d21041e51041668129016202b49e393dd045605040fb8f1a8253005c33e9441018213443df8b490252115c0588017018200249e3822b039216cc78d412f829a016405b812f1a4105369b480d3028a1cb43948033002d01660608059029a4d8414e8cc1217d07ae1a68de90a3a0d3a05ec0b10055016669080590182617405e8f6f01f21efc11e80170436087c33e954c80b3294c7ba820f00b23d620e4c6ff022a381a02cc0d301620514394872b0d4a3dbc22385a300b102b60608f6f048613bc979803730ba005c0a6817b088e083c6d48ca31c2204ec3388152801f13bc01b8f6d0bea003c2888054802f030411d8cc10159003e060800e801303041558009001f4c947b84009818200ac01b8f6d05560afc7b782e3002e3d0415782d105ce474c0f59105001e131416c85a70012072482942e7a21a440c32a865b0cbe583a168c0c1005600dc15f80170016443475291030caa197c70f80c101a60cb40a283050e5a45246ff82bb053a14543b840178182005c00582d12219005e01b9369049a005c01480d3028a051c39482712a6d0b8e7b780c1005600dc7b682ab0d4a0afa16cc0c1215a42ac00584c504a35b3c12885a6857f43c487984c523a64c9400781eb2d9e169c7b790a721ee43bc0e482bf00124122155cf6d005600dc060851100aa035474f90f1030e3dbc97984bb30ba544487b90a70b5e1a0c6f1418781f616b437f8d8f1bc619c4318868301d503567b6851101a905369b4936101a60be40a2403782aa0672015c02b030e01540a6864d1ee500ae0c281450e561ca40ce80370c0600ac7b78d451eb100de0c281450e5a1ca40608037250e03e47b7989507de13bc24982ab1eda3dc47ac82d58a220aea167c6670cd61ca436c814484a30724128427181824da455e82d101a60894b0787290289016625e8a6300b107ae005933e83c300d47b540379eda00dc7b541db818608ba0c3c1f5073602ba0bdc0d3028d00960148025002e23041388664821f1bb437780d881f3061c7b640df81be3d72072d6370611037e01b8f5e815303bc0544065862e0192021c31703d5007e7758f6f003e03e414080df02f6010c0c797ff019e17f40728609091602cc7bd82db1e6a3d2c1278f6303c2043a06fc01f01f23bac0ed80df019d076e775801f01f25ffa0bdc01f01f23bac0bd97ff019e062408694eb0af25aec2e1417b83125ffc067817b0e6a170ca75929082f706242458185031e033c3048f4b1e6a093c7b18151021a0dc40ed410f8916043c95f8f7b1ea20b6a06fd4eb0851025604a834e80e30604095807102f5010e00f8f6f031a0e547c6401f80863bac7b780c31e963dbc245810d29d63cd406f824f031a3d8c0a881c327de09ac0aa801e825b098401d90c680d70b3c01d40439dd604b47b7806b1ede0c5c0618155008501ae161824d01864a32029c06b00a5044e03586108007044c00142d380d6) (q (ReplayFast.packedGroup 6 0x24061848f05f608b4017830c806f00240db81a9000e197404580c3248a004c0b5805f1dae0024009806d0316030c069848f02162a1c5268a790a3a29ea003c009006e022c01480c30506001c5d3878f00ad001e0048029006e022c14182fb036e030c92285c500da5ccc009816b00be001c046810f00e60e3476b802f129e0c3464c93e8805f002403680c3150e1c84ac99186800f00240178029006e022c14182fb036e030c922857d002605ac02f818b01a6001c12f8041255e01cc22b806301060a84116830d1dae1f3408591bd2569018e00480c30016556459494b10a95010600481b70026034c0c5800704be028438f802f003200a401b808b05060bec06181230c9a06a40e2935d1df219a43df82a10cda002c0398b29238900be0048029006e022c1418305036e030c92285c500da5ccc02f80130316034c11e8063000e029c050825f005e350404482a10081018e046806700c502363348735071d022e004802901a60c1c1208334806f00240d480c3002605ac036805f0052034c36f86e1066a4b1c01b82832882002c34986530cb60e3c39c82d302a22ca40ae901f2036093c80c40738012030c009848f0dfe14d406c406d801200a406180d306060e7414881a9066a19749a8405f8012030c086822900120234039818b054a030c086801301ea048c31180e500be022c0498dff29ba01b4543409386be094c0ca80988117017c04680f50e3e022ca6e802104622ec2045c009011a004c072873d018619bc04595b880bf0024046801300e60394061810d0246062c02f857b04a6065404c83a70125026633d838d2bce02a202fc0090186123c046801300e603940c582a50246188c6ff805f0e4201b629a806c80bf00246ff80c3091e122402f40938012030c24784890e3e017e0bf853500bd023600480c3021a09a40c5829b29d601cc2458197057a034c15293ef06e231940d89395019d022e29a834e80e7002406194eb021a004c0c597ff00e6033c12b84ef01be070c059826080e7048c0c580d303aa4e52016d20f02c500a6004812301860c6c0d48abd251a00240698123063606a455e81af036e01cc1148f95044a088401680290026030c1c8838906ee0d9c3348737037901ce004831b0642034c09181a9157a06bc0db8f330186004c0b581a52e8e0894110820d005a00a41c8800b071219a433e815102ba2ca4809901d203e403c81080dd068a0ab40a440378012062c069831d038e00da037c0090026030c13c81d304ee0662035c009018601aa034c0090186123c3dd8a8680c3483c11c40378026062c01b405b8e3a00f2008c077021a043c008815101b6016c0e88e5b076a55ec3fc8523029e32040e883b50fe21e640bc80690f9e0624be98313075608b49d597e330c1016e004825f04d60544140848f00c2564c6e194dd150e2a141b4829705662bc477580cb034d0046004801300ee04341408e6300de0044247805b039a0184ac9955106ca370c4328c9905b62c8c0e789e5163d01862478013031215dc0fe81dd150e253c03087cf2abe2c8a02dc189296a0ed454387f10262564caa8401180de04347318077021e074480f822f043a01cc81481d1002606241da87f10f321f3c410955102f20c4c33680691aea004402d8293071a20e2039c1d11cc608b41da87f90fe21c943cc952d057a407c00981890cda06cc113902d0a4619bc151406f821a01dc11d90290076148c04c405badea0eac1fa97ae8017043413a800b00b601bc0a882e11cc6022c0398076811708ec5a5902880e719cc0e895512bdd01be24782750016016c16e810d02a2398c452405b8016060402c848f00b60584009815f0e3a2292030c12100e5016e28e80fa80b3060429180fa8017002c03082dd04ea043c530805902a25fec318806f002605ac02d82c703b23a22037ca61021e140c5094059891e08c416e8275021e0544bfd86310a06284c16380591d21018613a806102a208ec247823105ba3a44109406185be09d49f487a50c7609bc0aa83ab0232036202cc2750475015e004810d02a20c0c18b823b009a123c130803b150e07fc74893e904722ca4538816f2eb50136004810d0606066c18b8319060a3b5c0b5821d04e6013433d828a809b043476b808d05de2ca40ff4037800e06da019c077171d00ae1bd8218804b03ec12d81ef1725005e1b8867f010a02e2007c12b2f81002e11c811301fa0602004c0ad02f6188c01b82711eea002c056800909a2003c00b871d0d0604cc74e93310ce65c8a005c00f02a100260078009030a06740aa814502a20162004c02b0012002c20f800f0476034c0a2872902a2395c9b48d208017034c04d4009801e02c40a88f6f0012009400590f3001e034c0a3803305be0c42005c0b10182002c1284033801e08ec06981450e5a030405880e52f960c0c6a490ce804b003c11d81510b5a5f2c86682d5217d00260078151001200cc01280d3028e09c401bc00f047605446904025860602dc06981450e5a1cac39480b101820094126832d099e198c167832501260182019c0b10179002605b80d3028a1ca4058800f02a200cc823835308ae0022019c0c1058a034c0a28729028e003c13884c7260a5204111400f802e1c74060803301a602c47a08145028e188c015803700de015c05a84a504d6003c34084c10996) (ReplayFast.packedGroup 6 0xc0208025006a007c7b1850b22c201d40e98094800700240618003001a00540aa810d01b6002c0218023091d000e00480c3007e003400a8155021a036c005804316520064001404380120054006803f0aee063401285c30cfe01f201fc009001a030c0b5402d80ee2cba006c009002a05540168aef031a070c4c480c32ffe00fc959800c807f0024061815104c203ca016c01502aa00940678603230a5512012c01502aa00b40688dd90096102406f804109de00fc0f880250026055431180430756564c64c80530e3a462a021c15507560a12020c2e500e100fe004801502aa00b40ed9270806f036408f8110805b0024016803f018600da016c041002a19b401686030c1206140aa89008083002400a934d09a2188c0e6804104763ca492b82188083009400a815503ea0aea01fc009002a06340e1402d81a200540aa868d29a600b401f81e9006f043401b403f8cf6174c1a3818514ba3ac40f380a30be500de004801502aa03443469207031a534c8b581bb0406073410e800b184e0034076848f0216000c03c8a8702e600be53e8769150500b6004867b0ba60d1c00a818d030a079410b81c315c500ae003871d0139005e1af829a802b002400a8185031e0624396872b0e52030c13c938902d60adc015802d047e021400b848b034206e4274402d801200ac0c2818f0312030c0b580150e5a09f4229845508424f849a993ef00fe04f2015c009002a030c0c2818f031209e40b5827b002e02cc20482db15b60e5488b402585ca060200ac009030a063c0c480c31b5e00240c2818f0312030c0b5821103be0adc3948123002a055c2eb845308a209f406884850326101c93280e3156a24847418838802b00240c2818f0312048c06181df244a05ac00a8009030a063c0c480c303be05ac10882b708aa09f4068926501c6309c0c280250dc6171497e971d2ba100a60288535020a31ba012c0090476054401240158012054411d8015004b010c4dd4015801206140c7823b0886054406181890e5a1cac09180e7007e0054130803b025a411486490290b5a011c25585130369005600480c3030a063c396872b0312039c01f823b088605444e08f2d207637f2006c009018605540068151002a002c011cb2900333b841d58266802b00640048015004a003411d8151031a001c06986e30046027c0148ee5066a0924302821700f60bbc293802b176100a6004800d0476054401440238012003411d8151004600a618d8048804700240128155018609ec27181e501a20054006823b02a2063400380d31dca0cd4125942b13a6309ca6482ef04890066004800d047605440328048802b00240c6800d004a08ec0a88029002a064424a8022802b002406480c3053208ec0a8818d01a605ac043804d058205c42bb801500320cd40df989f00ca3164b584029819202ec774402582aa00346ff823b02a200a40aa84090047033c3048048801b00240aa818d004a030c006822f24e2034c20480cf004607341d5802c804b070c012402d8012030c06c808102320602012c3ab07420472006c009004a0634006402989a20eac1d08db1023e31ba013c1550c060a54067402582aa02ca011c30303e5001e0148007130e0024003812301a6075430181ab062a06a2003c0090026030c011848f00da2a1c17e87210dde001c0c580d3004a09a4165802f241632642b7828502d22a5458c4025801201b40618023150e123cadc8c3a8047008c00981cd00da009437f853518ea06046158721070d009601280ff030204d408440258012001c01181cd0186004c13c802504d2017c01481ff045a009c084866f011d009e03680130a6a27e42c39398804b017c014802501fe08ec0ff40258026048c311818104ce0ed43f89475301a0422011c007004e001c02f80291dae008c03780250a89009e02f80291dae008c0378f15004b002418e81b70186510492240238012030c69840078012017c00980c302d6001c18e8ed70012001c061848f00da2a1c17e86ef06ea008c116830d0f9a1f3c90287f1005a468401280ef005d0096004800706ea030c247806d150e0bf4011822d061a1f3490287cf0fe200b48d0806902860c5415883a3074a004c0858037071e0d8c0128d5d019e009c9bf84e8806f0024061810b091e01b454382fd004608b418687cd237a004c0c580d308ae00dc52692b514f215fc53d40378012030c247806d150e0bf4011822d061a0e34013c0090186123c377802e804b048c0c592870892011411d8411033e19fc05440238012001c18a82b101860e8c18e8375002600a40138023036209dc06783f5004a00dc030805708ae01041c680090186042c0368a87091e004c0c580d3104e2934027823914f244ac981920e80c319fc0204057800e0e8c13b81b1093e0106004800705ae030c24786ef00da2a1c1ba8041005e253a020c0090186042c24786ef04720404c598a74806f1cd439c82d2804b002403680c3150e123c12e828d040a162c06287f100c1001e00480c3002605ac02f8029035206dc00382cd0cba022c9228ed7021600dc91e82771e2a07fc012851d009d00de004806d018606dc0d480070cba022c922801302d6017c32f80d3059a00a414185c503965ccc01b838f1dae2a1c390873901de043c0918623008205ac8c9816d05ae29ecb3d8a748083))) (q (ReplayFast.packedGroup 6 0x82a00cc0f51402005e0068f3c801f005400380110016004c00486ef05ca00f44528017001e08041cb8d9c802f30845fa802917a240c49144015b10a004a008c00b00260024377801f0c46005438e8017002202bc01e80391b0e003c6004011802e1c740058579003219cc0088c008033007c2bc800900260b9431186ef051d005e3b48012802b04641a74005800a005a008c0050535003e00281c28017002c003800d001e044400980090dde0eac578805b1645003e008800f02220eac0068a7c8023002400782e502220eac1cb800d0222004c080800900222c62007c01d000a003c004801300063c1426880150cde00da00ac235003e188c09597c8801f007c3118013001208d400780af07520592005c013000e002c3b48032801702440094009800a007c004866f001606040008013002a04ac0aa8019042e006c09b4019803e00240c0801502560554000801301ee060a00ac0050026002411a801f0c4619bc0058181000229c42f388550fae00540aa8137042e532c0c1401580260024005866f003e188c11a85e710aa1f5c00e8003002a08d418980f51402003411c4015800a007400180090cde007c3118013046a179c42a87d70f9629c400584730302054411d8313020203fc00a8139042e05da00ac18105be0a2484f83970061002e004801f0c460604005812b23de004a005c01f0c460604000801302aa035c0be4001804a0004004c00d00b205a2000c00d002600240128015000e008400c800b00020d3c29a8e068003001438e86fb0d06000405781d92286334c0fd8d87000a063c311867101d5000607f85350001002e00c800b004a2e8c088851d1729006600a800b001200941008007175617a45b0837506f600645ad4021804a002c53e80130bd200240038b230d061c74002876301d6070cac9400b85ca00340038167021a01dc0098101004a17a4008816b046e407c10390270d06008c59140098012002c0068009005a004c0128b35020204fc13f8151021a2a4c008816b107500260038009004a30840038009053a0544009823104763ca2004c02700121a0c38e802500260034015837b04fe00bc07f8020805f007c311802500261bbcaf48a928043007c31181510476004c38e8f2904622ec429a8021029619b4075402b8d061bec687874305ba226444d8a930f9e213c07f830f06261b2c12a94c4804f00243418025002604fc10c800d02d203fc00f862307c100260c08683004a17a40138c0119a60b7465080088053001410b4027a36e0602002c005003d009608a8012803b193400f4013802631d4006848f0a463202009c01f0056007401381550026027466082871945004e0158151003e1bac01780130dfe0c441198024804f00d40138035025600bc00e802b00862f1a00ec01f0c4600ac01782e50cde00d401f801d02aa1c74375886900521a0c2bc800b178500761cb83ab003900fe38e866f005e0b9400f86230dd60a3c014c02f0e3a19bc172801f0c461bac0144035805619bc0a8823b005e0b9400f80050c461bacbcf80d91d2200a42d58579050e31dc00182a5003a07b426880f0805719bc01782e500561c7400f86230dd621a4337802b0dd600bc3408683006a1ff4337802f05ca00ac38e801f000a1bac8a983751e9230a461a82a5007900d601586810cde00bc172871d003e001437581c30ffa454c01f83751e922cea015c035003e00ac311802f0dd60b9433781c1058e1b0ca1740358056007c01a8155005e328ca1a8855109a1fe443283550d02483c1ba8f49126230e2015c01f000a001c63d83ff18da011401a815519461744337802b0c4600fca7f8b51045a091a022c71f0e4203bc0fe8c38807f19bc00f80050c461bac0179331070e13440e681d7007d00d60038035075631ea021c33f00ba513405f404182aa007a01fcf050dfd00d6006848e805f003402c848e80570b940ac400b801a002a014d5410dfd009e00983970dfd009631182c905c2604200fc00d000e0094247801f02be1da40b4401f805600a400f8107004e122c123402b820e007c00380252eba123cadc8c7f150e0dac0178035164600acc42403585c21c74392957b00d607e2017ca930ed22a62014c0252b26001c247802902be05a438e8c990c76602a014c025002a564c00f80072eba123c01f80291646156c0a940298e3a0b9479b88870ffa62141ba91bd150e2bec08181e31631009e33f808506e215ec500825903420ad415b81df2882212c5b78c26803f0094085848f004e0404014810d000e5d740058a8515262c8c0b4828511a61c74008816b046e409480f957b072a1d8c12f86a703ce13a400f4029804a564c08580072eba123c069800b004e0404a6e8a87150a078c591816916322a4c38e8340804f00942478007005d00261b58008804b009400380d303c6009c63d8523190d009e01386fe804b041c01a8029004a1c7429198851bb900fe00a81e2806b00a408380ae805300942d580278e3a049c0144021a8b658dc0104025800e00946db80d303c60142012c007020e008e29185351bc500661b483488013025c004401585020022006c0c3001100160c68008800700240018025002a055420480cf0c12003400c8f5d02a2458415c826b13ee001200cc00d002a055401280030812009c7bd86a51f010036004801502aa) (q (ReplayFast.packedGroup 1 0x2c7a001c00b000e000c38e871f000a0272001c00f002a007400880030016004c00486ef007a006400980ff002e003400f862300261bbcadc8a930076) (ReplayFast.packedGroup 0 0x6002400980010082001409a8dcb0a460152002c135001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36784 : (runProg 6 (evenMask 217) (s36784,get4 s36784 0) p36784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h28 h30 h44 h46 h56 h64 h68 h84 h90 h91 h106 h107 h114 h117 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36784 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,Z7025,(R u1 Z4 1)⟩,⟨Z805,(R Z4571 u106 106),Z805,Z805⟩,⟨Z1730,(R (R Z5271 u106 106) u114 114),Z1730,Z1730⟩,⟨Z2644,Z5837,Z2644,Z2644⟩⟩,⟨⟨Z291,Z3864,(R Z7356 u28 28),Z291⟩,⟨(R Z1098 u30 30),Z4749,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1949 u46 46),(R (R (R Z5384 u90 90) u107 107) u114 114),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2825,Z6269,Z2825,Z2825⟩⟩,⟨⟨Z459,Z4103,(R Z7751 u28 28),Z459⟩,⟨(R u57 Z1245 57),(R Z4867 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2095 57),(R Z5592 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3045 121),(R (R Z6761 u4 4) u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z682,(R Z4387 u107 107),Z682,Z682⟩,⟨Z1569,Z5010,Z1569,Z1569⟩,⟨Z2404,(R (R Z5708 u106 106) u107 107),Z2404,Z2404⟩,⟨Z3388,(R (R Z6862 u4 4) u68 68),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3708,Z7073,(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R Z4614 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1794,(R Z5302 u114 114),Z1794,Z1794⟩,⟨Z2665,(R (R Z5954 u4 4) u68 68),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z320 71),Z3886,Z7408,(R u71 Z320 71)⟩,⟨Z1123,(R Z4788 u90 90),Z1123,Z1123⟩,⟨Z1975,(R Z5410 u90 90),Z1975,Z1975⟩,⟨(R u56 Z2884 56),Z6502,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u91 Z522 91),Z4226,Z7846,(R u91 Z522 91)⟩,⟨(R u91 Z1375 91),(R Z4892 u114 114),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u44 Z2245 44),(R Z5623 u107 107),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6788 u4 4) u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z703,(R Z4429 u106 106),Z703,Z703⟩,⟨Z1595,Z5034,Z1595,Z1595⟩,⟨(R Z2449 u107 107),(R Z5738 u114 114),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3458,Z6916,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3757,Z7197,(R u65 Z69 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4650 u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u44 Z1835 44),(R (R Z5343 u90 90) u107 107),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u56 Z2683 56),(R (R Z6018 u4 4) u68 68),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z338 7),Z4002,Z7513,(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),(R Z4820 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),Z5531,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2941 57),(R (R Z6715 u4 4) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z598 u68 68) u108 108),(R Z4263 u90 90),(R (R Z598 u68 68) u108 108),(R (R Z598 u68 68) u108 108)⟩,⟨Z1447,(R Z4941 u90 90),Z1447,Z1447⟩,⟨(R u44 Z2261 44),(R Z5654 u107 107),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3232 u64 64),(R (R (R Z6808 u4 4) u28 28) u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4452,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1643,(R (R Z5202 u90 90) u114 114),Z1643,Z1643⟩,⟨Z2500,(R Z5767 u106 106),Z2500,Z2500⟩,⟨Z3527,Z6959,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3824,Z7302,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1046 u53 53),(R Z4692 u114 114),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1899,(R (R Z5364 u90 90) u107 107),Z1899,Z1899⟩,⟨(R u117 Z2764 117),Z6126,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4058 u90 90),Z7637,(R u65 Z415 65)⟩,⟨(R u56 Z1197 56),Z4841,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2057,(R Z5557 u107 107),Z2057,Z2057⟩,⟨(R u121 Z2962 121),(R (R Z6737 u4 4) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z649,(R (R Z4292 u90 90) u114 114),Z649,Z649⟩,⟨(R Z1497 u125 125),(R Z4982 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2334,(R Z5675 u107 107),Z2334,Z2334⟩,⟨(R u126 Z3302 126),(R (R Z6833 u4 4) u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z785,(R Z4531 u114 114),Z785,Z785⟩,⟨(R u1 Z1675 1),(R Z5241 u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2582,(R Z5800 u107 107),Z2582,Z2582⟩,⟨Z3595,Z6987,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,Z7034,(R u1 Z14 1)⟩,⟨Z809,(R Z4587 u106 106),Z809,Z809⟩,⟨(R (R Z1759 u106 106) u114 114),(R Z5278 u107 107),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2649,Z5845,Z2649,Z2649⟩⟩,⟨⟨Z295,Z3874,(R Z7361 u28 28),Z295⟩,⟨(R Z1102 u30 30),Z4771,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1955,(R Z5390 u90 90),Z1955,Z1955⟩,⟨(R Z2851 u53 53),Z6307,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z477,(R Z4190 u90 90),(R Z7761 u28 28),Z477⟩,⟨(R u121 Z1279 121),(R Z4871 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5603,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R (R Z6766 u4 4) u68 68),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z687,Z4396,Z687,Z687⟩,⟨Z1581,(R (R Z5015 u106 106) u114 114),Z1581,Z1581⟩,⟨Z2418,(R Z5712 u106 106),Z2418,Z2418⟩,⟨Z3425,(R (R Z6867 u4 4) u68 68),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,Z7084,(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R Z4619 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1815 u107 107),(R Z5329 u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2669,(R (R Z5970 u4 4) u68 68),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z325 71),Z3975,Z7439,(R u71 Z325 71)⟩,⟨Z1127,(R Z4792 u90 90),Z1127,Z1127⟩,⟨(R u7 Z1984 7),Z5513,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u56 Z2894 56),(R Z6559 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z547,(R Z4231 u114 114),Z547,Z547⟩,⟨(R u91 Z1386 91),(R Z4921 u90 90),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u44 Z2249 44),Z5627,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u126 Z3201 126),(R (R Z6795 u4 4) u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4434 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,(R Z5045 u114 114),Z1606,Z1606⟩,⟨(R Z2453 u107 107),Z5746,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3472,Z6921,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z88,Z3764,(R Z7238 u28 28),Z88⟩,⟨(R u91 Z958 91),Z4666,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1856,(R Z5347 u90 90),Z1856,Z1856⟩,⟨(R (R Z2713 u114 114) u120 120),Z6054,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4014 u107 107),Z7519,(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),Z4826,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),Z5540,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),(R (R Z6719 u4 4) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z625,(R (R Z4274 u90 90) u106 106),Z625,Z625⟩,⟨(R Z1469 u30 30),(R Z4945 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2310,Z5658,Z2310,Z2310⟩,⟨Z3245,(R (R Z6812 u4 4) u68 68),Z3245,Z3245⟩⟩,⟨⟨(R u71 Z749 71),Z4466,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1650,Z5222,Z1650,Z1650⟩,⟨Z2504,(R Z5773 u106 106),Z2504,Z2504⟩,⟨Z3533,Z6969,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z247,Z3829,Z7332,Z247⟩,⟨Z1054,Z4708,Z1054,Z1054⟩,⟨(R u117 Z1905 117),(R Z5368 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6145,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4068,(R Z7649 u28 28),(R u65 Z424 65)⟩,⟨(R u56 Z1202 56),Z4847,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2069,(R Z5566 u114 114),Z2069,Z2069⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6741 u4 4) u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z653,(R Z4307 u90 90),Z653,Z653⟩,⟨(R u126 Z1535 126),Z4989,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2344 u125 125),(R Z5681 u114 114),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3326,(R (R Z6838 u4 4) u68 68),Z3326,Z3326⟩⟩,⟨⟨Z791,Z4551,Z791,Z791⟩,⟨(R u65 Z1695 65),Z5247,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R (R Z5806 u107 107) u114 114),Z2613,Z2613⟩,⟨Z3610,(R Z6996 u28 28),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,Z7048,(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R Z4595 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5285,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2657,(R Z5856 u114 114),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z302 7),Z3878,Z7375,(R u7 Z302 7)⟩,⟨Z1106,Z4777,Z1106,Z1106⟩,⟨Z1962,(R Z5396 u90 90),Z1962,Z1962⟩,⟨(R u117 Z2865 117),Z6359,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4203,Z7798,(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1312 u28 28),(R Z4877 u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u44 Z2194 44),(R (R Z5611 u106 106) u114 114),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3115,(R (R Z6773 u4 4) u68 68),Z3115,Z3115⟩⟩,⟨⟨Z692,Z4403,Z692,Z692⟩,⟨(R u91 Z1585 91),(R Z5021 u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2429,(R (R Z5719 u107 107) u114 114),Z2429,Z2429⟩,⟨Z3445,(R (R Z6883 u4 4) u68 68),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,Z7127,(R u1 Z40 1)⟩,⟨(R u20 Z875 20),(R Z4627 u114 114),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1819,(R Z5333 u90 90),Z1819,Z1819⟩,⟨(R u56 (R u20 Z2673 20) 56),(R (R Z5986 u4 4) u68 68),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z3986 u90 90),Z7460,(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R Z4798 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z5521,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u56 Z2902 56) u64 64),Z6594,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z573,Z4246,Z573,Z573⟩,⟨(R u91 Z1391 91),Z4929,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2253 44),Z5637,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u126 Z3205 126),(R (R Z6799 u4 4) u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4440,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5194 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2463,(R (R (R Z5755 u106 106) u107 107) u114 114),Z2463,Z2463⟩,⟨Z3506,Z6926,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3780,(R Z7255 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z974 20),(R Z4675 u114 114),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5353 u90 90) u106 106),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6099,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4026 u114 114),(R Z7529 u28 28),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),Z4830,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,(R Z5544 u106 106),Z2030,Z2030⟩,⟨(R u121 Z2949 121),(R (R Z6724 u4 4) u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z631,(R (R Z4279 u90 90) u107 107),Z631,Z631⟩,⟨Z1475,(R Z4951 u90 90),Z1475,Z1475⟩,⟨(R Z2320 u46 46),(R Z5665 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3258 u125 125),(R (R Z6817 u4 4) u68 68),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z770,Z4483,Z770,Z770⟩,⟨Z1654,(R Z5229 u114 114),Z1654,Z1654⟩,⟨(R u57 Z2509 57),(R Z5781 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3566,Z6975,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z270,Z3833,Z7337,Z270⟩,⟨(R u117 Z1067 117),Z4737,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1919,(R (R Z5374 u90 90) u106 106),Z1919,Z1919⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6158,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4083 u106 106),(R Z7691 u28 28),(R u65 Z431 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4853 u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2078,(R Z5575 u114 114),Z2078,Z2078⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6749 u4 4) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z673 u30 30),Z4370,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1546 126),(R Z4993 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2377 126),Z5688,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3341,(R (R (R Z6845 u4 4) u28 28) u68 68),Z3341,Z3341⟩⟩,⟨⟨Z797,(R Z4557 u106 106),Z797,Z797⟩,⟨(R u65 Z1703 65),Z5253,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2629,(R Z5817 u114 114),Z2629,Z2629⟩,⟨Z3615,Z7004,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,Z7068,(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R (R Z4600 u107 107) u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z5296,Z1788,Z1788⟩,⟨Z2661,Z5899,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z316 7),Z3882,Z7390,(R u7 Z316 7)⟩,⟨Z1114,Z4783,Z1114,Z1114⟩,⟨Z1971,(R Z5402 u90 90),Z1971,Z1971⟩,⟨(R Z2876 u120 120),Z6395,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z515,(R Z4218 u107 107),Z7815,Z515⟩,⟨(R u91 Z1370 91),(R Z4883 u114 114),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2207,(R Z5617 u107 107),Z2207,Z2207⟩,⟨(R Z3121 u108 108),(R (R Z6782 u4 4) u68 68),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z699,Z4419,Z699,Z699⟩,⟨(R u91 Z1590 91),(R Z5027 u107 107),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2437,(R Z5726 u114 114),Z2437,Z2437⟩,⟨Z3452,Z6908,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3752,Z7176,(R u1 Z44 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4644,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1824,(R Z5339 u90 90),Z1824,Z1824⟩,⟨(R u56 Z2678 56),(R (R Z6002 u4 4) u68 68),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u71 Z333 71),Z3996,Z7501,(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),(R Z4816 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z5525,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2937 57),Z6666,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z593 u68 68),Z4252,(R Z593 u68 68),(R Z593 u68 68)⟩,⟨(R u91 Z1427 91),Z4936,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2257 44),Z5645,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u126 Z3209 126),(R (R Z6804 u4 4) u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4447 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1637,(R (R Z5198 u90 90) u106 106),Z1637,Z1637⟩,⟨Z2484,(R Z5761 u106 106),Z2484,Z2484⟩,⟨Z3515,Z6931,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3786,Z7278,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R Z4687 u114 114),(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨Z1873,(R (R Z5357 u90 90) u114 114),Z1873,Z1873⟩,⟨(R u117 Z2755 117),Z6110,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4046,Z7613,(R u1 Z389 1)⟩,⟨(R u20 Z1187 20),Z4837,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u56 Z2046 56),(R Z5550 u106 106),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u121 Z2955 121),(R (R Z6732 u4 4) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z641,(R Z4286 u90 90),Z641,Z641⟩,⟨Z1487,Z4971,Z1487,Z1487⟩,⟨Z2325,(R Z5671 u106 106),Z2325,Z2325⟩,⟨(R Z3263 u125 125),(R (R (R Z6829 u4 4) u28 28) u68 68),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z777,(R Z4519 u107 107),Z777,Z777⟩,⟨Z1658,(R Z5237 u106 106),Z1658,Z1658⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5791 u107 107),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3589,Z6980,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z287,Z3859,(R Z7343 u28 28),Z287⟩,⟨Z1079,(R Z4742 u107 107),Z1079,Z1079⟩,⟨Z1928,(R (R Z5380 u90 90) u106 106),Z1928,Z1928⟩,⟨(R u62 Z2792 62),Z6209,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z450,Z4091,Z7715,Z450⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4861 u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2082 u120 120),(R Z5588 u106 106),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3021 57),(R (R (R Z6754 u4 4) u28 28) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4376,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1556,(R Z5002 u106 106),Z1556,Z1556⟩,⟨(R u126 Z2390 126),(R Z5696 u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3382,(R (R Z6856 u4 4) u68 68),Z3382,Z3382⟩⟩,⟨⟨Z801,(R Z4564 u106 106),Z801,Z801⟩,⟨Z1723,Z5267,Z1723,Z1723⟩,⟨Z2635,(R Z5826 u114 114),Z2635,Z2635⟩,⟨Z3619,Z7020,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,Z7026,(R u1 Z5 1)⟩,⟨Z806,(R Z4582 u106 106),Z806,Z806⟩,⟨Z1736,(R Z5272 u106 106),Z1736,Z1736⟩,⟨Z2645,(R Z5838 u114 114),Z2645,Z2645⟩⟩,⟨⟨Z292,Z3866,(R Z7357 u28 28),Z292⟩,⟨Z1099,Z4750,Z1099,Z1099⟩,⟨(R Z1950 u46 46),(R (R Z5385 u90 90) u107 107),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2830 56),Z6271,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z460,Z4114,(R Z7756 u28 28),Z460⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4868 u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2097 57),Z5593,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3046 121),(R (R Z6762 u4 4) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z683,(R Z4388 u107 107),Z683,Z683⟩,⟨(R Z1574 u27 27),(R (R Z5012 u106 106) u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2407,(R Z5709 u106 106),Z2407,Z2407⟩,⟨Z3390,(R (R Z6863 u4 4) u68 68),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,Z7077,(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z4615 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1797,Z5305,Z1797,Z1797⟩,⟨Z2666,(R (R Z5958 u4 4) u68 68),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z321 71),(R Z3939 u107 107),(R Z7424 u28 28),(R u71 Z321 71)⟩,⟨Z1124,(R (R Z4789 u90 90) u106 106),Z1124,Z1124⟩,⟨Z1976,(R Z5411 u90 90),Z1976,Z1976⟩,⟨(R u56 Z2885 56),(R Z6550 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u91 Z531 91),Z4227,Z7852,(R u91 Z531 91)⟩,⟨(R u91 Z1376 91),(R Z4893 u114 114),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u44 Z2246 44),(R Z5624 u107 107),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u62 Z3181 62),(R (R Z6791 u4 4) u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z704,(R Z4430 u106 106),Z704,Z704⟩,⟨(R u91 Z1597 91),(R Z5036 u114 114),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2450 u107 107),(R Z5741 u114 114),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3469,Z6917,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,Z7199,(R u65 Z70 65)⟩,⟨Z917,(R Z4651 u114 114),Z917,Z917⟩,⟨Z1845,(R Z5344 u90 90),Z1845,Z1845⟩,⟨(R u56 (R u20 Z2684 20) 56),(R (R Z6022 u4 4) u68 68),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4010 u106 106),Z7514,(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),Z4821,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),(R Z5532 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2942 57),(R (R Z6716 u4 4) u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z599,(R Z4264 u90 90),Z599,Z599⟩,⟨Z1459,(R (R Z4942 u90 90) u106 106),Z1459,Z1459⟩,⟨(R u44 Z2262 44),Z5655,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R Z3233 u64 64),(R (R Z6809 u4 4) u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4462,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1644,(R Z5203 u90 90),Z1644,Z1644⟩,⟨(R Z2501 u108 108),(R (R Z5768 u106 106) u114 114),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3528,Z6964,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3826,Z7314,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1049 u53 53),Z4703,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1900 117),(R Z5365 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6127,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4059 u90 90),Z7641,(R u65 Z418 65)⟩,⟨(R u20 Z1199 20),Z4842,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2058,(R Z5560 u114 114),Z2058,Z2058⟩,⟨(R u121 Z2963 121),(R (R (R Z6738 u4 4) u28 28) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z650,(R Z4295 u90 90),Z650,Z650⟩,⟨(R Z1498 u125 125),Z4983,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2336,(R Z5678 u107 107),Z2336,Z2336⟩,⟨(R u126 Z3303 126),(R (R Z6834 u4 4) u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z787,(R Z4532 u114 114),Z787,Z787⟩,⟨(R u65 Z1689 65),Z5242,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2584,(R Z5801 u107 107),Z2584,Z2584⟩,⟨Z3596,Z6989,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,Z7035,(R u1 Z15 1)⟩,⟨Z810,(R Z4590 u107 107),Z810,Z810⟩,⟨(R Z1760 u106 106),(R (R Z5279 u107 107) u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2652,Z5846,Z2652,Z2652⟩⟩,⟨⟨Z296,Z3875,Z7364,Z296⟩,⟨Z1103,Z4772,Z1103,Z1103⟩,⟨Z1956,(R (R Z5391 u90 90) u114 114),Z1956,Z1956⟩,⟨(R u117 Z2862 117),(R Z6311 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R Z487 u90 90),(R Z4191 u90 90),(R Z7766 u28 28),(R Z487 u90 90)⟩,⟨(R u121 Z1280 121),(R Z4874 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2151 44),(R (R Z5608 u106 106) u107 107),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R Z6767 u4 4) u68 68),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z689,(R Z4398 u114 114),Z689,Z689⟩,⟨Z1582,(R Z5016 u106 106),Z1582,Z1582⟩,⟨Z2423,(R Z5715 u106 106),Z2423,Z2423⟩,⟨Z3427,(R (R Z6875 u4 4) u68 68),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3725,Z7093,(R u65 Z32 65)⟩,⟨Z859,Z4621,Z859,Z859⟩,⟨(R Z1816 u107 107),(R (R Z5330 u90 90) u106 106),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u20 Z2670 20),(R (R Z5974 u4 4) u68 68),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z326 71),Z3976,(R Z7447 u28 28),(R u71 Z326 71)⟩,⟨Z1128,(R (R Z4793 u90 90) u114 114),Z1128,Z1128⟩,⟨(R u7 Z1986 7),(R Z5515 u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 Z2897 56),(R Z6562 u28 28),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4232 u114 114),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u91 Z1388 91),Z4924,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2250 44),Z5630,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u126 Z3202 126),(R (R (R Z6796 u4 4) u28 28) u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4435 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,(R Z5046 u114 114),Z1614,Z1614⟩,⟨Z2454,Z5752,Z2454,Z2454⟩,⟨Z3500,(R Z6922 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3775,Z7245,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z961 91),Z4667,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1865 u108 108),(R Z5350 u90 90),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6079,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4018,Z7520,(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),Z4827,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),Z5541,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2946 57),(R (R Z6720 u4 4) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z626,(R (R Z4275 u90 90) u106 106),Z626,Z626⟩,⟨(R Z1470 u30 30),(R (R Z4946 u90 90) u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2316 u46 46),Z5661,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3246,(R (R Z6813 u4 4) u68 68),Z3246,Z3246⟩⟩,⟨⟨(R u71 Z751 71),Z4467,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1651,Z5224,Z1651,Z1651⟩,⟨(R Z2505 u108 108),(R (R Z5774 u106 106) u114 114),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3534,Z6970,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z267,Z3830,(R Z7333 u28 28),Z267⟩,⟨(R u117 Z1056 117),Z4730,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1909 117),(R Z5371 u90 90),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6146,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4071,Z7665,(R u65 Z427 65)⟩,⟨Z1210,Z4848,Z1210,Z1210⟩,⟨Z2071,Z5567,Z2071,Z2071⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6743 u4 4) u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z654,(R Z4308 u90 90),Z654,Z654⟩,⟨(R u126 Z1536 126),Z4990,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2345 u125 125),Z5682,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3327,(R (R (R Z6840 u4 4) u28 28) u68 68),Z3327,Z3327⟩⟩,⟨⟨Z794,(R (R Z4554 u106 106) u107 107),Z794,Z794⟩,⟨(R u65 Z1698 65),(R Z5248 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,(R Z5809 u107 107),Z2619,Z2619⟩,⟨Z3611,(R Z7000 u28 28),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,Z7053,(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R Z4596 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5286 u114 114),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2658,(R Z5862 u114 114),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z307 7),Z3879,Z7378,(R u7 Z307 7)⟩,⟨Z1107,(R Z4778 u114 114),Z1107,Z1107⟩,⟨Z1963,(R (R Z5397 u90 90) u114 114),Z1963,Z1963⟩,⟨(R u117 Z2866 117),(R Z6362 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4204,Z7801,(R (R Z492 u90 90) u106 106)⟩,⟨(R (R Z1314 u28 28) u30 30),Z4878,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u44 Z2196 44),(R Z5612 u106 106),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R Z3118 u108 108),(R (R Z6776 u4 4) u68 68),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z693,Z4404,Z693,Z693⟩,⟨(R u91 Z1586 91),(R Z5022 u107 107),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2430,(R Z5720 u107 107),Z2430,Z2430⟩,⟨Z3446,Z6889,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R Z7135 u28 28),(R u1 Z41 1)⟩,⟨(R u20 Z877 20),(R Z4628 u114 114),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u44 Z1820 44),(R (R Z5334 u90 90) u114 114),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u20 Z2675 20),(R (R (R Z5990 u4 4) u28 28) u68 68),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z330 71),(R Z3988 u90 90),Z7482,(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),Z4813,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R Z5522 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u56 Z2903 56) u64 64),Z6622,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z575,Z4247,Z575,Z575⟩,⟨(R u91 Z1392 91),Z4930,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2254 44),(R Z5638 u114 114),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u126 Z3206 126),(R (R Z6800 u4 4) u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4442,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5195 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u44 Z2472 44),(R (R Z5756 u106 106) u107 107),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3509,Z6927,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3782,(R Z7256 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z977 20),(R Z4676 u114 114),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z5354 u90 90) u107 107),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u117 Z2746 117),Z6102,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4028 u114 114),Z7550,(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),Z4831,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2033 56),(R (R Z5545 u106 106) u114 114),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u121 Z2951 121),(R (R Z6725 u4 4) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z632,(R (R Z4280 u90 90) u107 107),Z632,Z632⟩,⟨Z1476,Z4967,Z1476,Z1476⟩,⟨Z2321,(R (R Z5666 u106 106) u114 114),Z2321,Z2321⟩,⟨(R Z3259 u125 125),(R (R Z6818 u4 4) u68 68),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z771,Z4484,Z771,Z771⟩,⟨Z1655,Z5233,Z1655,Z1655⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5782 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3568,Z6976,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z284,Z3837,Z7338,Z284⟩,⟨Z1070,Z4738,Z1070,Z1070⟩,⟨Z1924,(R (R Z5375 u90 90) u106 106),Z1924,Z1924⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6162,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z436,(R Z4084 u106 106),(R Z7694 u28 28),Z436⟩,⟨(R (R Z1231 u84 84) u120 120),Z4857,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2079 u120 120),(R Z5576 u114 114),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3018,(R (R Z6750 u4 4) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4371,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1547 u90 90),Z4994,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u126 Z2382 126),Z5691,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3372,(R (R (R Z6846 u4 4) u28 28) u68 68),Z3372,Z3372⟩⟩,⟨⟨Z798,(R Z4559 u106 106),Z798,Z798⟩,⟨(R u65 Z1704 65),(R Z5258 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2630,Z5818,Z2630,Z2630⟩,⟨Z3616,Z7006,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3679,Z7069,(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R Z4602 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,Z5297,Z1789,Z1789⟩,⟨Z2662,Z5907,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z317 7),Z3883,Z7391,(R u7 Z317 7)⟩,⟨Z1115,(R Z4785 u90 90),Z1115,Z1115⟩,⟨Z1972,(R (R Z5403 u90 90) u114 114),Z1972,Z1972⟩,⟨(R u56 Z2879 56),Z6471,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4219 u107 107),Z7817,(R Z517 u27 27)⟩,⟨(R u91 Z1372 91),Z4887,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2215,(R Z5618 u107 107),Z2215,Z2215⟩,⟨(R Z3123 u108 108),(R (R (R Z6783 u4 4) u28 28) u68 68),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z700,Z4420,Z700,Z700⟩,⟨(R u91 Z1591 91),Z5029,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2441,Z5730,Z2441,Z2441⟩,⟨Z3454,Z6911,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3753,Z7179,(R u65 Z66 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4646,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u44 Z1826 44),(R Z5340 u90 90),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 (R u20 Z2679 20) 56),(R (R Z6006 u4 4) u68 68),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨Z334,Z3998,(R Z7502 u28 28),Z334⟩,⟨(R u7 Z1146 7),(R Z4817 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R Z5526 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2938 57),Z6685,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z594 u68 68) u108 108),(R Z4259 u90 90),(R (R Z594 u68 68) u108 108),(R (R Z594 u68 68) u108 108)⟩,⟨(R u91 Z1430 91),(R Z4938 u90 90),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2258 44),Z5646,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R (R Z6805 u4 4) u68 68),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4448 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1638,(R (R Z5199 u90 90) u107 107),Z1638,Z1638⟩,⟨Z2488,(R (R Z5762 u106 106) u114 114),Z2488,Z2488⟩,⟨Z3519,Z6934,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3787,Z7295,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z4688 u114 114),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨Z1893,(R Z5358 u90 90),Z1893,Z1893⟩,⟨(R u117 Z2757 117),Z6111,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4047,Z7615,(R u1 Z392 1)⟩,⟨(R u56 Z1191 56),Z4838,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u56 Z2047 56),(R Z5552 u107 107),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2956 121),(R (R Z6733 u4 4) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z644,(R Z4288 u90 90),Z644,Z644⟩,⟨Z1490,(R Z4973 u114 114),Z1490,Z1490⟩,⟨Z2328,(R Z5672 u107 107),Z2328,Z2328⟩,⟨(R u126 Z3291 126),(R (R Z6830 u4 4) u68 68),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z778,(R Z4520 u107 107),Z778,Z778⟩,⟨(R u1 Z1663 1),(R Z5238 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5794 u107 107),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3591,Z6981,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z288,Z3860,Z7347,Z288⟩,⟨Z1082,Z4744,Z1082,Z1082⟩,⟨Z1937,(R (R Z5381 u90 90) u106 106),Z1937,Z1937⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6213,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z452,Z4095,Z7717,Z452⟩,⟨Z1235,(R (R Z4862 u106 106) u114 114),Z1235,Z1235⟩,⟨Z2083,(R Z5589 u107 107),Z2083,Z2083⟩,⟨(R u57 Z3029 57),(R (R Z6755 u4 4) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z679,Z4379,Z679,Z679⟩,⟨Z1557,(R Z5003 u107 107),Z1557,Z1557⟩,⟨(R u126 Z2394 126),(R Z5697 u114 114),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3384,(R (R Z6858 u4 4) u68 68),Z3384,Z3384⟩⟩,⟨⟨Z802,(R (R Z4566 u106 106) u114 114),Z802,Z802⟩,⟨Z1724,(R (R Z5268 u106 106) u107 107),Z1724,Z1724⟩,⟨Z2640,(R Z5827 u114 114),Z2640,Z2640⟩,⟨Z3620,Z7021,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3647,Z7028,(R u1 Z12 1)⟩,⟨Z807,(R Z4583 u106 106),Z807,Z807⟩,⟨Z1739,(R Z5275 u106 106),Z1739,Z1739⟩,⟨Z2646,(R Z5841 u114 114),Z2646,Z2646⟩⟩,⟨⟨Z293,Z3868,(R Z7359 u28 28),Z293⟩,⟨(R Z1100 u30 30),(R Z4768 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1951,(R (R Z5388 u90 90) u107 107),Z1951,Z1951⟩,⟨(R u56 Z2833 56),Z6273,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z462,Z4115,(R Z7758 u28 28),Z462⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4869 u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2126 121),Z5596,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z6764 u4 4) u68 68),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z684,Z4391,Z684,Z684⟩,⟨(R Z1579 u27 27),(R Z5013 u106 106),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2413,(R Z5710 u106 106),Z2413,Z2413⟩,⟨Z3413,(R (R Z6864 u4 4) u68 68),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3713,Z7080,(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R Z4616 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1813 u107 107),Z5312,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 Z2667 56),(R (R Z5962 u4 4) u68 68),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u71 Z322 71),Z3955,Z7431,(R u71 Z322 71)⟩,⟨Z1125,(R (R Z4790 u90 90) u107 107),Z1125,Z1125⟩,⟨Z1977,(R Z5417 u90 90),Z1977,Z1977⟩,⟨(R u56 Z2888 56),(R Z6557 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4229 u114 114),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u91 Z1377 91),Z4896,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u44 Z2247 44),Z5625,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z6793 u4 4) u68 68),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4431 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u91 Z1598 91),Z5040,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2451,(R Z5742 u114 114),Z2451,Z2451⟩,⟨Z3470,Z6919,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3762,Z7204,(R u65 Z71 65)⟩,⟨(R Z943 u27 27),Z4654,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1847,(R Z5345 u90 90),Z1847,Z1847⟩,⟨(R u56 (R u20 Z2685 20) 56),(R (R Z6026 u4 4) u68 68),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4011 u106 106),Z7515,(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),Z4824,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),Z5535,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2943 57),(R (R Z6717 u4 4) u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z609,(R Z4265 u90 90),Z609,Z609⟩,⟨Z1461,(R (R Z4943 u90 90) u107 107),Z1461,Z1461⟩,⟨(R u44 Z2263 44),Z5656,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R Z3234 u64 64),(R (R Z6810 u4 4) u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z746 71),Z4463,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1646,(R Z5206 u90 90),Z1646,Z1646⟩,⟨(R Z2502 u108 108),(R Z5769 u106 106),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3530,Z6965,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3827,Z7320,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,Z4704,Z1051,Z1051⟩,⟨Z1902,(R Z5366 u90 90),Z1902,Z1902⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6130 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4060 u90 90),(R Z7646 u28 28),(R u65 Z421 65)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z4843 u114 114),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2061,Z5564,Z2061,Z2061⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6739 u4 4) u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z651,(R Z4296 u90 90),Z651,Z651⟩,⟨(R Z1499 u125 125),(R Z4985 u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2339,(R Z5679 u107 107),Z2339,Z2339⟩,⟨(R u126 Z3306 126),(R (R Z6836 u4 4) u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z788,Z4535,Z788,Z788⟩,⟨(R u65 Z1692 65),Z5245,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,(R (R Z5802 u107 107) u114 114),Z2585,Z2585⟩,⟨Z3606,Z6990,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,Z7036,(R u1 Z16 1)⟩,⟨Z811,(R Z4591 u107 107),Z811,Z811⟩,⟨(R Z1761 u114 114),(R Z5280 u107 107),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2655,Z5852,Z2655,Z2655⟩⟩,⟨⟨Z297,Z3876,Z7365,Z297⟩,⟨Z1104,(R Z4774 u106 106),Z1104,Z1104⟩,⟨Z1957,(R Z5392 u90 90),Z1957,Z1957⟩,⟨(R u117 Z2863 117),Z6325,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4199,(R Z7767 u28 28),(R (R Z489 u90 90) u106 106)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4875 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2161 u46 46),(R Z5609 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3071,(R (R Z6768 u4 4) u68 68),Z3071,Z3071⟩⟩,⟨⟨Z690,(R Z4399 u114 114),Z690,Z690⟩,⟨Z1583,(R Z5019 u106 106),Z1583,Z1583⟩,⟨Z2426,(R Z5716 u106 106),Z2426,Z2426⟩,⟨Z3428,(R (R Z6876 u4 4) u68 68),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3733,Z7119,(R u65 Z33 65)⟩,⟨Z864,Z4623,Z864,Z864⟩,⟨(R Z1817 u107 107),(R (R Z5331 u90 90) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2671 56),(R (R Z5978 u4 4) u68 68),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 Z327 71),Z3982,(R Z7450 u28 28),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R Z4794 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z5516,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z6563 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u44 Z553 44),Z4235,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u91 Z1389 91),Z4926,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2251 44),(R Z5632 u114 114),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u126 Z3203 126),(R (R Z6797 u4 4) u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4436 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5049,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2459 44),(R (R Z5753 u106 106) u107 107),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3503,Z6923,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3776,Z7247,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z966 u84 84),Z4670,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5351 u90 90),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6081,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4022,(R Z7524 u28 28),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R Z4828 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),(R (R Z5542 u106 106) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),(R (R (R Z6721 u4 4) u28 28) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z628,(R (R Z4276 u90 90) u106 106),Z628,Z628⟩,⟨(R Z1471 u30 30),(R Z4947 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2318 u46 46),(R (R Z5663 u106 106) u107 107),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3255,(R (R Z6815 u4 4) u68 68),Z3255,Z3255⟩⟩,⟨⟨Z758,(R Z4478 u107 107),Z758,Z758⟩,⟨Z1652,(R Z5225 u106 106),Z1652,Z1652⟩,⟨(R Z2506 u108 108),(R (R Z5777 u106 106) u114 114),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3563,(R Z6972 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z268,Z3831,Z7334,Z268⟩,⟨(R u117 Z1058 117),Z4731,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1911 117),(R Z5372 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2772,Z6149,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z428 65),Z4079,Z7673,(R u65 Z428 65)⟩,⟨Z1222,(R Z4849 u106 106),Z1222,Z1222⟩,⟨Z2074,Z5570,Z2074,Z2074⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6745 u4 4) u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z657,(R Z4311 u90 90),Z657,Z657⟩,⟨(R u126 Z1541 126),Z4991,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2346 u125 125),Z5685,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3333,(R (R (R Z6841 u4 4) u28 28) u68 68),Z3333,Z3333⟩⟩,⟨⟨Z795,(R (R Z4555 u106 106) u107 107),Z795,Z795⟩,⟨(R u65 Z1700 65),Z5250,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,(R Z5810 u107 107),Z2620,Z2620⟩,⟨Z3613,Z7002,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,Z7056,(R u65 Z21 65)⟩,⟨(R u1 Z827 1),(R (R Z4598 u107 107) u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1773,Z5290,Z1773,Z1773⟩,⟨Z2659,Z5868,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z308 7),Z3880,Z7383,(R u7 Z308 7)⟩,⟨Z1108,Z4779,Z1108,Z1108⟩,⟨Z1966,(R Z5398 u90 90),Z1966,Z1966⟩,⟨Z2868,Z6390,Z2868,Z2868⟩⟩,⟨⟨Z500,Z4211,Z7806,Z500⟩,⟨(R u91 Z1368 91),Z4881,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u44 Z2197 44),(R Z5615 u106 106),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3119,(R (R Z6779 u4 4) u68 68),Z3119,Z3119⟩⟩,⟨⟨Z695,Z4415,Z695,Z695⟩,⟨Z1588,(R (R Z5023 u107 107) u114 114),Z1588,Z1588⟩,⟨Z2431,(R Z5723 u107 107),Z2431,Z2431⟩,⟨Z3447,Z6895,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,Z7166,(R u1 Z42 1)⟩,⟨(R u20 Z879 20),Z4631,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1821,(R Z5335 u90 90),Z1821,Z1821⟩,⟨(R u20 Z2676 20),(R (R Z5994 u4 4) u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z331 71),Z3994,Z7490,(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z4814,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),(R Z5523 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u56 Z2904 56) u64 64),Z6633,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z578,Z4248,Z578,Z578⟩,⟨(R u91 Z1393 91),(R Z4931 u114 114),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2255 44),(R Z5641 u114 114),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u126 Z3207 126),(R (R Z6801 u4 4) u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4443,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5196 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5759 u106 106) u107 107),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3510,Z6929,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3783,Z7273,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z983 20),(R Z4685 u114 114),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5355 u90 90),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u117 Z2748 117),Z6106,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z386 u68 68),Z4030,Z7564,(R Z386 u68 68)⟩,⟨Z1177,(R Z4832 u114 114),Z1177,Z1177⟩,⟨(R u56 Z2042 56),(R Z5546 u106 106),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2952 121),(R (R Z6729 u4 4) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z635,(R Z4283 u90 90),Z635,Z635⟩,⟨Z1484,Z4968,Z1484,Z1484⟩,⟨Z2322,(R Z5667 u106 106),Z2322,Z2322⟩,⟨(R Z3260 u125 125),(R (R Z6822 u4 4) u68 68),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z773,Z4486,Z773,Z773⟩,⟨Z1656,Z5234,Z1656,Z1656⟩,⟨(R u121 Z2547 121),(R Z5788 u106 106),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3569,Z6977,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z285,Z3854,Z7340,Z285⟩,⟨Z1076,Z4740,Z1076,Z1076⟩,⟨Z1925,(R (R (R Z5376 u90 90) u106 106) u114 114),Z1925,Z1925⟩,⟨(R u62 Z2789 62),Z6163,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z440,(R Z4086 u107 107),(R Z7695 u28 28),Z440⟩,⟨(R Z1232 u120 120),Z4858,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2080 u120 120),Z5579,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3019 57),(R (R Z6751 u4 4) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4372,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1553,(R Z4996 u114 114),Z1553,Z1553⟩,⟨(R u126 Z2384 126),Z5692,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3373,(R (R (R Z6847 u4 4) u28 28) u68 68),Z3373,Z3373⟩⟩,⟨⟨Z799,(R Z4562 u106 106),Z799,Z799⟩,⟨Z1712,(R Z5262 u114 114),Z1712,Z1712⟩,⟨Z2632,Z5821,Z2632,Z2632⟩,⟨Z3617,Z7016,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,Z7070,(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R Z4603 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,(R Z5298 u114 114),Z1790,Z1790⟩,⟨Z2663,(R Z5915 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z318 71),Z3884,Z7396,(R u71 Z318 71)⟩,⟨Z1119,(R Z4786 u90 90),Z1119,Z1119⟩,⟨Z1973,(R (R Z5406 u90 90) u114 114),Z1973,Z1973⟩,⟨(R u56 Z2881 56),(R Z6493 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4220 u107 107),Z7830,(R Z518 u27 27)⟩,⟨(R u91 Z1373 91),Z4888,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u44 Z2243 44),(R (R Z5619 u107 107) u114 114),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6785 u4 4) u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z701,Z4422,Z701,Z701⟩,⟨(R u91 Z1592 91),(R Z5030 u114 114),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2443,(R Z5732 u114 114),Z2443,Z2443⟩,⟨Z3455,Z6912,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,Z7183,(R u65 Z67 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4647,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u44 Z1829 44),(R Z5341 u90 90),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u20 Z2681 20),(R (R Z6010 u4 4) u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z336 7),Z3999,Z7510,(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),Z4818,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),Z5527,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2939 57),Z6702,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z596 u68 68) u108 108),(R Z4260 u90 90),(R (R Z596 u68 68) u108 108),(R (R Z596 u68 68) u108 108)⟩,⟨Z1439,(R Z4939 u90 90),Z1439,Z1439⟩,⟨(R u44 Z2259 44),Z5652,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3211,(R (R Z6806 u4 4) u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z739 71),Z4450,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1640,(R Z5200 u90 90),Z1640,Z1640⟩,⟨Z2489,(R Z5763 u106 106),Z2489,Z2489⟩,⟨Z3522,Z6940,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3789,Z7298,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z4690 u114 114),Z1023,Z1023⟩,⟨(R Z1894 u53 53),(R Z5361 u90 90),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2758 117),Z6114,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4054,Z7630,(R u1 Z398 1)⟩,⟨(R u20 Z1193 20),(R Z4839 u106 106),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u56 Z2049 56),(R (R Z5553 u107 107) u114 114),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u121 Z2957 121),(R (R Z6734 u4 4) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z646,(R (R Z4290 u90 90) u114 114),Z646,Z646⟩,⟨(R Z1495 u125 125),Z4977,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2330,(R Z5673 u107 107),Z2330,Z2330⟩,⟨(R u126 Z3293 126),(R (R Z6831 u4 4) u68 68),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z780,Z4523,Z780,Z780⟩,⟨(R u1 Z1666 1),Z5239,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2579,(R (R Z5796 u107 107) u114 114),Z2579,Z2579⟩,⟨Z3593,(R Z6982 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z289,Z3861,Z7348,Z289⟩,⟨Z1088,(R Z4745 u114 114),Z1088,Z1088⟩,⟨(R Z1945 u46 46),(R (R Z5382 u90 90) u107 107),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6245,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z453,(R Z4097 u114 114),Z7730,Z453⟩,⟨(R u57 Z1242 57),(R Z4863 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),Z5590,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3030 57),(R (R Z6756 u4 4) u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z680,(R Z4383 u106 106),Z680,Z680⟩,⟨Z1562,Z5004,Z1562,Z1562⟩,⟨Z2401,Z5700,Z2401,Z2401⟩,⟨Z3385,(R (R Z6860 u4 4) u68 68),Z3385,Z3385⟩⟩,⟨⟨Z803,(R (R Z4567 u106 106) u114 114),Z803,Z803⟩,⟨Z1726,(R Z5269 u106 106),Z1726,Z1726⟩,⟨Z2642,Z5830,Z2642,Z2642⟩,⟨Z3633,Z7022,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3649,Z7030,(R u1 Z13 1)⟩,⟨Z808,(R Z4586 u106 106),Z808,Z808⟩,⟨Z1751,(R Z5276 u106 106),Z1751,Z1751⟩,⟨Z2648,(R Z5842 u114 114),Z2648,Z2648⟩⟩,⟨⟨Z294,Z3873,(R Z7360 u28 28),Z294⟩,⟨(R Z1101 u30 30),Z4770,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1954,(R (R Z5389 u90 90) u107 107),Z1954,Z1954⟩,⟨(R u56 Z2834 56),Z6286,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z467,Z4119,(R Z7760 u28 28),Z467⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4870 u107 107) u114 114),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2128 121),(R Z5602 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3055 121),(R (R Z6765 u4 4) u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z686,Z4394,Z686,Z686⟩,⟨(R u91 Z1580 91),(R Z5014 u106 106),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2415,(R (R Z5711 u106 106) u114 114),Z2415,Z2415⟩,⟨Z3424,(R (R Z6866 u4 4) u68 68),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3715,Z7081,(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z4618 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1814,(R Z5328 u90 90),Z1814,Z1814⟩,⟨Z2668,(R (R Z5966 u4 4) u68 68),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z324 71),Z3974,(R Z7434 u28 28),(R u71 Z324 71)⟩,⟨Z1126,(R Z4791 u90 90),Z1126,Z1126⟩,⟨(R u7 Z1981 7),(R Z5511 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u56 Z2890 56),(R Z6558 u28 28),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z546,(R Z4230 u114 114),Z546,Z546⟩,⟨(R u91 Z1378 91),Z4903,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2248 44),(R Z5626 u114 114),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u126 Z3200 126),(R (R Z6794 u4 4) u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4432 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1603,Z5041,Z1603,Z1603⟩,⟨(R Z2452 u107 107),Z5745,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3471,Z6920,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3763,Z7213,(R Z87 u68 68)⟩,⟨(R u91 Z954 91),Z4655,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1850,(R (R Z5346 u90 90) u114 114),Z1850,Z1850⟩,⟨Z2700,Z6031,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z344 7),(R Z4012 u106 106),Z7517,(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),Z4825,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),(R Z5536 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2944 57),(R (R Z6718 u4 4) u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z620,(R Z4271 u90 90),Z620,Z620⟩,⟨Z1464,(R Z4944 u90 90),Z1464,Z1464⟩,⟨Z2295,(R Z5657 u114 114),Z2295,Z2295⟩,⟨(R Z3235 u64 64),(R (R Z6811 u4 4) u68 68),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z748 71),Z4464,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1649,(R Z5207 u90 90),Z1649,Z1649⟩,⟨(R Z2503 u108 108),(R Z5772 u106 106),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3531,Z6968,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3828,Z7326,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1053 117),Z4707,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1903 117),(R (R Z5367 u90 90) u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6134,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4067,(R Z7647 u28 28),(R u65 Z422 65)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z4844,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨Z2067,Z5565,Z2067,Z2067⟩,⟨Z2965,(R (R Z6740 u4 4) u68 68),Z2965,Z2965⟩⟩,⟨⟨Z652,(R Z4306 u90 90),Z652,Z652⟩,⟨(R u126 Z1530 126),Z4986,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2342 u125 125),Z5680,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R Z3315 u120 120),(R (R Z6837 u4 4) u68 68),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z790,Z4547,Z790,Z790⟩,⟨(R u65 Z1694 65),Z5246,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2586,(R (R Z5805 u107 107) u114 114),Z2586,Z2586⟩,⟨Z3608,(R Z6995 u28 28),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,Z7038,(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z4594 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5283 u107 107),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2656,(R Z5855 u114 114),Z2656,Z2656⟩⟩,⟨⟨Z298,Z3877,Z7372,Z298⟩,⟨Z1105,(R Z4775 u107 107),Z1105,Z1105⟩,⟨Z1961,(R Z5395 u90 90),Z1961,Z1961⟩,⟨(R u117 Z2864 117),Z6329,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4200,Z7774,(R (R Z490 u90 90) u106 106)⟩,⟨(R (R Z1311 u28 28) u30 30),Z4876,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u44 Z2191 44),(R Z5610 u106 106),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6772 u4 4) u68 68),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z691,(R Z4400 u114 114),Z691,Z691⟩,⟨(R u91 Z1584 91),(R Z5020 u106 106),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2427,(R Z5718 u107 107),Z2427,Z2427⟩,⟨Z3430,(R (R Z6881 u4 4) u68 68),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,Z7123,(R u65 Z34 65)⟩,⟨(R u20 Z866 20),Z4624,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1818,(R Z5332 u90 90),Z1818,Z1818⟩,⟨(R u56 Z2672 56),(R (R Z5982 u4 4) u68 68),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 Z328 71),Z3983,Z7455,(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R Z4797 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z5519,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6566 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u44 Z559 44),Z4236,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u91 Z1390 91),(R Z4927 u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2252 44),Z5636,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u126 Z3204 126),(R (R Z6798 u4 4) u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4439,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5056,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u44 Z2461 44),(R (R Z5754 u106 106) u107 107),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3505,Z6925,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3778,(R Z7254 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z971 20),Z4671,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1867 u68 68),(R Z5352 u90 90),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6097,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4023,(R Z7528 u28 28),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R Z4829 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2024,(R Z5543 u106 106),Z2024,Z2024⟩,⟨(R u57 Z2948 57),(R (R Z6723 u4 4) u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z629,(R (R Z4278 u90 90) u107 107),Z629,Z629⟩,⟨(R Z1472 u30 30),(R Z4950 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2319 u46 46),(R Z5664 u106 106),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3257,(R (R Z6816 u4 4) u68 68),Z3257,Z3257⟩⟩,⟨⟨Z762,Z4481,Z762,Z762⟩,⟨Z1653,Z5227,Z1653,Z1653⟩,⟨Z2507,(R (R Z5778 u106 106) u114 114),Z2507,Z2507⟩,⟨Z3564,Z6973,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z269,Z3832,Z7336,Z269⟩,⟨(R u117 Z1064 117),Z4734,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1914 117),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6150,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4082 u106 106),(R Z7688 u28 28),(R u65 Z430 65)⟩,⟨(R Z1229 u84 84),Z4852,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2077 u120 120),(R Z5572 u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6746 u4 4) u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z663,(R Z4312 u90 90),Z663,Z663⟩,⟨(R u126 Z1542 126),(R Z4992 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2347 u125 125),(R Z5687 u114 114),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3335,(R (R (R Z6843 u4 4) u28 28) u68 68),Z3335,Z3335⟩⟩,⟨⟨Z796,(R (R Z4556 u106 106) u107 107),Z796,Z796⟩,⟨(R u65 Z1701 65),(R Z5252 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,(R Z5816 u107 107),Z2623,Z2623⟩,⟨Z3614,Z7003,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,Z7063,(R u65 Z22 65)⟩,⟨(R u1 Z828 1),(R (R Z4599 u107 107) u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1787,(R Z5292 u114 114),Z1787,Z1787⟩,⟨Z2660,(R (R Z5875 u4 4) u68 68),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z309 7),Z3881,Z7389,(R u7 Z309 7)⟩,⟨Z1112,Z4782,Z1112,Z1112⟩,⟨Z1969,(R Z5401 u90 90),Z1969,Z1969⟩,⟨Z2869,Z6394,Z2869,Z2869⟩⟩,⟨⟨(R Z514 u27 27),(R Z4215 u106 106),Z7810,(R Z514 u27 27)⟩,⟨(R u91 Z1369 91),Z4882,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u44 Z2198 44),(R Z5616 u106 106),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z3120 u108 108),(R (R Z6780 u4 4) u68 68),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z696,Z4416,Z696,Z696⟩,⟨Z1589,(R Z5024 u107 107),Z1589,Z1589⟩,⟨Z2435,(R Z5724 u107 107),Z2435,Z2435⟩,⟨Z3451,Z6905,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,Z7173,(R u1 Z43 1)⟩,⟨Z882,Z4643,Z882,Z882⟩,⟨(R u44 Z1823 44),(R Z5338 u90 90),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u56 Z2677 56),(R (R Z5998 u4 4) u68 68),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u71 Z332 71),Z3995,Z7499,(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z4815,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),Z5524,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2936 57),Z6653,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z584,Z4251,Z584,Z584⟩,⟨(R u91 Z1426 91),Z4935,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2256 44),(R Z5642 u114 114),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u126 Z3208 126),(R (R Z6803 u4 4) u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4446 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1634,(R Z5197 u90 90),Z1634,Z1634⟩,⟨Z2482,(R (R Z5760 u106 106) u107 107),Z2482,Z2482⟩,⟨Z3512,Z6930,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z194,Z3784,Z7277,Z194⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4686 u114 114),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1871,(R Z5356 u90 90),Z1871,Z1871⟩,⟨(R u117 Z2749 117),Z6107,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z387,Z4042,Z7566,Z387⟩,⟨Z1182,Z4836,Z1182,Z1182⟩,⟨(R u56 Z2044 56),(R Z5549 u106 106),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2953 121),(R (R Z6731 u4 4) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z638,(R Z4284 u90 90),Z638,Z638⟩,⟨Z1485,(R Z4969 u106 106),Z1485,Z1485⟩,⟨Z2323,(R Z5670 u106 106),Z2323,Z2323⟩,⟨(R Z3261 u125 125),(R (R Z6823 u4 4) u68 68),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z774,(R Z4515 u106 106),Z774,Z774⟩,⟨Z1657,Z5235,Z1657,Z1657⟩,⟨(R u121 Z2548 121),(R (R Z5790 u107 107) u114 114),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,Z6979,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z286,Z3858,Z7342,Z286⟩,⟨Z1077,(R Z4741 u106 106),Z1077,Z1077⟩,⟨Z1927,(R (R Z5377 u90 90) u106 106),Z1927,Z1927⟩,⟨(R u62 Z2790 62),Z6166,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z447,(R Z4087 u107 107),(R Z7696 u28 28),Z447⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z4859 u106 106) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2081 u120 120),Z5586,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3020 57),(R (R Z6753 u4 4) u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4375,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1555,Z4997,Z1555,Z1555⟩,⟨(R u126 Z2388 126),(R Z5693 u114 114),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3375,(R (R Z6849 u4 4) u68 68),Z3375,Z3375⟩⟩,⟨⟨Z800,(R Z4563 u106 106),Z800,Z800⟩,⟨Z1717,Z5266,Z1717,Z1717⟩,⟨Z2634,(R Z5823 u114 114),Z2634,Z2634⟩,⟨Z3618,Z7019,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3696,Z7071,(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R Z4604 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1792,(R Z5301 u114 114),Z1792,Z1792⟩,⟨Z2664,Z5947,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z319 71),Z3885,Z7400,(R u71 Z319 71)⟩,⟨Z1121,(R Z4787 u90 90),Z1121,Z1121⟩,⟨Z1974,(R (R Z5407 u90 90) u114 114),Z1974,Z1974⟩,⟨(R u56 Z2882 56),(R Z6495 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R Z519 u27 27),Z4223,Z7831,(R Z519 u27 27)⟩,⟨(R u91 Z1374 91),(R Z4889 u114 114),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u44 Z2244 44),(R Z5620 u107 107),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6786 u4 4) u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z702,Z4427,Z702,Z702⟩,⟨Z1594,Z5031,Z1594,Z1594⟩,⟨(R Z2448 u107 107),Z5736,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3456,Z6914,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,Z7193,(R u65 Z68 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4649 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u44 Z1832 44),(R (R Z5342 u90 90) u106 106),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u20 Z2682 20),(R (R Z6017 u4 4) u68 68),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z337 7),Z4000,(R Z7512 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),Z4819,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),Z5530,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2940 57),(R (R Z6713 u4 4) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z597 u68 68) u108 108),(R Z4262 u90 90),(R (R Z597 u68 68) u108 108),(R (R Z597 u68 68) u108 108)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z4940 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u44 Z2260 44),(R Z5653 u106 106),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3231,(R (R Z6807 u4 4) u68 68),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z740 71),Z4451,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1641,(R Z5201 u90 90),Z1641,Z1641⟩,⟨Z2495,(R Z5766 u106 106),Z2495,Z2495⟩,⟨Z3524,Z6957,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3823,Z7301,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R Z4691 u114 114),Z1044,Z1044⟩,⟨(R Z1897 u53 53),(R (R Z5363 u90 90) u106 106),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2761 117),Z6122,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u1 Z401 1),Z4055,Z7631,(R u1 Z401 1)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z4840 u107 107),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2052,(R Z5554 u107 107),Z2052,Z2052⟩,⟨(R u121 Z2961 121),(R (R Z6735 u4 4) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z647,(R (R Z4291 u90 90) u114 114),Z647,Z647⟩,⟨(R Z1496 u125 125),(R Z4981 u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2332,(R (R Z5674 u107 107) u114 114),Z2332,Z2332⟩,⟨(R u126 Z3294 126),(R (R Z6832 u4 4) u68 68),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z784,Z4527,Z784,Z784⟩,⟨(R u1 Z1672 1),Z5240,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2581,(R Z5797 u107 107),Z2581,Z2581⟩,⟨Z3594,Z6986,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z290,Z3862,Z7350,Z290⟩,⟨(R Z1097 u30 30),Z4746,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1948 u46 46),(R (R Z5383 u90 90) u107 107),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u126 Z2818 126),Z6247,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z456,(R Z4099 u114 114),(R Z7735 u28 28),Z456⟩,⟨(R u57 Z1244 57),(R Z4866 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2089 57),Z5591,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),(R (R Z6757 u4 4) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z681,(R Z4384 u106 106),Z681,Z681⟩,⟨Z1563,(R Z5006 u114 114),Z1563,Z1563⟩,⟨Z2402,Z5707,Z2402,Z2402⟩,⟨Z3386,(R (R Z6861 u4 4) u68 68),Z3386,Z3386⟩⟩,⟨⟨Z804,(R (R Z4568 u106 106) u114 114),Z804,Z804⟩,⟨Z1729,(R Z5270 u106 106),Z1729,Z1729⟩,⟨Z2643,Z5831,Z2643,Z2643⟩,⟨Z3642,Z7024,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36784 ok36784)
