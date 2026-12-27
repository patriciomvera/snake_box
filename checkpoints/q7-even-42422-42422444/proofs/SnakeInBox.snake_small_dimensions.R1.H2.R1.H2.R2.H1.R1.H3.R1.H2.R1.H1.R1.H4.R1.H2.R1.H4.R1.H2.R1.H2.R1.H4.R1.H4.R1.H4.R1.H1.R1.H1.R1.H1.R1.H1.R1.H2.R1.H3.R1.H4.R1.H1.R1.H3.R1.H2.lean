import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s23230 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117018060974129252) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 128657491853388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486189767) (lf 6494001601647080685604) (lf 127007486189767) (lf 127007486189767)) (lf 2105537)) (node (node (lf 1269899) (lf 125351036878888) (lf 1269899) (lf 1269899)) (node (lf 1351106279510458404) (lf 15570812990) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449862223) (lf 936856486444302384) (lf 7449862223) (lf 7449862223)) (lf 3424565)) (node (node (lf 12013723795) (lf 9150503889449974857772) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 936836692818788364) (lf 12550824099) (lf 12550824099)) (lf 122610177917086) (lf 3416479)) (node (node (lf 15944730714125) (lf 1117021362663129142) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926222913568) (lf 855785094336987158) (lf 175926222913568) (lf 175926222913568)) (lf 1071985919098699946) (lf 126450682724363))) (node (node (node (lf 1597575) (lf 8412490002516081475612) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 128658297274470) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906183) (lf 114361558663204) (lf 128107668906183) (lf 128107668906183)) (lf 3178765)) (node (node (lf 7526974222789667537028) (lf 119860189790248) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577765) (lf 8191029983444245594120) (lf 130304007577765) (lf 130304007577765)) (node (lf 941365585509941392) (lf 127556503666756) (lf 941365585509941392) (lf 941365585509941392)) (lf 3162439)) (node (node (lf 1237015) (lf 109963645616180) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 936856484028383244) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1876069) (lf 128653330571292)) (node (node (lf 846763051944411276) (lf 128656552181836) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9445602264933595545760) (lf 8191327228716233981974) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1076488969238724782) (lf 125356808634379))) (node (node (node (lf 9463472261) (lf 1026922980091658268) (lf 9463472261) (lf 9463472261)) (node (lf 1035923583015338118) (lf 13959856148) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314800843) (lf 8781442903887011250214) (lf 129207314800843) (lf 129207314800843)) (lf 3293463)) (node (node (lf 1695883) (lf 136355146301480) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 1044926382142177288) (lf 4228243499) (lf 4228243499)) (node (lf 14094467220) (lf 936857587298123844) (lf 14094467220) (lf 14094467220)) (lf 3408225)) (node (node (lf 12416458901) (lf 1035937872303685684) (lf 12416458901) (lf 12416458901)) (node (lf 855787295844221082) (lf 936839991890591764) (lf 855787295844221082) (lf 855787295844221082)) (lf 61029808136231) (lf 14630838312)) (node (node (lf 12819095707) (lf 8412616123096857378880) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 7305703371390492999706) (lf 1613893) (lf 1613893)) (lf 2023655) (lf 128655745875975))) (node (node (node (lf 1237127) (lf 1117012564825276444) (lf 1237127) (lf 1237127)) (node (lf 102815948431523) (lf 15570599972) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886871749) (lf 8191327237512327004198) (lf 130305886871749) (lf 130305886871749)) (lf 3227943)) (node (node (lf 10805715085) (lf 128655344107564) (lf 10805715085) (lf 10805715085)) (node (lf 35737416605737) (lf 936857583271591944) (lf 35737416605737) (lf 35737416605737)) (lf 2040025) (lf 3408241)) (node (node (lf 1270031589404983306) (lf 136355146301492) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 106115691405471) (lf 6493992586751244533782) (lf 106115691405471) (lf 106115691405471)) (lf 136904835899593) (lf 1035922479140667403)) (node (node (lf 106113677893777) (lf 9150611986836148224064) (lf 106113677893777) (lf 106113677893777)) (node (lf 15369609413) (lf 936839992695898144) (lf 15369609413) (lf 15369609413)) (lf 2105533) (lf 1117004865827602443)))) (node (node (node (node (lf 548875) (lf 1117019159478976523) (lf 548875) (lf 548875)) (node (lf 55528357437477) (lf 9150621000632472748108) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035941177349128326) (lf 7969741127546529169444) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3227907)) (node (node (lf 42334217805837) (lf 1116992771199516712) (lf 42334217805837) (lf 42334217805837)) (node (lf 1351106279510409228) (lf 14899871838) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040730831) (lf 8781541988576371720240) (lf 16040730831) (lf 16040730831)) (lf 3359031)) (node (node (lf 7748434236364146507923) (lf 1026940573351444524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 20669964308) (lf 936839991353720844) (lf 20669964308) (lf 20669964308)) (lf 23623090208) (lf 109960223064075)) (node (node (lf 1279038238836817932) (lf 128655746875456) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691389089) (lf 127555698081814) (lf 106115691389089) (lf 106115691389089)) (lf 15906676941) (lf 864791193073483830))) (node (node (node (lf 1335443) (lf 864776894657495068) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 1117021365750136932) (lf 1368103) (lf 1368103)) (node (lf 128107132035209) (lf 936857585150640164) (lf 128107132035209) (lf 128107132035209)) (lf 3293453)) (node (node (lf 253969) (lf 1117004865827602472) (lf 253969) (lf 253969)) (node (lf 6936768500368374268044) (lf 936836692550352904) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1794259) (lf 127556906319946) (lf 1794259) (lf 1794259)) (lf 3424585)) (node (node (lf 10256777031044682629126) (lf 15704997940) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 136902151184567) (lf 1044943974596919308) (lf 136902151184567) (lf 136902151184567)) (lf 128108474425541) (lf 94560953106443)) (node (node (lf 4228128799) (lf 136351925076054) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 7453205266386399789082) (lf 1597507) (lf 1597507)) (lf 24696963120) (lf 15704998027))) (node (node (node (lf 10000375941) (lf 1053947876390469660) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 15570485270) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478226456714) (lf 936853187238281254) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3391773)) (node (node (lf 1433759) (lf 918828887084269612) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 7305703361494888349704) (lf 7449600047) (lf 7449600047)) (node (lf 48934106488855) (lf 8191327254005001420868) (lf 48934106488855) (lf 48934106488855)) (lf 3514795)) (node (node (lf 14564139157) (lf 14630436916) (lf 14564139157) (lf 14564139157)) (node (lf 12953559227) (lf 127555698065428) (lf 12953559227) (lf 12953559227)) (lf 135805726957799) (lf 126450682626059)) (node (node (lf 14966841503) (lf 981896881838325824) (lf 14966841503) (lf 14966841503)) (node (lf 11953940559313576148996) (lf 7453340374375221149722) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 25233924184) (lf 1116998268757737483))) (node (node (node (lf 9740061023700435124228) (lf 9150620974244193681436) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129205167055019) (lf 15570616358) (lf 129205167055019) (lf 129205167055019)) (node (lf 130305886822541) (lf 936857585553293354) (lf 130305886822541) (lf 130305886822541)) (lf 3162411)) (node (node (lf 14026940553) (lf 981890283426283564) (lf 14026940553) (lf 14026940553)) (node (lf 91880723694654925561987088) (lf 999913475613114376) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 122610245001371) (lf 3506545)) (node (node (lf 102814874558611) (lf 7379562420672666271798) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575599) (lf 6494001593950499291158) (lf 12953575599) (lf 12953575599)) (lf 136355080093896) (lf 12483354676)) (node (node (lf 2617548835) (lf 119860189904968) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 936845490254118944) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 17248936127) (lf 136348502523990)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136355146457208) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078338053) (lf 15705260118) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933166964745) (lf 7010555471708161441828) (lf 48933166964745) (lf 48933166964745)) (lf 3514795)) (node (node (lf 86321394720901) (lf 125356808634408) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304007577771) (lf 6493920521460625080328) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972615) (lf 127557308907568) (lf 14966972615) (lf 14966972615)) (lf 3375425)) (node (node (lf 1243008891726479364) (lf 9150620983040286703660) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 170428463505446) (lf 7305703363693911605260) (lf 170428463505446) (lf 170428463505446)) (lf 15772459235) (lf 85770967089180)) (node (node (lf 86322065875085) (lf 119860190724168) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171377) (lf 936857584211116054) (lf 106115557171377) (lf 106115557171377)) (lf 1957999) (lf 1116992772206690358))) (node (node (node (lf 872488965) (lf 1026906483658752028) (lf 872488965) (lf 872488965)) (node (lf 56628540137507) (lf 84671790792716) (lf 56628540137507) (lf 56628540137507)) (node (lf 8560262142083443769480) (lf 936842192121839654) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 3178773)) (node (node (lf 81605370723245044590002182) (lf 136347495612456) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709974640019669132) (lf 936838891573641224) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569875) (lf 127558248497246) (lf 14698569875) (lf 14698569875)) (lf 3440973)) (node (node (lf 819742003734659206) (lf 119859652853812) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105016045559979) (lf 1071971069919608844) (lf 105016045559979) (lf 105016045559979)) (lf 128108474179749) (lf 100064618266664)) (node (node (lf 4228112407) (lf 1035953271103864932) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 7453232287984164061210) (lf 13624713411) (lf 13624713411)) (lf 2023603) (lf 105562176667712))) (node (node (node (lf 13221666949) (lf 9150485866255372320796) (lf 13221666949) (lf 13221666949)) (node (lf 1333091880732508196) (lf 13959905306) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 42336231399437) (lf 7969885243834116915238) (lf 42336231399437) (lf 42336231399437)) (lf 3522845)) (node (node (lf 1187857) (lf 1035922479140732972) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 1044931879700398088) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 127557309087814) (lf 1777753) (lf 1777753)) (lf 3424613)) (node (node (lf 14564139145) (lf 125358956118068) (lf 14564139145) (lf 14564139145)) (node (lf 12953559197) (lf 936859783100186644) (lf 12953559197) (lf 12953559197)) (lf 131407143526567) (lf 94561490010123)) (node (node (lf 4362346525) (lf 1026926274868330560) (lf 4362346525) (lf 4362346525)) (node (lf 125907840311491) (lf 1044946174559731738) (lf 125907840311491) (lf 125907840311491)) (lf 141303956300009) (lf 1035937874518523976))) (node (node (node (lf 9740205152083120300038) (lf 119858310512680) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8633913991695816810634) (lf 12349472816) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1062962225558880396) (lf 891813893100847152) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3440941)) (node (node (lf 7674638256168252833928) (lf 7527172396562072010796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105564995961004) (lf 936830095748923404) (lf 105564995961004) (lf 105564995961004)) (lf 122060489179290) (lf 3408249)) (node (node (lf 120409073868947) (lf 981894682143948854) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325087) (lf 8191102048734865047574) (lf 12819325087) (lf 12819325087)) (lf 130307900137643) (lf 105562444922932)) (node (node (lf 11476967587) (lf 1035947774485250120) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 7305766425083811184672) (lf 56630151028807) (lf 56630151028807)) (lf 16577716415) (lf 136354072682616)))) (node (node (node (node (lf 1335429) (lf 128653329760284) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 136355146301526) (lf 125905692565667) (lf 125905692565667)) (node (lf 119310502125765) (lf 7969786163542802956324) (lf 119310502125765) (lf 119310502125765)) (lf 3227913)) (node (node (lf 112710479093893) (lf 119859652853800) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915460059277) (lf 7231799291609604079624) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858317001) (lf 891817192172601406) (lf 114912858317001) (lf 114912858317001)) (lf 3506497)) (node (node (lf 10537312389) (lf 119858981683252) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091735) (lf 114361558466572) (lf 105015777091735) (lf 105015777091735)) (lf 15504007363) (lf 918820090991050763)) (node (node (lf 103914386137229) (lf 1117002671233892424) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197695665) (lf 936859783234404374) (lf 141300197695665) (lf 141300197695665)) (lf 16040943823) (lf 109963646165064))) (node (node (node (lf 1409392645) (lf 8412535038512355262492) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 12349177868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509478091) (lf 936845490656772134) (lf 129206509478091) (lf 129206509478091)) (lf 3162391)) (node (node (lf 1433745) (lf 136354072559656) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 828753600028393480) (lf 3288719399) (lf 3288719399)) (node (lf 14564237461) (lf 8191246185913173721150) (lf 14564237461) (lf 14564237461)) (lf 3359063)) (node (node (lf 12416458903) (lf 918844280247222324) (lf 12416458903) (lf 12416458903)) (node (lf 105015911276699) (lf 6493992585651732906004) (lf 105015911276699) (lf 105015911276699)) (lf 1044961022799544484) (lf 105557411561483)) (node (node (lf 10805829783) (lf 136355146842232) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 7305676349792728727578) (lf 14161600707) (lf 14161600707)) (lf 135255098540210) (lf 1026926277217255488))) (node (node (node (lf 188423) (lf 1116978477548617756) (lf 188423) (lf 188423)) (node (lf 10994466657705893576714) (lf 13959954464) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 182524098150412) (lf 972891879862108198) (lf 182524098150412) (lf 182524098150412)) (lf 3195173)) (node (node (lf 2214731785) (lf 900822191598796844) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 127555697967112) (lf 12819226791) (lf 12819226791)) (node (lf 8120901705) (lf 999917878491463768) (lf 8120901705) (lf 8120901705)) (lf 3424615)) (node (node (lf 972878685320429704) (lf 1035953265466703924) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 35738356211759) (lf 936833394954944534) (lf 35738356211759) (lf 35738356211759)) (lf 9076870067985174806694) (lf 900814492534374444)) (node (node (lf 106113677910173) (lf 128657491755072) (lf 106113677910173) (lf 106113677910173)) (node (lf 112713432342661) (lf 7305649331493499338784) (lf 112713432342661) (lf 112713432342661)) (lf 1153058410315186392) (lf 1117002666804314123))) (node (node (node (lf 221195) (lf 12482674728) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 1704120) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 127555698294832) (lf 6375989323) (lf 6375989323)) (lf 3178801)) (node (node (lf 10403094675) (lf 1053952275510788140) (lf 10403094675) (lf 10403094675)) (node (lf 105564995944592) (lf 6272586616372495335436) (lf 105564995944592) (lf 105564995944592)) (lf 6376054863) (lf 3506553)) (node (node (lf 8043618171440365453450) (lf 1026940574022533174) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 7453277321781414592534) (lf 1581121) (lf 1581121)) (lf 1071986469458690250) (lf 14630158347)) (node (node (lf 12013854883) (lf 9150611991234194735176) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 1044943975939096608) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 140753998954686) (lf 1035953265466703883))))) (node (node (node (node (node (lf 286725) (lf 1117018061242564708) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 1117012568046501964) (lf 1351717) (lf 1351717)) (node (lf 927851487757353094) (lf 828753601907441700) (lf 927851487757353094) (lf 927851487757353094)) (lf 17249018049)) (node (node (lf 1400971) (lf 15703900200) (lf 1400971) (lf 1400971)) (node (lf 11068262641749675245580) (lf 13960265798) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027448523) (lf 936857585955946544) (lf 14027448523) (lf 14027448523)) (lf 3473717)) (node (node (lf 14161207443) (lf 119858310856748) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 936838891842076684) (lf 12550824083) (lf 12550824083)) (lf 6376071201) (lf 3383707)) (node (node (lf 18143888187405) (lf 900825491073204288) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691421873) (lf 882806692101259286) (lf 106115691421873) (lf 106115691421873)) (lf 15906726117) (lf 15703900171))) (node (node (node (lf 1204363) (lf 1053936881274028060) (lf 1204363) (lf 1204363)) (node (lf 125355399856260) (lf 1117019166055792742) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107132035269) (lf 127555698196516) (lf 128107132035269) (lf 128107132035269)) (lf 3195149)) (node (node (lf 7527046280383705464964) (lf 1026930672914726952) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 6051252706886319079432) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912791199888) (lf 114362498351174) (lf 114912791199888) (lf 114912791199888)) (lf 3227975)) (node (node (lf 47832446984211) (lf 14631256116) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651826838) (lf 7453376395475658784780) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 23891583044) (lf 1116978478555529244)) (node (node (lf 846764701413179532) (lf 1117004870257147980) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9445602264933595480224) (lf 1044957169407737878) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 3014766) (lf 126456320278539))) (node (node (node (lf 10000343173) (lf 128655343976476) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 87970996813846) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314768067) (lf 891813892429758502) (lf 129207314768067) (lf 129207314768067)) (lf 3326231)) (node (node (lf 1302663) (lf 819749693805723692) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 828759097586614280) (lf 7449468971) (lf 7449468971)) (node (lf 14497120404) (lf 1044943978355015748) (lf 14497120404) (lf 14497120404)) (lf 3440993)) (node (node (lf 14563942549) (lf 128656282812468) (lf 14563942549) (lf 14563942549)) (node (lf 855787295844155546) (lf 7231916391796985692180) (lf 855787295844155546) (lf 855787295844155546)) (lf 196819964190790) (lf 125353386082344)) (node (node (lf 14966579355) (lf 8486403099391829803072) (lf 14966579355) (lf 14966579355)) (node (lf 42336097181763) (lf 7453277323980437848090) (lf 42336097181763) (lf 42336097181763)) (lf 2023607) (lf 128655746457664))) (node (node (node (lf 1368199) (lf 1053967667600064540) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 96768163708966) (lf 129204227498147) (lf 129204227498147)) (node (lf 112713566560397) (lf 7305703380186586021930) (lf 112713566560397) (lf 112713566560397)) (lf 3309863)) (node (node (lf 11879456909) (lf 1116994973712973868) (lf 11879456909) (lf 11879456909)) (node (lf 3288703017) (lf 7969885227341442498568) (lf 3288703017) (lf 3288703017)) (lf 16711885001) (lf 3441009)) (node (node (lf 87421711769747) (lf 900822192269885494) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953575611) (lf 7305649325995941199894) (lf 12953575611) (lf 12953575611)) (lf 1117020816129425608) (lf 128654403534859)) (node (node (lf 12953329809) (lf 9150620994035402981440) (lf 12953329809) (lf 12953329809)) (node (lf 13758931077) (lf 7305676353091263610912) (lf 13758931077) (lf 13758931077)) (lf 1941693) (lf 125353386082390)))) (node (node (node (node (lf 286739) (lf 1117019160754192486) (lf 286739) (lf 286739)) (node (lf 29139809902597) (lf 1117021364139524172) (lf 29139809902597) (lf 29139809902597)) (node (lf 1646665) (lf 1044926384021225508) (lf 1646665) (lf 1646665)) (lf 3318163)) (node (node (lf 80999653353768227677749252) (lf 105565599039528) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 1900752) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 936859784979234864) (lf 13893198023) (lf 13893198023)) (lf 3522871)) (node (node (lf 1220629) (lf 128657491591212) (lf 1220629) (lf 1220629)) (node (lf 169328347742228) (lf 828755799320117260) (lf 169328347742228) (lf 169328347742228)) (lf 193520355442720) (lf 9060401163)) (node (node (lf 1279039888305586188) (lf 1116998273187381312) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691323553) (lf 936853186164539414) (lf 106115691323553) (lf 106115691323553)) (lf 15906676909) (lf 900819990092513334))) (node (node (node (lf 1597587) (lf 918820090991247388) (lf 1597587) (lf 1597587)) (node (lf 30239321546787) (lf 1117021365884354662) (lf 30239321546787) (lf 30239321546787)) (node (lf 128107668906121) (lf 1044943976207532068) (lf 128107668906121) (lf 128107668906121)) (lf 3162383)) (node (node (lf 647185) (lf 14630436904) (lf 647185) (lf 647185)) (node (lf 8707709976289488486564) (lf 6493992579054663139336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728707) (lf 118761215950936) (lf 1728707) (lf 1728707)) (lf 3457353)) (node (node (lf 10256777044238822162438) (lf 136351925076020) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16711622839) (lf 8191264172823892541452) (lf 16711622839) (lf 16711622839)) (lf 130307497681093) (lf 94567328481320)) (node (node (lf 6375612447) (lf 125358956822628) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 7305649328194964455450) (lf 4765294659) (lf 4765294659)) (lf 3014704) (lf 136351925075979))) (node (node (node (lf 11074117765) (lf 900805693153017884) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 93468823470106) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058123378647646346) (lf 936856485773213734) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3440925)) (node (node (lf 1695903) (lf 94563771777068) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 936845488643506184) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 1044953873959813188) (lf 52232641372183) (lf 52232641372183)) (lf 3539297)) (node (node (lf 12416458889) (lf 125351037157428) (lf 12416458889) (lf 12416458889)) (node (lf 12685107373) (lf 936856484565254164) (lf 12685107373) (lf 12685107373)) (lf 131407277777095) (lf 15703801867)) (node (node (lf 8191210140627843104918) (lf 8412634137495366893632) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490495683) (lf 936857584479551514) (lf 13490495683) (lf 13490495683)) (lf 3080313) (lf 109960223178824))) (node (node (node (lf 9740205138888510980100) (lf 1117021360918298652) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129205167022243) (lf 12349423658) (lf 129205167022243) (lf 129205167022243)) (node (lf 1062963875027697860) (lf 936859784576581674) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3244331)) (node (node (lf 11879587985) (lf 8412580083304722071596) (lf 11879587985) (lf 11879587985)) (node (lf 106114751783085) (lf 127557308579848) (lf 106114751783085) (lf 106114751783085)) (lf 120410684874907) (lf 3539313)) (node (node (lf 120407060603027) (lf 981890284097372214) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953575583) (lf 828753600967917590) (lf 12953575583) (lf 12953575583)) (lf 136355080077512) (lf 12482674699)) (node (node (lf 2885984291) (lf 1026930672914841672) (lf 2885984291) (lf 2885984291)) (node (lf 47833655337027) (lf 891813892027105312) (lf 47833655337027) (lf 47833655337027)) (lf 17248805055) (lf 125358956118027)))) (node (node (node (node (lf 1106053) (lf 85765396955164) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 136354072559702) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166948361) (lf 7231916400593078714404) (lf 48933166948361) (lf 48933166948361)) (lf 3547567)) (node (node (lf 95118293082253) (lf 15704997928) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460059301) (lf 936830095480487944) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714439) (lf 1071971072335527984) (lf 16040714439) (lf 16040714439)) (lf 3408193)) (node (node (lf 10537312403) (lf 1117021361992040492) (lf 10537312403) (lf 10537312403)) (node (lf 170428463505430) (lf 7453277316283856453644) (lf 170428463505430) (lf 170428463505430)) (lf 15369789635) (lf 85765396856843)) (node (node (lf 103914386186389) (lf 1026930678686318664) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557171361) (lf 7969885235038023893014) (lf 106115557171361) (lf 106115557171361)) (lf 7449927727) (lf 105565599621184))) (node (node (node (lf 1409359877) (lf 128653329858588) (lf 1409359877) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 87970325725196) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8560262142083443753096) (lf 828759099599880230) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 3195157)) (node (node (lf 1187979) (lf 125358956118056) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488437388) (lf 7969732104954111623176) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564352197) (lf 130857454469230) (lf 14564352197) (lf 14564352197)) (lf 3457357)) (node (node (lf 10805764245) (lf 1026926274868150324) (lf 10805764245) (lf 10805764245)) (node (lf 103916399648923) (lf 1044953870201716748) (lf 103916399648923) (lf 103916399648923)) (lf 130307497435301) (lf 12483354664)) (node (node (lf 6375596055) (lf 128658162794596) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 6494019610548032061466) (lf 14161584323) (lf 14161584323)) (lf 1859795) (lf 119859653435456))) (node (node (node (lf 13221798021) (lf 8412634117704157593628) (lf 13221798021) (lf 13221798021)) (node (lf 1333091880732491784) (lf 96767761055776) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 182524098199620) (lf 8191246172719034187814) (lf 182524098199620) (lf 182524098199620)) (lf 3490079)) (node (node (lf 1140957193) (lf 1116987273641361452) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 8781442887394336833544) (lf 11745452199) (lf 11745452199)) (node (lf 5973401673) (lf 8191327255104513048646) (lf 5973401673) (lf 5973401673)) (lf 3457381)) (node (node (lf 828750302433935496) (lf 126458467762228) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12684992669) (lf 972891878654148628) (lf 12684992669) (lf 12684992669)) (lf 9076870068535266394310) (lf 102266124468235)) (node (node (lf 4362346513) (lf 128655746056256) (lf 4362346513) (lf 4362346513)) (node (lf 15369543875) (lf 1044953871141240858) (lf 15369543875) (lf 15369543875)) (lf 136905775456441) (lf 128656283328584))) (node (node (node (lf 900799099506311300) (lf 1026915279751708712) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633913990596238000266) (lf 13960085552) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1062963875027648652) (lf 909828291610361904) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3457325)) (node (node (lf 1543675923) (lf 900814489246040108) (lf 1543675923) (lf 1543675923)) (node (lf 97318457409680) (lf 7305586270103599759372) (lf 97318457409680) (lf 97318457409680)) (lf 120410617757850) (lf 3424633)) (node (node (lf 6862900449933387776138) (lf 119858981945398) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819292335) (lf 1044926383081701398) (lf 12819292335) (lf 12819292335)) (lf 131407411962059) (lf 109960223064116)) (node (node (lf 12013838499) (lf 128657491820616) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 936853186835628064) (lf 56630687899719) (lf 56630687899719)) (lf 16040845503) (lf 136354072559627)))) (node (node (node (node (lf 1597573) (lf 1116978477548240924) (lf 1597573) (lf 1597573)) (node (lf 125905692565637) (lf 1035953273251348580) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147973) (lf 8191147092427720228900) (lf 128106595147973) (lf 128106595147973)) (lf 3260681)) (node (node (lf 112711552835717) (lf 1026926274868150312) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125901) (lf 7453160220494521352200) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724066449) (lf 114361961480254) (lf 114912724066449) (lf 114912724066449)) (lf 3522881)) (node (node (lf 1286293) (lf 1026920777309929524) (lf 1286293) (lf 1286293)) (node (lf 101717107859607) (lf 127555697999884) (lf 101717107859607) (lf 101717107859607)) (lf 15504007331) (lf 119857236639755)) (node (node (lf 720662262378037388) (lf 112162668986444) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197630113) (lf 972891878788366358) (lf 141300197630113) (lf 141300197630113)) (lf 16040943791) (lf 14631256199))) (node (node (node (lf 2483134469) (lf 9150404801462079504412) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360931) (lf 111060070252556) (lf 100617059360931) (lf 100617059360931)) (node (lf 120410282221763) (lf 7969786164642314584102) (lf 120410282221763) (lf 120410282221763)) (lf 3211543)) (node (node (lf 1695889) (lf 128658162090024) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 7305658325498614562824) (lf 4228259887) (lf 4228259887)) (node (lf 14497235140) (lf 1044943977952362558) (lf 14497235140) (lf 14497235140)) (lf 3277145)) (node (node (lf 14563942551) (lf 109956934729780) (lf 14563942551) (lf 14563942551)) (node (lf 105015911211163) (lf 936838892378947604) (lf 105015911211163) (lf 105015911211163)) (lf 1062975421309026468) (lf 109960223064104)) (node (node (lf 12819112095) (lf 7527172407557188288576) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 7453250302382673575962) (lf 15235342531) (lf 15235342531)) (lf 2040055) (lf 1026926274868150283))) (node (node (node (lf 319495) (lf 1026940572277702684) (lf 319495) (lf 319495)) (node (lf 1342097980609806346) (lf 118757993938976) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 114912724082885) (lf 999913477626380326) (lf 114912724082885) (lf 114912724082885)) (lf 3309861)) (node (node (lf 3288473609) (lf 918836590108311596) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 1071957875511640072) (lf 16040452263) (lf 16040452263)) (node (lf 1549304248486510664) (lf 127557846040664) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3457383)) (node (node (lf 972878685320413320) (lf 128658162090036) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 35738356211743) (lf 7305631311597431685142) (lf 35738356211743) (lf 35738356211743)) (lf 136904835916005) (lf 918828887084204043)) (node (node (lf 12953329823) (lf 1117012567241195584) (lf 12953329823) (lf 12953329823)) (node (lf 15369576645) (lf 936838893184253984) (lf 15369576645) (lf 15369576645)) (lf 1153058410315186360) (lf 1026932871938015243))) (node (node (node (lf 352267) (lf 105557411659816) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 14497022040) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 1071957878195994672) (lf 7449731147) (lf 7449731147)) (lf 3309873)) (node (node (lf 12013707411) (lf 9150485875051465343020) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 7305604284502109274124) (lf 12550856883) (lf 12550856883)) (lf 6376054815) (lf 3539321)) (node (node (lf 8043618172539877081226) (lf 128657491673142) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356162593) (lf 936845489583030294) (lf 35738356162593) (lf 35738356162593)) (lf 1071986469458690218) (lf 125353386082356)) (node (node (lf 15235080355) (lf 9150620998433449492552) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 936859783905493024) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140753462083774) (lf 1035953267949748324))))) (node (node (node (node (node (lf 155659) (lf 128658296324107) (lf 155659) (lf 155659)) (node (lf 29140078370853) (lf 1053967670821290060) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035937878814244998) (lf 7305658340891777351716) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 3162371)) (node (node (lf 1663115) (lf 136347495333928) (lf 1663115) (lf 1663115)) (node (lf 1351106279510458380) (lf 15570878534) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027448519) (lf 8191246178216592326704) (lf 14027448519) (lf 14027448519)) (lf 3506485)) (node (node (lf 12013756563) (lf 1026915279752052780) (lf 12013756563) (lf 12013756563)) (node (lf 837769598262853778) (lf 828753600296828940) (lf 837769598262853778) (lf 837769598262853778)) (lf 23623090264) (lf 9060024331)) (node (node (lf 1279039888305635348) (lf 119859653853248) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691421857) (lf 891813891356016662) (lf 106115691421857) (lf 106115691421857)) (lf 15906726093) (lf 136348502523956))) (node (node (node (lf 1335435) (lf 9150359765465805717532) (lf 1335435) (lf 1335435)) (node (lf 1026915284114751620) (lf 136355147104376) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595131529) (lf 1071957877390688292) (lf 128106595131529) (lf 128106595131529)) (lf 3244301)) (node (node (lf 7527046286980976582794) (lf 128656282812456) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915460010125) (lf 6125039683181291503624) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912791167120) (lf 127556637884486) (lf 114912791167120) (lf 114912791167120)) (lf 3260743)) (node (node (lf 47832447049751) (lf 125356808634420) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 936857583540027404) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 23891583012) (lf 1116978477548142603)) (node (node (lf 2214846491) (lf 125356808634454) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933327044768) (lf 6272613645666841002010) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 24696963120) (lf 15704998023))) (node (node (node (lf 11074084997) (lf 981890282352541724) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981531652230) (lf 12349259798) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8043708269824413548682) (lf 114361558679590) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3277083)) (node (node (lf 1433735) (lf 102266124533804) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 7010555456314998652936) (lf 4228243495) (lf 4228243495)) (node (lf 52232775721031) (lf 972891881875374148) (lf 52232775721031) (lf 52232775721031)) (lf 3473761)) (node (node (lf 12416360585) (lf 1117002666804314164) (lf 12416360585) (lf 12416360585)) (node (lf 846779546229620890) (lf 936845489448812564) (lf 846779546229620890) (lf 846779546229620890)) (lf 196819964190758) (lf 125351036780555)) (node (node (lf 12819095703) (lf 1053952276852965440) (lf 12819095703) (lf 12819095703)) (node (lf 55530505183301) (lf 909828290133966874) (lf 55530505183301) (lf 55530505183301)) (lf 16577781943) (lf 128655745875979))) (node (node (node (lf 1630343) (lf 9150611967044938924060) (lf 1630343) (lf 1630343)) (node (lf 129205167038635) (lf 12349390886) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886871693) (lf 114361558712362) (lf 130305886871693) (lf 130305886871693)) (lf 3408169)) (node (node (lf 14026940557) (lf 7379562415175108132908) (lf 14026940557) (lf 14026940557)) (node (lf 4362477613) (lf 8191246156226359771144) (lf 4362477613) (lf 4362477613)) (lf 122610245066955) (lf 3457393)) (node (node (lf 102815008792731) (lf 1026922981836488758) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691372703) (lf 936838892513165334) (lf 106115691372703) (lf 106115691372703)) (lf 136355080093924) (lf 1116987273641295883)) (node (node (lf 864779649745649808) (lf 1117021363334217792) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907840311429) (lf 828759099197227040) (lf 125907840311429) (lf 125907840311429)) (lf 17181802684) (lf 126452897726550)))) (node (node (node (node (lf 548883) (lf 136355146424440) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 125358956118102) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166964805) (lf 7305676355290286866468) (lf 48933166964805) (lf 48933166964805)) (lf 3449251)) (node (node (lf 81000833945388945089052676) (lf 109963645616168) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511147) (lf 15973810286) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966972619) (lf 972891880533196848) (lf 14966972619) (lf 14966972619)) (lf 3309887)) (node (node (lf 29139004465171) (lf 1117012565899018284) (lf 29139004465171) (lf 29139004465171)) (node (lf 1499191) (lf 7453250294686092181516) (lf 1499191) (lf 1499191)) (lf 23623041056) (lf 85770966990876)) (node (node (lf 88521223397525) (lf 918844287629230152) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197744817) (lf 936856484699471894) (lf 141300197744817) (lf 141300197744817)) (lf 15906480301) (lf 100064618528822))) (node (node (node (lf 1597603) (lf 85767678754844) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 12349145096) (lf 30239724216359) (lf 30239724216359)) (node (lf 7969930299079227113608) (lf 972891879727890468) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 3211535)) (node (node (lf 385055) (lf 125351037157416) (lf 385055) (lf 385055)) (node (lf 8707655931444491223180) (lf 828752500516749320) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728659) (lf 15570960568) (lf 1728659) (lf 1728659)) (lf 3162443)) (node (node (lf 10256777044239291965446) (lf 900825483422728244) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16711688377) (lf 999913475881549836) (lf 16711688377) (lf 16711688377)) (lf 130307766132933) (lf 9060122664)) (node (node (lf 2080595991) (lf 15705260218) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 7453223280784909303834) (lf 5033746499) (lf 5033746499)) (lf 2023651) (lf 900825487650652224))) (node (node (node (lf 13221601413) (lf 981894680399118364) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 12349292570) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634058124478159274122) (lf 7969876236634862157862) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3473693)) (node (node (lf 1695919) (lf 119858310578220) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 7969786148149640167432) (lf 11879702695) (lf 11879702695)) (node (lf 1540282755513507910) (lf 972891882009591878) (lf 1540282755513507910) (lf 1540282755513507910)) (lf 3375461)) (node (node (lf 14563942537) (lf 15704178740) (lf 14563942537) (lf 14563942537)) (node (lf 12685107357) (lf 1044942875622146068) (lf 12685107357) (lf 12685107357)) (lf 131407277777063) (lf 136348502523944)) (node (node (lf 1318945) (lf 1053954475876253760) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 7969903251635556663322) (lf 125907571876035) (lf 125907571876035)) (lf 25233924184) (lf 119860190306376))) (node (node (node (lf 79791760605864921497911300) (lf 94561490010152) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6862972516324592599178) (lf 111062083518506) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 936861435992506508) (lf 1044953872214982698) (lf 936861435992506508) (lf 936861435992506508)) (lf 3309867)) (node (node (lf 14027071633) (lf 1053947877464211500) (lf 14027071633) (lf 14027071633)) (node (lf 106114751766673) (lf 8191327221019652587528) (lf 106114751766673) (lf 106114751766673)) (lf 122060489244874) (lf 3252619)) (node (node (lf 120409073885339) (lf 8412580088802280210486) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325111) (lf 7305658333195195957270) (lf 12819325111) (lf 12819325111)) (lf 131407546245323) (lf 105562176487476)) (node (node (lf 2886000675) (lf 128656282927176) (lf 2886000675) (lf 2886000675)) (node (lf 56629748359235) (lf 114361558630432) (lf 56629748359235) (lf 56629748359235)) (lf 16577847519) (lf 126458467762187)))) (node (node (node (node (lf 1138821) (lf 102265050693660) (lf 1138821) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 128658162090070) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1477229061188665412) (lf 7305703376888051138596) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 3178761)) (node (node (lf 112711552868493) (lf 136351925076008) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 5903633718300100444168) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 8191327243009885143088) (lf 16040845519) (lf 16040845519)) (lf 3440961)) (node (node (lf 1220755) (lf 102266795638836) (lf 1220755) (lf 1220755)) (node (lf 105015777091763) (lf 891813890684928012) (lf 105015777091763) (lf 105015777091763)) (lf 15369789603) (lf 102265050595339)) (node (node (lf 103914386186381) (lf 1035937877941076040) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557105825) (lf 8191246163922941165590) (lf 106115557105825) (lf 106115557105825)) (lf 16040943847) (lf 105565599039499))) (node (node (node (lf 2483101701) (lf 1116978477548339228) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 90169349013516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 7231916401692590342182) (lf 1663051) (lf 1663051)) (lf 3227925)) (node (node (lf 1187975) (lf 126458467762216) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 1044925282630533128) (lf 1433647) (lf 1433647)) (node (lf 14564352149) (lf 936857586895470654) (lf 14564352149) (lf 14564352149)) (lf 3490125)) (node (node (lf 12416376981) (lf 1035933474257109044) (lf 12416376981) (lf 12416376981)) (node (lf 103916399583387) (lf 7231799298206673846292) (lf 103916399583387) (lf 103916399583387)) (lf 1062977070778040516) (lf 12482576395)) (node (node (lf 86441664369572614550798358) (lf 1117018064396681316) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 15235326147) (lf 828755800259641370) (lf 15235326147) (lf 15235326147)) (lf 1859763) (lf 119859652853771))) (node (node (node (lf 1105927) (lf 1026906483659030556) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 12349341728) (lf 1400875) (lf 1400875)) (node (lf 182524098199564) (lf 1044943976341749798) (lf 182524098199564) (lf 182524098199564)) (lf 3178785)) (node (node (lf 2214731789) (lf 981884785868062764) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 891813890416492552) (lf 12819226795) (lf 12819226795)) (node (lf 8120901719) (lf 1044953874094030918) (lf 8120901719) (lf 8120901719)) (lf 3539301)) (node (node (lf 972865490509791368) (lf 15705260084) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 864795044787617948) (lf 127557308678164) (lf 864795044787617948) (lf 864795044787617948)) (lf 9076870068535266394278) (lf 864785695515344940)) (node (node (lf 10625612834976808796176) (lf 1026940574693621824) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13758963909) (lf 6125057710773940551712) (lf 13758963909) (lf 13758963909)) (lf 141303956185273) (lf 1117002666804314119))) (node (node (node (lf 1138699) (lf 128654403534888) (lf 1138699) (lf 1138699)) (node (lf 8633913991695749628042) (lf 15570698288) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 114361558761520) (lf 1695823) (lf 1695823)) (lf 3506477)) (node (node (lf 1812111379) (lf 981894681472860204) (lf 1812111379) (lf 1812111379)) (node (lf 864788446912544912) (lf 7453160222693544607756) (lf 864788446912544912) (lf 864788446912544912)) (lf 999919527894007962) (lf 3449251)) (node (node (lf 8043492070650799079562) (lf 1026920777310191670) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819292319) (lf 7231916392896497319958) (lf 12819292319) (lf 12819292319)) (lf 131407411962027) (lf 9060401204)) (node (node (lf 15235063971) (lf 1117012567778066504) (lf 15235063971) (lf 15235063971)) (node (lf 56630687883331) (lf 7305793446681575456800) (lf 56630687883331) (lf 56630687883331)) (lf 140753999085790) (lf 136354072715384)))) (node (node (node (node (lf 1204359) (lf 774704901304713244) (lf 1204359) (lf 1204359)) (node (lf 94569074278532) (lf 128658163056740) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035271) (lf 1044931881579446308) (lf 128107132035271) (lf 128107132035271)) (lf 3293449)) (node (node (lf 112711552966797) (lf 128655745876008) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915728511141) (lf 936831194992132104) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912791199944) (lf 127556101013566) (lf 114912791199944) (lf 114912791199944)) (lf 3547567)) (node (node (lf 1220741) (lf 1116992771199516724) (lf 1220741) (lf 1220741)) (node (lf 7010591510958326464662) (lf 1071957875780075532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15772442819) (lf 1035913683047514123)) (node (node (lf 846764701413228692) (lf 1026932877709574220) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 7121298999747529801888) (lf 999913476552638486) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16040911055) (lf 14631256203))) (node (node (node (lf 2483200005) (lf 900822190525055004) (lf 2483200005) (lf 2483200005)) (node (lf 127005875298467) (lf 13959790604) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206375243971) (lf 8191147093527231856678) (lf 129206375243971) (lf 129206375243971)) (lf 3227927)) (node (node (lf 1302667) (lf 1117018059967332392) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 936839991085285384) (lf 7449485359) (lf 7449485359)) (node (lf 14497235092) (lf 972891881472720958) (lf 14497235092) (lf 14497235092)) (lf 3342681)) (node (node (lf 14563860617) (lf 119860189790260) (lf 14563860617) (lf 14563860617)) (node (lf 102816351084699) (lf 6494001592850987663380) (lf 102816351084699) (lf 102816351084699)) (lf 1062977070777794724) (lf 9060401192)) (node (node (lf 14966595743) (lf 900825484362317888) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 936842191316533274) (lf 14161633475) (lf 14161633475)) (lf 16712130791) (lf 1035933476472012864))) (node (node (node (lf 581639) (lf 1035947771532460060) (lf 581639) (lf 581639)) (node (lf 102816082665643) (lf 96768029491236) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323595) (lf 127557308825638) (lf 130306155323595) (lf 130306155323595)) (lf 3162407)) (node (node (lf 3288604689) (lf 119859251085356) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 7969849198544423469064) (lf 16040583343) (lf 16040583343)) (node (lf 16711885001) (lf 1071975472529522776) (lf 16711885001) (lf 16711885001)) (lf 3285391)) (node (node (lf 1269787) (lf 1117018059967332404) (lf 1269787) (lf 1269787)) (node (lf 11732417495893667069982) (lf 936836693489877014) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 128108608659657) (lf 119858310512651)) (node (node (lf 10805813393) (lf 8486529200181396406336) (lf 10805813393) (lf 10805813393)) (node (lf 13490495621) (lf 6494001599448057430048) (lf 13490495621) (lf 13490495621)) (lf 1153058410315055288) (lf 1035940071326973963))) (node (node (node (lf 614411) (lf 112155286732840) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 14899675230) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 7305766433879904206896) (lf 6375989319) (lf 6375989319)) (lf 3375413)) (node (node (lf 14161191059) (lf 981896880496148524) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 7453178237092054122508) (lf 12282388643) (lf 12282388643)) (lf 14967070927) (lf 3187075)) (node (node (lf 1286173) (lf 1117012566570106934) (lf 1286173) (lf 1286173)) (node (lf 175926223028272) (lf 8191147084731138834454) (lf 175926223028272) (lf 175926223028272)) (lf 1071986469458493610) (lf 125351036878859)) (node (node (lf 12013887651) (lf 1117021363871088712) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 972891879459455008) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 135255903944894) (lf 128658162376804))))) (node (node (node (node (node (lf 286731) (lf 1117019160485757030) (lf 286731) (lf 286731)) (node (lf 24741763391493) (lf 9150611993433217990732) (lf 24741763391493) (lf 24741763391493)) (node (lf 1035941177416278150) (lf 936839992964333604) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 3195139)) (node (node (lf 1155085) (lf 119858981683240) (lf 1155085) (lf 1155085)) (node (lf 1351104630041640972) (lf 14497218648) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966989007) (lf 1044943977012838448) (lf 14966989007) (lf 14966989007)) (lf 3522869)) (node (node (lf 14161240211) (lf 1116987273641639980) (lf 14161240211) (lf 14161240211)) (node (lf 20669964324) (lf 7305658327697637818380) (lf 20669964324) (lf 20669964324)) (lf 193520355442720) (lf 105562176487435)) (node (node (lf 1279039888305635340) (lf 1026926280639807552) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691389105) (lf 114361558548502) (lf 106115691389105) (lf 106115691389105)) (lf 15906726061) (lf 136347495333899))) (node (node (node (lf 1597579) (lf 102265050791964) (lf 1597579) (lf 1597579)) (node (lf 125355869642884) (lf 9150621013826612281444) (lf 125355869642884) (lf 125355869642884)) (node (lf 128107668971721) (lf 7305766427282834440228) (lf 128107668971721) (lf 128107668971721)) (lf 3260685)) (node (node (lf 7527046286980775231620) (lf 1117002666804314152) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 6493974564656153624584) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912656949392) (lf 114362766786634) (lf 114912656949392) (lf 114912656949392)) (lf 3342663)) (node (node (lf 10256632915856606773254) (lf 126456320278580) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953526455) (lf 8191246158425383026700) (lf 12953526455) (lf 12953526455)) (lf 195719848296484) (lf 94567060045864)) (node (node (lf 2214846487) (lf 15704997974) (lf 2214846487) (lf 2214846487)) (node (lf 9445602263833815416992) (lf 7305631313796454940698) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 24696963120) (lf 15704997899))) (node (node (node (lf 13221568645) (lf 8412580074508629049372) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 13959872534) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634004080183119200394) (lf 127555698212902) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3293467)) (node (node (lf 1695879) (lf 864785690750517292) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 7231916385199915925512) (lf 7449468967) (lf 7449468967)) (node (lf 52232775720983) (lf 127557309071428) (lf 52232775720983) (lf 52232775720983)) (lf 3490145)) (node (node (lf 14563844233) (lf 1117004865827602484) (lf 14563844233) (lf 14563844233)) (node (lf 855786745484361882) (lf 114361558532116) (lf 855786745484361882) (lf 855786745484361882)) (lf 131407277777123) (lf 126452897726504)) (node (node (lf 14966579351) (lf 9150485886046581620800) (lf 14966579351) (lf 14966579351)) (node (lf 11953832472922519257092) (lf 114361558581274) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 2039929) (lf 1116998269764829248))) (node (node (node (lf 1122313) (lf 1053968767111708700) (lf 1122313) (lf 1122313)) (node (lf 129204361715875) (lf 13960003622) (lf 129204361715875) (lf 129204361715875)) (node (lf 114912724033677) (lf 127555698245674) (lf 114912724033677) (lf 114912724033677)) (lf 3457321)) (node (node (lf 11879456905) (lf 864785692227010604) (lf 11879456905) (lf 11879456905)) (node (lf 4362477609) (lf 972891877848842248) (lf 4362477609) (lf 4362477609)) (lf 122610245066907) (lf 3482023)) (node (node (lf 120407194837147) (lf 1116994974384062518) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953575607) (lf 8191093041535610290198) (lf 12953575607) (lf 12953575607)) (lf 128108541542600) (lf 100064618266676)) (node (node (lf 1335331) (lf 9150503904843137646664) (lf 1335331) (lf 1335331)) (node (lf 15369543813) (lf 7305703374689027883040) (lf 15369543813) (lf 15369543813)) (lf 17248936159) (lf 126450683002891)))) (node (node (node (node (lf 548899) (lf 136355146301451) (lf 548899) (lf 548899)) (node (lf 55528088969221) (lf 126458467762262) (lf 55528088969221) (lf 55528088969221)) (node (lf 40136939708425) (lf 828759099465662500) (lf 40136939708425) (lf 40136939708425)) (lf 3482023)) (node (node (lf 81000834017446539126980612) (lf 14631256104) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 5534653800828964536328) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 999913478297468976) (lf 16040714443) (lf 16040714443)) (lf 3350935)) (node (node (lf 29139004465157) (lf 9150611975841031946284) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638307581975) (lf 828759097855049740) (lf 34638307581975) (lf 34638307581975)) (lf 15504023779) (lf 774704900767711243)) (node (node (lf 103914654638235) (lf 109963645730888) (lf 103914654638235) (lf 103914654638235)) (node (lf 141300197744801) (lf 8191237156723686408214) (lf 141300197744801) (lf 141300197744801)) (lf 1067481769849749676) (lf 1026920779659116598))) (node (node (node (lf 7158066364012550996100) (lf 119857236836380) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 13959757832) (lf 56628540153895) (lf 56628540153895)) (node (lf 8560262138234951729288) (lf 127557308809252) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 3244303)) (node (node (lf 647215) (lf 15704178728) (lf 647215) (lf 647215)) (node (lf 8707709976289488486540) (lf 7305649318299359805448) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569923) (lf 127557845844056) (lf 14698569923) (lf 14698569923)) (lf 3391821)) (node (node (lf 12282159251) (lf 918839882200645684) (lf 12282159251) (lf 12282159251)) (node (lf 136352328261814) (lf 127557308612620) (lf 136352328261814) (lf 136352328261814)) (lf 130307766132901) (lf 3489988619)) (node (node (lf 4228112411) (lf 136354073100408) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 6272640667264605274138) (lf 13356277955) (lf 13356277955)) (lf 2023635) (lf 918839886160166976))) (node (node (node (lf 11074183301) (lf 1053952274437046300) (lf 11074183301) (lf 11074183301)) (node (lf 26940786647049) (lf 111061009776666) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 936857585284857894) (lf 1679437) (lf 1679437)) (lf 3490077)) (node (node (lf 7600842271574581133446) (lf 1026915279751774252) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 8191147077034557440008) (lf 12819243183) (lf 12819243183)) (node (lf 1540282755513507862) (lf 999913479773864006) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 3391845)) (node (node (lf 14564139169) (lf 136347495612468) (lf 14564139169) (lf 14564139169)) (node (lf 12953559213) (lf 936857584076898324) (lf 12953559213) (lf 12953559213)) (lf 128108608413863) (lf 136347495235595)) (node (node (lf 4362346527) (lf 119859653034048) (lf 4362346527) (lf 4362346527)) (node (lf 13758931139) (lf 8191264180520473935898) (lf 13758931139) (lf 13758931139)) (lf 25233924184) (lf 1026930675263766600))) (node (node (node (lf 9740205152082650513412) (lf 864785690750451752) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8633859947400709554314) (lf 13960036394) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062963875027697804) (lf 882806693846089776) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3391789)) (node (node (lf 14027202705) (lf 9150449846254446313516) (lf 14027202705) (lf 14027202705)) (node (lf 864788446912544912) (lf 8781623031379431981064) (lf 864788446912544912) (lf 864788446912544912)) (lf 122060489244826) (lf 3375481)) (node (node (lf 120409073901723) (lf 9150449851752004452406) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325103) (lf 936839992024809494) (lf 12819325103) (lf 12819325103)) (lf 131407546245291) (lf 105557411659787)) (node (node (lf 11208532131) (lf 1117002666804428872) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 127555698163744) (lf 47834058006599) (lf 47834058006599)) (lf 16577847487) (lf 15705260043)))) (node (node (node (node (lf 1204357) (lf 119857236738076) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 1117018059967332438) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1477229061188648968) (lf 936845490522554404) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 3211529)) (node (node (lf 95118293049477) (lf 900825483422728232) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125925) (lf 6493929528659879837704) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125297862) (lf 1044953872617635888) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3473729)) (node (node (lf 10537312403) (lf 864791188308672564) (lf 10537312403) (lf 10537312403)) (node (lf 105015777091751) (lf 909828289194442764) (lf 105015777091751) (lf 105015777091751)) (lf 15772475619) (lf 864776894657298443)) (node (node (lf 103914654638221) (lf 128656283746376) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115288670369) (lf 1044943975268007958) (lf 106115288670369) (lf 106115288670369)) (lf 131407411994831) (lf 109963646132296))) (node (node (node (lf 4630585349) (lf 981884784794320924) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 96766418878476) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175202411205714526218) (lf 7305703377987562766374) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 3293461)) (node (node (lf 1302673) (lf 15705260072) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 6494001586253917896712) (lf 3288719403) (lf 3288719403)) (node (lf 14161584277) (lf 7969885257028256448574) (lf 14161584277) (lf 14161584277)) (lf 3539277)) (node (node (lf 10805764233) (lf 128655745876020) (lf 10805764233) (lf 10805764233)) (node (lf 105015911276715) (lf 936831195797438484) (lf 105015911276715) (lf 105015911276715)) (lf 1062977070778040484) (lf 105562176487464)) (node (node (lf 10805829787) (lf 1117019163908309094) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 7010528444612839030810) (lf 13624729795) (lf 13624729795)) (lf 1728691) (lf 119859653468224))) (node (node (node (lf 73735) (lf 128653330137116) (lf 73735) (lf 73735)) (node (lf 10994466657705893576714) (lf 108862389141536) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1495237412451287052) (lf 936859784308146214) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3244321)) (node (node (lf 3288473613) (lf 8412535047308448284716) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 114361558433800) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882121) (lf 127557309120586) (lf 66526426882121) (lf 66526426882121)) (lf 3359079)) (node (node (lf 972878684649324680) (lf 136354072559668) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1564735) (lf 1044953870738587668) (lf 1564735) (lf 1564735)) (lf 9076843046387410583718) (lf 864785690750451723)) (node (node (lf 10805829789) (lf 1035947773948379200) (lf 10805829789) (lf 10805829789)) (node (lf 125907840344261) (lf 6493992592248802672672) (lf 125907840344261) (lf 125907840344261)) (lf 136904835801273) (lf 1117002667811340360))) (node (node (node (lf 106507) (lf 1116987273641295912) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 13289062470) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 999900284157935664) (lf 5302214727) (lf 5302214727)) (lf 3522861)) (node (node (lf 10134659219) (lf 8412616112101741101100) (lf 10134659219) (lf 10134659219)) (node (lf 105564995960976) (lf 936831195260567564) (lf 105564995960976) (lf 105564995960976)) (lf 1826911) (lf 3473785)) (node (node (lf 8043618172539944263818) (lf 1116992771199778870) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 7084410014100092207262) (lf 7305703369191469744150) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 131407411765419) (lf 14630838324)) (node (node (lf 11476983971) (lf 1053967670552854600) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 936856485370560544) (lf 56630687948871) (lf 56630687948871)) (lf 140753999085758) (lf 1035953267681312868)))) (node (node (node (node (lf 1335431) (lf 981879287236100124) (lf 1335431) (lf 1335431)) (node (lf 125355869642914) (lf 1117018066544164964) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912455614601) (lf 891813892295540772) (lf 114912455614601) (lf 114912455614601)) (lf 3326217)) (node (node (lf 6346382602072256233604) (lf 1116998268757737512) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 7969669054559328321544) (lf 97318390243469) (lf 97318390243469)) (node (lf 941365585509941392) (lf 114362364133444) (lf 941365585509941392) (lf 941365585509941392)) (lf 3195205)) (node (node (lf 10537312389) (lf 105565599039540) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 936853185493450764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15772442787) (lf 128653329661963)) (node (node (lf 846764701413228684) (lf 1035940076964331596) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9445602264933595545776) (lf 127557308694550) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16040911023) (lf 125356808634375))) (node (node (node (lf 4630683653) (lf 119859250954268) (lf 4630683653) (lf 4630683653)) (node (lf 819750800901554310) (lf 12349243412) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314784459) (lf 1044931881713664038) (lf 129207314784459) (lf 129207314784459)) (lf 3277079)) (node (node (lf 1433739) (lf 1117019159478976552) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 7969741112153366380552) (lf 3154468903) (lf 3154468903)) (node (lf 118761350267028) (lf 1044953873557159998) (lf 118761350267028) (lf 118761350267028)) (lf 3318163)) (node (node (lf 14564139159) (lf 1026930672914726964) (lf 14564139159) (lf 14564139159)) (node (lf 855787295844221098) (lf 7231871355800711905300) (lf 855787295844221098) (lf 855787295844221098)) (lf 1892455) (lf 5771689995)) (node (node (lf 10671579287) (lf 981894682815037504) (lf 10671579287) (lf 10671579287)) (node (lf 15235375299) (lf 8781415875692177211418) (lf 15235375299) (lf 15235375299)) (lf 16712130743) (lf 1035933474257109003))) (node (node (node (lf 1122439) (lf 128657491460124) (lf 1122439) (lf 1122439)) (node (lf 129204361732267) (lf 13959987236) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724082829) (lf 1071971071664439334) (lf 114912724082829) (lf 114912724082829)) (lf 3211559)) (node (node (lf 9731940489) (lf 1026922981165400108) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 936856483759947784) (lf 1450033) (lf 1450033)) (node (lf 1777865) (lf 130857454665838) (lf 1777865) (lf 1777865)) (lf 3375473)) (node (node (lf 10404098780955983101962) (lf 1117019159478976564) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691405495) (lf 1044923084546768918) (lf 106115691405495) (lf 106115691405495)) (lf 136904835915977) (lf 1026915279751708683)) (node (node (lf 12953329821) (lf 1053967670015983680) (lf 12953329821) (lf 12953329821)) (node (lf 125907571875973) (lf 7305658338692754096160) (lf 125907571875973) (lf 125907571875973)) (lf 2105581) (lf 128656551280651))) (node (node (node (lf 1155211) (lf 14630158376) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 1900728) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 7305793455477668479024) (lf 7449731143) (lf 7449731143)) (lf 3391797)) (node (node (lf 10403111059) (lf 8412634126500250615852) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 7305631306099873546252) (lf 12282388627) (lf 12282388627)) (lf 14967070879) (lf 3219847)) (node (node (lf 18143888236565) (lf 9150611981338590085174) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028256) (lf 8781442895090918227990) (lf 175926223028256) (lf 175926223028256)) (lf 1062978719843958954) (lf 126452897726516)) (node (node (lf 15235113123) (lf 128656551362636) (lf 15235113123) (lf 15235113123)) (node (lf 127007083520195) (lf 127557308776480) (lf 127007083520195) (lf 127007083520195)) (lf 2105593) (lf 128658162089995))))))
set_option maxRecDepth 524288 in
private def p23230 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22c6c2825684b301ec13c81eb04b10ed631a811087670ed41d985b88ddb012c153846901451b9e2ff8d068dbb186403443238bae15a218ec31d0b620c8a12cc2b704b11b6e03b8d6e8db301dc6ca46d781d6340a369c1a71b791b460d38da08d9301dc6d4406d80ae01b2034c05700d101be02b806e80d7015c035407180ae01c2119c05b0465023e03b808e82bf01e40af416180f205821fdc05d07f5022e03b808a87f301741fc43fd80ba0ff211bc05b046d08e602d8238846b016c11a412980b204a2095c059025504b602c812c824f0164093443780fa10da046c0770119096e03d825a8d8f1bd436c46a98dea1aa2357c6f50da11ab638086ae8cdf1c0433746498e021922008c6ed002118d637686348c571bf431546058dfa181234ec6fd0d591a6e34e869a8d0f1a7434346778d3a19da328c69d0ca106d636481b48d7f1b2436346b58d921ad2327c6c90c9d1af637386da8d671b9c35946ab8dce1aaa35dc6e70da51a7e38186d68d1f1a3c35e465b8d7e196a32cc6dd0d75181e37f86068ca71bfc34f46098dfe19620dac6530369004630480108c0f181c00846058c0a00426aac5bd1aa934e60418d389a6b020c69a4d37810634da149c0830525107e032841e9a2703b46824445810a1112053c07f014d028e03f80a2847f018c11f4447810a111a225c0850895090e03182428483018c120424580c6091213ac08304e909b6041826c84df020c1374271810609c2678c08319e109ce041827299eb020c67a413180c204c2050c07f0141027e03f809e814b01fc052407380be01ca675c08119d505d6040817482e702040b94179810205e2202c0650809101e03284069a130edc689466981d23422123c063048d096633482588c67185c37f86330221373e2c485e49b9b09dc10e4dcb8a3a00ba6e4c4670941371e34186738dce19ca6b9c0db1ae537162c682aa9b870d3c6764dc18b1a11aa6dfc53107d1102603284088d1b0d2c1a143a58d7e1a321cec3a50bc20e726dec0f3024d36ee1588db981c60bda6dbc20d19dd36d6097810899e7020c6794db380be01140394db1892215626b7cd6f011d36be16882f68dd71a8430a460b8dd61a7434d83808893021422440b18162182c094444d810a11326d6c063059a033a6d5c0bb019a0bca331c30f0cc536a6018808e9b4f02ec17b4da58c3219aa6d1cd6f0115368602b81289b3f02dc06482f29acf0f4429d462b8c5602c26b1c057049600d4034466380ae359c35f86630466002c0018d629acf015c30e86411acd367613b82ee8c5b0044058862d0c0d19b635f866c9b3707c415746a78d1e1a9a6b7cd6f016136660f8821c9b2f038c1774d9580ae034c045806b1b2718643124d918192362212bc07b04ad363e12886670ded363617083809b17015c06c81a703aa049c31c86569b1302dc17b4d8781d60bda6c2c66d0d7e18a26b8c07f01c60a7c6b84d838cf21a526c0c3e10a7535fe34186678dce199a6bec55b0a6d1bce173837c8cf31bd437946698cd219e41744d7b8912033a6b6c0df1ad935e60a88145097935de37e86688cc31bb433046198dda18626b9c05b049a35ca6bac3071a9f353c2e54d73806601a2311c6ff0c4535c6025809e9ad3016c6b44d6f8c561bf43104d6d80fe010404f462f8c5e02c26b5c0b107f618bc351c6ed0d4535a60f682349acf01a400081269a1301146844d61810a19ee24180ce8c7b182c05846398dda18f2305c63d0dda18ba107c60b0cf5082e37e8638840f081c107820b119d191636e86448857109421584ba8cbb358432e4d658dfa1972350c6fd0d4118b637f862c9ab703740ea80b11ab619520bbc08102ed358e09380690c72358637e86149abf1bfc31942278106089a6aec60b0cc5089e16a8270843f087c00c82269ab71bf431546e580c60b640f7823e8c1f183c3724d5980ca0ebc2024d57803600b410e468b87b612ea0bdc08102f5184e26c8d2e83f7184c34541f983f207ec2dc4d5589ba354e2af85d89aa3042c0aa4d4f8de219fe380867e9a9b12a46a5c3d509751836379860d0d2a0df26a4c2df06f9351e25484bc8c231b1c308869906fd351668a802e9a870dfc18986918d221a2638186889a83077408d819c9a7f08bc1884d3d8b7617da35cc7030d7134ee1a08343060209ba340c6f50d0134e60ff82d704dd34de16a826c9a6b0b4c1374d338b120f842354d318b0a10fc2354d2f8b921414253c6f30dea1b0a24ec49d0176129a696c5ff0bb534ae0f981f1068934a61a08345010607c416a826e852707c4149826c9a4f0d8c1a04cfd876e33f2692c08509160edc22646798dfa19e2691c34b0689348605b80bb0a01347e0e385009a3b180468dc34f0bc9100e03284029a331a9431fc6dd0c7d345e06080c7005d34560f981f50b71344e032848b0805344603285d90b7a1022687c4871a1b06f42804d0b816a030c0f24d0980be10a40394d078b761772682c4870949340e17b80c903c9340602f842500e533fe2dd85c10ac533f6042848b0889107e242841f080533ee2c68cf986a6179267bc3510bc933d62b78cf385ae09c2678c1f704d933be2e585250de21b3e38086ce99db16342f24ceb820e05d2674c4ab095a00ba673c2e50b55091e0fb82d3048d3396269841499c70b941404ce1845e094220ac3f30829) (q (ReplayFast.packedGroup 6 0x194030805f15da2a842648ae4872b3c4403185bb0bfe17e43c68c5b072a30f439e832d05ce1ec23c6c73d1e221e3419680c5016a093412582f70b7613842ff85d90026007c6478c1b1a861584111478d8b7613842ff85d90bf23c4402f8ae91a860e542af8acf0e7a1f94173822f0f620ca43c64f1189c21b9a787c06100ca031c05a84a519b22e74667841109921f2a786c7e50f1a08bc39e4f0b8b06111a568c24915a13c26009801f0b1216341124e5186a63942783c16d03390d6630283590c553c1606280b505ed3c0e1b18f0186920e8a77fc5010bf13bf6031806106da0bec1924efb80c6017c5758c5d049630ba77cc24d0496303a77bc78b045e1f421acc35906213bd603280630a1e155a779c013003e088a778c55b0e8d350e06380b5094906b60d681af1a853bbe2d985b704013bb61a583409dd70eac20683f89dd307a416382349dcf006c0108027005a33a425f4ee58a2e1602322c5970a2e154a31ac46307621112313c5c30bed057e273817a801707e411f400384f6000c0af8001001618d2001c6470c8a19b431382570006022a771c34d0bc918d615b86349dc30efc2dc4edf816a02cc1d88051005d040e08181309dbb037c0394edb87ce013c29d47a38f46173a729c3491ca51dee76d8743040a1dea76dc21304121cb276cc6f10d9e148a76bc5c10be93b5626e8d4a9d3b170c1b38e9c9da70f142914ed18bc6067c0ce804901453b3e21f84709d87143c76143df86a6163404e82ae879b0f341ef802e9d9b01340534ecb89ba159a764c6af0dc53b1e1ed842e9d8b13dc2844ec38aba14d2760c2090a4d3af63018ebc9d7f021404084f09d7b13842ee4ebb8c02373a75cc5010bf51a1e18486871d6f1bec2e44eb580fe020c15782a90b160c4a759c5251d631aec3414eaf9d461e72756c07f01020682755c07f0102046c0d04ea9840a35d2753c5850c021792752c6790b953a8e04280811bed3a8603f8081033d3a7e2c58d1c9d3b18042fc45478a8e16e274dc60f0b453a6615780bf01660bda189c015004a088a0fdc3130b9207ec37d4e97894a11ba2d3c2df0b4d3a5605f80b305e53a4e16981f704813a2e1668e8a9d2301340514e8f83fa07fc2dc4e8d8b7207fc1a24e8b83de0902744c0ef0945181602d81e90c0911e603e84790c553a1e06d8c169d0b0124071828f01453a0e0e0833b02e53a060758e7f837a033a73ec493080d39ee16582f29cf30b2c1458e7783e209b273ac1bb059e0e2c1bb4e6d9cda033c04083449ce71694738c60f0ded1a3e2c085850889187e347861e8c6b09ec31a4e6f859e0dda6f4c0d30062381c24f817d1bd139b604182d5019d39ae082817a9cd3181c30b40b180b202c26d2cda504ad399e13d8e6583da095a731c0530a62088a730c053005d397e28c8e5d8b8a16e213cc2b703d609e412b4e5b837e396607f81308c7b069c31e812c9caf070419d82d506ed0be619d8d3685e30be405c82f09cab1a0434a4e5386be0bec19f4e51813a068a727c6cf0a49393607c81729c970f542614e498b6614d2723c4a90975391607284a29c87180c19685dc9c83162c2f24e3f8c1e16aa71ec0e5014538ee25484c09c7301dc03d8e209c6f02740b681a09c6b12a41f084c09c670f6c2614e3184ca348a717c4f709dd38b62888578901310fc276480582da13ba3f3c515005d1f7608f84c08e931454289802e8e3b1d243ee86f90d7e17fc404871d0fce13543f6c4f70a091f763a485ff10121f9c3dfc4d50b911c763f6880509521d2430087bf00fa01dc27684ef087e1f7422a86b70ca2385438e4e2b895213b2714c16d1c4f12a42774e258b5e13b23d1cd8306fd1c763d1816d0e39388e08d84bc9c430b941424e138b1a1fe61a585e48f031adc33b82868ec309942bd47498ff238843df87a30bca01dc03d8e13069619343b087810ce60a1c10287489c431e8c3fc8e1f8692179270ec265067d1fe63fc8e1b1c3a1f7270dc07d00ee11523fcce1b0ff2160c4024e1b8d6e19dc03b807b100a161c70d87609c3b16144024e1b850e08243a44e1985be07341d14e178be20d0270ac07900ee3842709c07900ee0d3438e8e1183a2061a707c6b30c99001e3178007046911ee03e847b0c55383600b821c88330ebc20c84029c1701340504e09809e088a703c0ed03c938160c1808a9c07145c2bc46eb806e103c1fd86eb00d538060df80ff02e537fe2c684709bfb139c6754d01808e34026fdc1b1061e049a6f1c5831bc537e60b98177020e13b2191c4270645372e28f8dca9bef12a42794df585460e321ddc3bb077216e21cac2cf070e37c21c6c39b072a17921c1c383071a17926f9c353056108ce0f48d630cba08ca6e3cdc7050137c607782f69bdf0e442f24ded8b0a15fa6f5c5110a6937a6227808c9bcf07241bb40f781ee04c26f2c4910811378e288857e9bc30ebc6efc4910805377601880d30c69376e0c081109bb312142014dd7860e19fc349837c9bab345411142a781c21292152c2a7054a17926e9c5d70a7e15a26e8c02d07d136f61da862e9b53072428047018e020dda6d0c3af0811365600f821c9b0b09dc0514d6f9a2a0892683c17d0221340e6b98703806618ca380c2dd0be90ab62c382aa85530ab42f182a88dff16142f246dd8dba189237ec63300d11bd62c382ae8c6b) (ReplayFast.packedGroup 6 0x15400043f18816350c2eb844f07e22d145d0cba10db73c141ccc3991bdd0fc6069803100c62d0402a8013003e093415c83f10db62cec13b8ba78a6208825a9c0c7016a2e9a352c05f018e02d43524b4780ca31345a784b907212aa6626839109722d1a385c24b0e790e465778391189a32ac5a98cc30e16017c0a08aa8999f019402f8ae0998701940308ccf18a2334c5c88c83098e330a669c0651999333e0318061082231645cd8cc91919000606d824d057218ac0588615000201a2664c4cb1987093439e4391872231345a9c0650c7a2d3c2088b528c7b017c54943918c7a31341c88caa9553140c554439187223c1231ec40b018e02d431e84a5195701946648ca3082232aa65ec05f17fa2baa31ecaef0c7a0e647824c059986104c66a463d8bca050431e8f0497fb104466d463d8816350c02f8387199e18f4385832d17423012385c05f15cd18f623e806300c201542088bfd18b22e6c65e80d909961c2c31e4ccf8816350c0328cd1065a2e82602c41115d52c1e75885268dbb332c06d806500c63014583803504fe1b743644ccb85be09343b34cc980be2b5a330c34b02e50fc615c81e904fe1b6c04783f10c4a198411a4cb99a9e0c2265bc0c5016a0bca64ac16d05f60d02642c5c31df931862c885a298b719fc1844c53861e32d2628c06500c6313a626c40b1a852d2e06380b509412bbe20580c7016a017c5a58aef0d4b129454940058d4a1a8c31f862f000a04a261ec22f0e992bbe1188aef1696102c06380b500be30f42528ad6987b05245a58c1b80be031c05a840b094a2b9a568c50f0a6d2b065688ac08e471c8c0e887c6981315ac2b4850f0a752e8606280b50ad6162c1794b4b969630240a48ba09813306c2088d2f183610442078c091696102c11880c7016a018c00f84a518b2331461e8c2d04961d3261ec5311c11306e1188aef0816031c05a8065187930265a58ba11812306a61ec4a51999306e1188aef00ca052466a4c0996962e842078411181205246654c0988222d2c20580c7016a12e42528cda9697102c06380b516962e9e2528b54974719fc1854b4b8816031c05a8065169612945a74b4b8816103c2088d4316962e8c118856a9747018c5a082310a622cec1258d2f0e992e8620580c7016a2e842528b4697432e8c20580c7016a2e841188aee9747102c03284b91a862e3a5d0c4a519552e56650840f19492e4e2528b8f99462df62078c9e96e314c47794afb95f62e9c0c08afe95f7060c0bf8afa96cf10fc2bc463d861e0b1431e4aef89b2134c3f44aed8b1a02742394ae9875a10da572c6f115c719fc1834add8426149a567c5bb1a592b361a68f06957f39041114ab38b76176254fc32d0dcd1fde2df832b0bfe17723f2c67f0d261dfe17383808dd70eac375476780ca018c02f8abb078f30141278c368463138478882310b762a842ff85d906560f1c3b383950efe031c061878f895214023bfc013003e16ec2ff85d90efe088c3c780c7018a02d417b84a50f191e3e009801f0446031c06280b505ee1e3476a84a28f1b018c02f8abd180e093c61c477f818a02d4032806300be1e342b08abd189e0bdc2088c3905ce1eb23b3c5bb0bfe176439687310e7615843a180c7018614042548d470976042c1e083091d62148a398c4d30e790e5639887670ab60e523b3c4d31e191cc63b383958026007c11180c5016a019403082f70e62092c1268c1516c2305c26483951e191d9e2ad85611ded1cc605a80c505ee017c009801f04461cc45558ab1072a1d9c11782e70f791d9e17387888e63017c1248acb072a1cc410687478f1e08bc3fb47318ece08bc3bf43c79e220cac11885bb09c217fc2ec8aa1018a02d402f8013003e2b9420585610abe0bdc1118ab3078e1f94124824b15990f1e06380b500c2017c398872d0e8e1d0c57484a30ef60f1c54f8ae3061e17cc56e477b8a4a1c9e7588306878f113c3988743018a030c0328061006a1dec03787270c2e163432983c717260c3c65b87f906ed0f1e2a085a30dc21b3c29183ab078d2ace009801f044602d406282f70816031c032806300be2afc62c8c51181230ec21184a3006a036c626844f00d60eac56747e580be2acc616824d0fc92b8e032805f15de15045714ae980ca01845cd8ccd061e150465e85f319b92b962dd85ff0bb2031c06280c3016a0194031806100be008400982f7094a2b9c5cd8c59199a323412687370e621cec187840f05ca32f466287270be60ddc66e834b0a823bc467683e88fcb0314009801f1be21e341118c188f1b031c05a856109490e5606380b50abe1292118cf11065a138403287e519a6018c6308061174233641ca878d1e22031402a832b15ca1c14398812502462ba42dd85ff0bb23c142af8423192a1d1c66482b901b608c41fb83f5006e18b2574c4e1072a3c3c3c64ae5849a37c464a47e589c20e543c680610fca2e745508f0f00c21e345d1806100ca2e54208806316e2031c06280b50026007c2b084231be2088c5c784a316fa2d9c01b83ab089e036c6b18acf8c2e194c1e34aa1865a3c423f2cf11065a018c03283950992314c66784e10f1a3c4406280c306561f94398830f19720ddc2dd85ff0bea3c146428737018e031405a84d30e76355425185a105ca16143fc87268fcb018c0328c53018a09346f88c848f1b))) (q (ReplayFast.packedGroup 6 0x8d2153c001054e004401980f3011a042c06180b500c2017c1ae838f099608cc31d87e902aa357c1968d0703c90e3e008835d08160a9c208800101e60234085806300c2017c1188155039a142c365869b189a32f462c838f0f8e2e846468d730c2a082c6fd837e871f018c62c8397191a09343a6435d80020a9c00884110216018402f85cf02aa1be40e682e98d7e1432153c01100c6017c60d84c9189a32f455e84d9011a1fa4196832b072a1cc213ec3810a1a1afc34c408d811a017c6268ad6811f031c05a8dc8811b023406c80db01a6102c0478c75161e0a9c5f2408f8816031c05a84a5011a034c58c80d9011e2fb2107c0b50042004c1f480a305f2148413b86370cb6085a047c0c5016a0bdc6fa82f2811b0194031808d189a2e3c6228cad1ac62dc4610408d8022102c06380b500ca185434e808d172a32b424f844f08b632a423b8ae8811b185410586170002018c030820f169a31345c38c4501e637ec64d827d000201845c380f30816357c31180330186008400e8013011a0fa417c852d16320444577817d011d0236061801d089e11842318b19011a05f40c0808f9a162f1c1c7808e84fb00040088061170e03cc0318c450c2e357c30a8033081601540108013194e01f41d68605166e3084632853107d204440be8b3b1e1211ba13dc06102ad08ce0d984cb0251083e008840f189a327a047ce1f02e5004600880650816350c651401180221c2c000840b018e02d403282e906ba083c6418c87093e01941538b1101a6018c61b844f011e185c6b18b711829023e069806500c22ddc0318c3700660074311808d011e2dc40be81810ece30545e0827d169e318c1198e83061e31f2107c61d08160d7400880010e1600cc032862901e609ec10782a718a2093415c8d730c2a185c6b28d5f16e230a40f482350a7e0be41f0856685f302d40098d070141083e032840b018e02d4107849f19a109ee31480f30816031c06180b500ca018c13d8cd1165231546b986150c2e082c3118dfb19760e246f4427b8c52036c17480330816019417c8c51049a35cc30a86170416188c3048b7118522c940f48021002609ec13f844f042e14841f442f9818e02d425082f916e21d9a17cc45b089e036c01980690c2a185c105862316e21b7415c827b1a2611e213dc065003e0234047818107e209dc13d83b517560be4606447980ca01545938b23036611e2314c0db00660194205806300c2004c00f8b6d049a2e440348b970c2e188c1538af31696113c047827704fe2e9c5b142a7818e0a9a30ec14f00210f0e13f808a876b01940308b63184e03cc6fd435d80221c2c0328c4d029e0d721d2c2e507010d76666841319810ba61cb8f04841f33442338c04832f065c2f240118e1600040328b5117d6083c5f38011196e0a8c36d401180ca01845ad80f300c62f7c0198aff01a600441748625011609dc5a08bd90c66358a174c01100ca01845ad80f300660ed2008c06515fe034c0308b5b01e6018c5ef8033018a02d40be8afb05d22fc40d882c5061e37ec331864104960e945ec835d06f20bbc13b828b00222f8a174c01d018a02d403283871d062f8c6ce801180c601945ef81ed057e034c03b840b00aa008400982570cd619b430c80110c52358c3648bd9089e0f0c5fc8dbf17e9083e000806500c22d445ad80f300c62f7c385801d1ae60ae430a8d77041637ec5f88b5302fa083c57f8afb1d06399c5f1420f80021c2c5a8806517d62d4c0be806116b603cc085806317be35cc30a820b1bf62fc430e820f0c2e18246b282b9049a036c019840b016a004c04f80a104ee1634174837917f2018c0328bdf00be01845aa8bd9052a2f8c0aa8dd31ad12d5613b80c5018607a41198217046a0c34290853f06ee158c1a585ff0bc92d4e032806116b603cc0318d0317bd2d466268b5116a62d525c1c2e5042d2d56385800100ca018c0308c4f1722320c3818d7296a72d44626870b0002019403180611946313c5c880f31e0a0de41c38c531b151c0e079870296a33134385800101b202d4032806300c2004c0be818302fe313c5c88b251796069c04f827716a235c41478c2918d2358c0f482bf1b492d4600e806100ca2e440318c4f19062d3c6b9824d0cc6185465a8d771d0639946344b4f80ca007415c82c5057e31f47418c62969b00040858b4780c2017c0a94661818602d400e8013032a198404f4b459b2635ca3b3cccb00ca1d9c5a1c24b18292d060098d94967f031405a839905dd2cd60c18b34967702d40098295013d2cde03d81ed0c0d2cd606a808c95e313446a34aef8072376a554c3c11c752a4e2d784bc8e17102c06380b5094a333a352c5350c7b16cc26040018816031c05a84a50002017c56b80010d4a18f21c8c06100be2a72000cc4d00020e440328ca302922d3a352c14907210fc613f808e8003000420580c7016a01945c98aef08160e44000840f07e2018c0a48b3f169a175c5d08cc916850fc60308b8302922cd2000c3910816031c05a800109720fc424f8b5487e30e4420580210026000425c83e9168e2bbc06380b500be14c424f8a9300c6018459b8b411676132c3854001872212e45a3840b15de018400084cb1a862cda000caef168e11f4554840b0722018c03086a516a6350c59b8b4103660fc4578846308d22d4436d8b4500fa) (q (ReplayFast.packedGroup 6 0x194427b87ef03121c7c36284f70c0a113c03c80770a12073414d862f14623b440728a50831301e403b8189021612a425e84d10a09063614186610506061c2ed8587031a181422785e30bbe01f403b807b09d218bc5368a3b0c4602942d380e101c60cec1d146618b06161c03b807b0eba1fac1098781083118be302816d0cc1188e14184199c3618120c6c6050832063431185870c5d18ee08584c08c5f386c35b86510cee385471c870e8c4718ec0c6c18d0537161c03c807700f61fbc3d3816d14960a6c518418d883218143118763031a38e2311c4190c4638e42c185db0eba05b43174623831a18122edc07900fa01ec52785711495106630287c50b0e160c311818d8bb619d20c3c283030e063420c86050cc3386c2d3c6b70cee169a311c07700f61d5c31687ba831b18ec2c185870c0a113c2ef807700f6386c35886b70cf219dc311818d0be918ee302871f0f8a386c7078e14883338a4302844f0bbe386c35886b70cf219dc3f784190bea188e2b7807d00ee01ec2b6859918d63914586441980ee01ec3f785870b06063620c8285050e0b9410987ba830f0a0c3028e1b0d661adc33b85a70d621abc32881870d6a1ba4362818c8b4f169c2c387a68b4f1e9c2c1862e831b178c2ef83630b4e17e40e685af0b62143469384d1031a12f20c3c5e30bbe188c0c385830c5e0d8c2fd85f90ade18ce2d8833e8b4f0d8c2d3462f80ee01ec3d0862d0ea5169e2f185df0bf60e8c2c885a6830f178c2ef807900ee01ec38f87a70ec6061c1b18e190509188e2c38623093e1d2a316c213050d18a6311875f0b061d8a311c58b0b0e1ffa310c10b0615176e35a8e1a883316ec2e58764862f156c2ed85d90aaa154c16c83170922106429c81ef047d181630285830b121f7a302c6050fb616143ff46058c3a18142c3858d0fbd187603d807704260a1c30cc6710c0f1a0418346058eb616143b144a185f60c7a24fc20d0a490a0e14187830b0e1d44171872e85071cbc3c185870b060a0c3a8877d0ce208243578524850701dc03d85870b061d443be8209050511e6337828488d30d8c2fb446186ce189a21bc2090a490fc6166824487df00a400b822287db07bc12143eb8a22160c29b40af815e0ff21e3c68f0af50f0e2d58e710b9d0ed607b815a872b123c16b85770b410e4607382f682bf2bac5fe8cd0820f041c0af438f838639321aec5b907660be628d802e854f07dc69a4235820e13ac0bd422d83820c6472c4217878e09345a141a98b0a147421e857881eb0994155408f83be0d4430083a0811b013404f4011894610b2003ced90b95000600080070022018404684110816350c5cd408d80c2017c07a4001800e0234000840b018e02d42528061029e2d72000c08f00c2001c04680110002102c03182350066085c22781a91a862dbc5cf8af70bae2e8459a8b4516f506a610b840b018e02d425280d900c2018c02a822d16de11a423186db0bca2e645bd807d08ee0ae46b986150c5606a40d58b8b0bd62e7210bc40b01b200cc03080c7016a018c0108013093e08b45b78b9f07d2175c290853117422d945bd824b03d2358c30b86230c120a4c10b8d8515ed08d602f800700c203d66268a9c811f001c008840b018e02d4047840f094a0e42047c08d029e018402f80070022000420580c7016a03d454a8a99153a127c047844f08b62a3c54d803908ee0eb459a86210d3a10da07ac14f0bc601840318033189a08b45cf8b6f16e22d941258b5d01b2358c30a86170c4603d436d8b7a81eb3594030806316de07a415c823507da0a4c57b866116b201e407a86048527060c1e1422d80c20e442078b8c841f031c010801308c23c2c1f440ad89d205d2045c3310525001e626800700be28ba003cc4d0022103c0008033054e02340a7840b00c60d7406c808b000e317462585d7015a01a45d08b710f1902b62078063189600cc07986150c2e082c34e8d5f0da20be41f583ef089e118c21b8c56800f0364205840f00aa001c056820f0bae0e3c1168ba119010e3e6b18394845b0154003803301e6185430b820b1abe1b4417c83eb08d2118c36d8c8b182e01f4302420f81b2103c01980f3081601546638efb185e01a40f486150c2e083c10584630da2335c1f5807d0c0d02b602a8007081e02d40568cc70dda324414f8b3e800f069c06c80f31ae6093415c86150c32082c6b286d107e60fbc00340ad834e0364205840f01e601542eb8b71174232046b9824d0572185430c87050c5e082c1f786d08117103c056808b16422dc4597408b881e018c0458c5d16e2312a045c18300ee036401980550026007c1c78069045a18ec3118dcd011508b60d380d9006603cc36986d1045a08ac1f583ef0c5902b606c803301e6018c02a83f1076a31740568c2e87e303640318b091606092c6b186150416359411986d11bf62cb41f98b1f1dd217cc59843b58bae0364205803301e6060c1da86fd17421e321dac5d701b2102c01980f300aa02b41c78d73072b2e8460b438f83061c0a056c07701590d76205840f006603cc031805517ee2f845ff835d160201dc0698b7117b602b60f480ad1ac60fac734435d86ba2dc45ed435d80c62f840198055049607a4107846908c61b6c5fd8be900fa0eb47348d72815b07a4125807701a6358c30a820b1aca181409483ed015a) (ReplayFast.packedGroup 6 0x16ac72786e08c17182c2d54c9185ca339c629837c990f3b242d54c698b7605b42548e291d4613cc3ee84f7087608c42508c68990308bc2a24c7d8bfe112424a82ba98d70f545e04c69869a2d641a284a91d1d126e24685008933126424d4c6582da37da451c2051145318e106877a98af07ec1a685ff0b1e179262ac4e30ac2176a629c60f0d2d0c5e287831698a3164427b86bc989b033416b8c2e989712542804c2f8c023ae2613c59106ae1122610ce710b55306e17282e31131303617185aa98130b8c2d24c0589ee08c25ffc2e710e12ff602681a097f70b942d24b11857205b458846df8d3e1b7a15cc36305712fde246844697cb07c45f24bf58a1e14e25f8c50f1cb91b462c480990da12fb62c4801b01320f94527428185c60a025f3c07f010a02cc0608e9697c7170c19746dd89420cfa34ac4e10bb507ee36e869503f52f2e08d8bab9a823a440d04ba1928a24ee26a893a962316ec1b18bd90892125428080bd17411f4e08b84c08f47123458846dd97ce07ee0fd89548c6f12ec2ef8e4883f707ec31b8695895238a40b684fd179613ca33cc3410686020c250465b8102020c1a146378c6e07ec1f0811b13b20d34300836303be068c1d180e31d2118de0fd83e707a60f841a686370bfe16ec2f2852d159e176c5d584b9178e053c32d4637869a046c75681fb07a60f6c1f387d3094218dc51285c90cf2242c17286948cb70d3475681a3033a3a440b480b5005d18de5c38a2489430c04181802e83f72f9c5cd81fb17d90ae61a18341010616c45f141fb8c6e12841a686dd06ae07242f583630a02179423a89d9030e046c26184d10cb605f4512897b0b9a07ec3d186f10dde1bec02c80f303a6073c33f86890d360c1c188837d007a0ae46de46378c6e2dc2577caef17b12fb6260810b0976134432d4b8386c60e8232dc687144918de2d78bd9094205f408d8b9b09861344512897b13b2172437786890de219fc2d985af0a421a1c1838203007a14ec2ef85f906ae07ec306831101e609240f481110c6e196c5c14a4f949e11c2250c34d05f60db42e18b99067e05945f6826f09423a3a5f6c36d05f60cfc06682d70a021e025f3c4a916e12f96165826e9743070c5d04be38c020d8c69d834317bf0b5c2fb46dd8b6e16bc19f83410386140406684950dba2e362ef85f6894316dc2d7834d06da0cfc1538325094204fc5c64bdb867e113c2dc4bd98c020d8c2fc4bcb87c20ec42234bc7860214542dc4bc18236137c2614b2982362ca25d5c5af09661762597c35f165d2e9e2ab85550926100a5d0c0c9039234ea0dfc589037d2d4612a8b50973f042c3434b9d9a2a087234ac34d0ce21a541be838106ae073419f81a304aa021c1424b9b89c22e325ccc2fb06da0d025cbc2fb06da0cfa5cac205060d2e4e349838083172e2c0c54b91811211521aec5c106b9112e1d8844a9623123c35ec5ff16210e561a483950c021af25c7c049013d1cc608584d10e62173a5c6c11b09852e2e325868106112e1e26a84d913d92dc608d84c096db17145b1c51b0b712d76109820d10ed2d6e02480e3013d2d4e2d985af16a52d661a2834105aa09ba5aac21310e127ae26c89ea96a708f42ac4b5186ae0d0a5a7c1d10e5d2d362da833e969712a425d8d4707622d1602883e89687042c1844b41878218ea59fceb306152cee26f84bc966f17141ae4b3589522cc6029804f09811b7636e826e965f0c9c250460d8c1a172a596c2fb068d2c7e16f8b1e85c30b846eb486f842608344374b2983be068a36ec5150db91af61b186328a870fcc26b85c90dee1af42a147e78a7a14dc1f287e6964f0d5c6a44b259d620c2a590c2130ea52c7e0e68380962316ec2fa4b0f8096029a584c213060d2c0e1de8ee096030d2417d835f06812bfe2d784ee95f7012c0504af784060c1a579c4b102e213ba577c5b10c452ba6241844695cb0db42e185f88c6718cc2fc4ab39a462a6e19f81c102e9054e197815288b7116c24184bb095612a42264a998906129254ac0bb08992a3e26a8a10949f11342418472949704546da44a7894e141a51dc02b08991f761f187dc9463074428647ef8bfe0aea3efc0010fad1eb600087ac8fa700043e947db981214f23d3c029005609d4066844c8ee7032406587728937126c067478d83ae033a3c0c36d0f011e0e30085f48f03170c2fe477d8b8215623b9c275005a11320dfc3d71d8503fe0df80ff02e91d9e07684a48ea72b942e7439586c60e523a5c1d103151cc65d186f08e5f0e04385cd830b951c1600d82228e0706dc1d143b5876a056237ec2ed05650e5630083948ddb1434253c4a70b9d1b760f8853a8243048426743d987b211ca36dc3e50db3086c29d46d3836e033a368c3e508e51b2600087728d6f0b2c17b46b183a2061234ec1f705a609d21cac5fb0bf217041ca42bb8b7617e2001c2bb00051a3e0e381308527037414940f58b0e03d233bc0391c0919ae1a68e3685830b0412b466380621b62056c1c3015919861968ebc8c5f06f470346238692349a230c60108c118162c18e2c820f070c083408b85aa022a2edc5ff1565169e0208edc8aeb070c6fe444f8aea34e2224c5ff1a7910661698cf08537112422384a907621302141c16d09e1063627785b70689062624a82d7019d061e1418187031a106435986c50d6e)))) (q (q (ReplayFast.packedGroup 6 0x16bc0b68805069a385a0d2c23109be388c3918d0b14b5054e08881530b761fa20a9c5bb0222170c00885c1100e16bc19787910fe213dc06280c300ca018c0308153170a310c18781a506ee20143918d0b17d5054e0318061099630f45b54111802204443b687b30f361eb2088c11100221bb40e7868702160c340e685c700c2017c0a941cf8b5e00043f185c30f1506d617486f88223044427b85af0b9a1be435f87770ed220145188710834b01940308b8109963262088c5c30b82172437c86bf153a37f43ba86ef0d721a24378867f00022b54364878b0fa21c24183868706b2069408886f90d7e074c28541a5839e04941ad81a503690d6607984ce822300f402a81110c6213341fb83f506b12b562e486f90d7e2a746fe85af15aa2cec3884ad58b5e00443f1c06100be1f8a54ec0110b5e018402f876d0f5a1f8e26f8e231a16354434347758b921bc433f85af0fc61dd23e6c0010f951e6e26f8b9f1a8d083e1d181cd0a0d004654e8011041e34ba008c4d50021083e30084f70f9a1e6c2d780c300c2017c00e84ed09de2b540b981df0236055426084df041d1f3600085af018600745778d4b02ea1f3459dc11b1675352e2d7839509d91f8e00087cb09be1f8c5a1cb43097d004600087cb0b5e031c05a806500be13446a580110fc700043e583c107b6001c3f14a9d8b7600043eb874d153a399c3f485af018e02d4032806309be352c2518c4f09923162733c74d1cce170c3c84e67845e17044034a9d8b5e031c05a806500c6018402f8013003e137c6a584a3085a2a745b783db0496088c5b24ad58186007470f85e506a205ca149c4df05252ae655c854115a9155e032806300c217142ab85b5064938761a58e1c9a0f143c03280631a0d39962c5863d0a7539763b0826516991d862c3876085270f6c723403980720a4a5c1c6011705396604e8dfe8db7163436d4d818b12360207ac34b01e937a62c28ece8cef035433b42bb8bfe0aea0d6c58b1bd106960d281ac800b016400243178b7a0c5a724c2ed05d6033a71cc6bb1d810aee2dd85f505ba0aea71bc5c10b3e17da610cc210b9538b60768d7a9c3317dc16b82e1068604140ba4e0f8282130a706c39f1c0f0b447404e0586d60da40674b8386922e0a6fec1d10a0d1bf604986fc9bf715ec20c85589bef01fc042847081bf037c0514df58a260f4c29a40d79b1613ca001c0d70005155e2e285569a9f12846a74def895212b40bd4d4f99d2353c0174de98a2a086429b4ddb836e05ea6e9c16b022606820cdc1bb0335373601781690cf137261f084729b8f0f4c25584c09b7f020404183449b7b17840d14d8b810a362a1a0c1c9068124560b589149b6b0b2c1384da585960b442bd4d9d80a614d26cac1c102f5364e0148e0c9b170ec40174d8581e604a26c1c2d504e935ce1de84449ae30c7c09f83249ad30b64120416382c606740dc81089a2f12c40b58d171ac72fdc2794d1789da13bc223816b1a2d357e0b384ee9a9f34e408b834d186705a4084813b0339300e2e28d490b712ab66198aad1df2300a128c20504a1352617e8d489a7b071c0ac4c339a7a30ca6a4c2ff005d350e000873a9a830b6c1204d3d849e092455c4d3999d200bc08b84bc9a6b068c0d081d702f534b604e846e9a4f16dc18f4c3398663be456140fd860a0eca07dc0fb01fa16e2689c4e30bb1341e2ad85bd0aad33c625e814f03451e360ee878c99a7067c0a181a0988b024c0cf4915896213ba1c8c22f122906361a985110b0e09942bd839102da06342f98342872314442c382650af615fc2478d07088a33c4010802d0722335c04283530b361654669823f01260abc74485e50bfe0cbc45c897d144608bc6224d0799ae14442c382650afe02142bd8353013a1b6c1ef843d05620b4410c82f7016a03ac0178169033d33c61328353172d0e462c3851104ca15fc2bd848f088a0ec466b85c70a6a008467e859106a633c405c8093055e0b7c74483910b2a15a421684d11ce6173a681c5ef0b7133c6288858704ca15ec2bf848f010a0d4c669c59b019e0dc46694cd78b0e3472669c16506852cfe1098b3e97bf12442184b1189560f3c25d4a159222084c4af495b869a0dc40b2834085c30dbc5ef833e83f70b8458881fb1452256c26a8a1492b707ec1708a1d03f62c441708a2912b6335c6694cdd878210ba590c1cd010e068a170c2e10b6e2c8466cc4d11c452c861708cd919ba2c8466bc5b7069a05b440284f3091a2e7c66b4cdd962233745124cd985c216dc66c895499bb0b842db8cd9869a38a40b684f309fa046c66bc4c10342118c14d42f98a320be2667c16d0681332e27b85fa99930f3c2604b219642242a170c2e119a6242c5478cc898d30f0426142e185c22c44669890d069a31a410986230c020d8c19f81df199531a65888cd312ad0b8658882e102da2892170cb11069a0d04634835712ae24344ed88b9199e0b82669c16d18d1333e5aa895698d30d341a084a91c5217c46344ccb84aa0cec1d182df1b8e0c1a664cb2112a9309e27b85910bf91b5636a86cf0d361b841be8c270b49330e2ff82bb18fa140265ec4910d792d561068b549977084c3bd46af8d5e1b0a65ac6610b5e32ae08d84e1097931a67468b5898af0cac2ee4b11869a2c440fd8c5718d2255450e89d912160b94654c2131937) (q (ReplayFast.packedGroup 6 0x351c723883303a23dcc2ed8141026a106c52b84c91485390e2688e429eeb3dd455089609eef0cb470644e78b6e16bc5ec84e70c453dd64a684d50b921bdc37c860f0d7e141427b8c610c0217ec1b18928988718046214da19db21722219c4331b4210c27b9c4d109aa1b9c4b04f7189522cea7b7c11d07ba12fa11ec23d04013db62328bf69ed7040c07b84bc9ed30f2c25d4e739ce6172a7b3c50f1b01220e4418f6585ce182a6b7c4a9166a35ba06bc5b705f60bf40b980d68877162421d83d108e13d8e27f84f109da07042d785fc9bf313c42768df90b5e16cc5ec87810bfa395c2c04f6189fa16643c14f5f8b2a380c2c0858708313d761b1859508913d6e1958f10964b0834592849e9887310c2fc4f598b0a3b8a7abc36318862f627aac1d10c153c7e2c18f1e9b0b18041a48d849ea71b8c363c6c719013d461098ae29e9f12a421f838f09813d362a68722988718041d0839f188617da7a5c17302f2070c2764f498776100a5eec2d91bcd2f562e085f88e031c042fc4b67833e01240ce4ab3816602f40f24aa786960994760818d156518d62bf82b1091e18d2552c58516cd0c2e1068b0706152a8e5518aa5154e092c5ee4aa5849e09245524aa397ae2a8c1268bd49e8f0cec08342218052005c1104f458e9214e27a1c58704ca0d2c158443792a221fc21b88cc9e83172c1738d8e9e7f0f8c2604f3d86a6067273fc085091a39fa79dc5df0bc60e7a79cc6350981126e0e1849a9a8335042bd4f3786a20d240b9423780c608da79ac58b0a753cce2c881528eef0fac3bb4f31849e105a797c58704ca15fa796c02f0a3e09ac795c43f1bd93ca62c2858d03f53c9e2ef8f2588d611c4791c0e5013d34b62c68d2c9c7b16d42d6831e95d30d441d1419b8382066a22fc45f1c7a006c5744e7b81c60a3c73d4f218872161470143b3865e175c0aa423783de0eca036c237006a01b278fc5110a7535ee0778d7a84eb09d4776826e96a70bf45a98b6c9af70b446bd43f981b201aa002c00507f13c7674782749cc3145c2bb85549c0f190c35383fc87730ee4260465d89ca0f1c70341c5838a04c2036c65d00d90ece1d98e609e3700b42014549891a381a2a3c5490a8d3c661a9809303453c5e08d8e4c9e2b12f47118e4c9e2733142078ae69a470d2c6914f0f834e13240964f0d89261022785c0b1000a00341fc4d239a46070419f4f09840603d2783c87b10de226a782c04700e50d1e042808301020d1c2db84f28fd301fc04087e89dfb01fc04186f48bc301fc04185df0bc20ac277dc4dd0bb53be61a48dbe9dcb02140418ee49def022422c4be78b122f9c1eb8df69de3020c04082fb1a452cb6041808106da2cb2775c08301023b82346c08301021a32770c3490685154e2e085170aa53b7617b82a88fcf16243f34ed5805a00ac1824ed18b1214d270bc50f1c2d18f61f0863d1b012d8e2e08b629d9f13cc11284ec9d930d2c14782cf068a07040674ec386963b0c13086dc9d8700bc0b886789bff0f3c21d8dfe9d831444015826506061d846f18d23091e05c42224ebd810602146f146d98b160f9c36c4eb984ca0d2c07a8eb38562038c0504eb18a2a08646c04cd38b160f8404e8aed1cb2116c6698a4f0236371a74bc33d0b71334e04e834b02da334a748c48f09d904ae079812a846f07a412582368e4f1c9c293446788ce382a746c5c506493a0e2c385170af532766238b89061e3272738cd7f04a106de0de81b715dd38361b18c7d0fde11241a486011c1915161178b950a8a1a7c33e4e0d9c1a2e0a733c5171c8b16542bd4e1783ee1562703c3bd09ca11326e8c6f70b9536161b1839e871f13cc1c784ec9afb084c6774d5184c2348a2a9c5950aa5352e5588411185134ee00c8dd09a4f16241f0853499b317fc6aa4c998b1614da18bc5ff08920c5c35e4c8787c212ea621c4951c0d30fe2ca86bc983b321c2934283887e0a0a605c495091a380a1a0c1c306812cde2e085950aa92b066a48b36956b302c5608ab49817302c126824b1839302e605824f187d2fa606c8be8987b178c0cf4beb805a009400f8019069a1b72525c1ef1c11037e25482fb02e2292a020c04101bd2f8e02884ba815b161c1328343067e16d408280ad0afd14f62c4853c973f16bc6934b858b4212542fc4485890a101a5c0cc2318f209246234b6b8c0238142fc4af9917a2214109887695ab0814104895c953b0a8410f4807804e0fa23f8cd151c111fa61a8819e8fc73a3c136479b83820cec6fc44779d1e34da1d6c3ad08ee0fea018c03100d50b4e00b82d2844b070c0b9405380a600bc1e982248f2301ec03c8af885a700ac1f440fd805a00ac07e423f8a1e35f20fbc1f705a608fa1dbc48b076e10223bbc3bf09e613bc29c877587622fda3b4c4810a09054e2c181528e5710fc279472385b60912112c05304490efe2d984ef09e60efc5fb436583b60d941ce4709888613b233dc0531b1518c622f8e448b9b1504652450b869a0d0c0418ee30b0a163469d40ed836e0204076867a899f06dc0b944cd8b1a0bc21fbc1f904850d6e041807f05521caa1acc1b3098e36120ffc47d1dd50696138826d03fe15e20a9c5110af5044628b8760802316ec008811109a2018402f81531a162f8c0ac4153822216bc66c4111802216bc0888153046206943ef41cf8b62) (ReplayFast.packedGroup 6 0x19402f818106560c3c2ab80550e7618343a687430aca3374003460d803e004c366818100aa088c2ab832b018a02d4031805f05ee159455a40558302170c187818100aa018c030873705ce183433f869306fa0d5c19285b70d161cee26f830e8c1b0c3c3668181065618343c283090216220a306c0550e6e0b9c2e586fb0d360c3c0c0806300c20df41ab83250b6e137c3454557861e06042e285570aba3bd22abc6cd0302155c19580550e7620043a182e70c191cee02a873705ce1cdc36681810aae0cac02a873b0f0a0df434987418d9e127a39dc0550aae183239bc181190a1cca2abc1810b8a1b34195806500c601841ab8e8d0b6a15642c885571f5e1d322abc05505ce018c0c085c500ca01841ab8e8d0b6a15642c886cd0656155c386ce730f09155e0c083570d9a0c3c2ab855d065619544068db70ff9199e2c88e72861f06040008c850f2d06060c080010e6e1f5c39d878b018a02d4031805f061e199c17b8ab48ccf00043c586c90e76004c00f820304460c1c683867d0fa21a24117831106ae30143f7430f8d92000439d80550026007c3e5830f0406088c1838d070d061f4433382e719c10c3e36685d700021cec02a80c5016a0194031806105ee0b9c187820d0f9e341c3b687d0861f018c0308b611bae0c3c600418183021b34386874083033bcc0c0471189aa129a0c0c1810e221d06032805f09be3b1a388c1810d9a1c362b0832e83031b340c087ad0d9a0cbc66c8711018a02d417b870d0f611c4606280b505ee018c3c987430e8e298a386c7410f661c44631870c8f67074402a47b180ca018c030805f15461d34271873d14ae290c2648a5a8f5b342c3a0c74100c2017c26f811b02aa07343d687af9c7e1a5a3d6c38100a91d0602a82e71ee21d023c9c05505ce1d0a3c4c353013a1634159476d845e2da461b84c918751d5636a85248e6f0604366c157018602d4030805f09be09ec0ac811b03c9055e366806100be055c0858f110fbe32e436446cd9e221f7c26885c90df21afc3668707839a1432366cf110fbe13442e486f10cfe2d1c08583090d9108c61188c1e8d3f018c02f8aac846315046124055846201543e387b10c6f172c37c86bf09aa1412118c23100ab1eb402a87c70b761cdc34f86370f711a7e38387bd09ee01543e386bd0b221db424f86cd0d3e32043c48c850f251c1e3d6805519b21f1a02ac0550f7a1f0c32ac06500c6164e28b84fb8b2a1df202acfab1f5e1f0c2c984810b2213dc3d884fb0f660154050caa50b66202202ac5cb0df21afc37886ad0e0e030c05a805500261ebc2868c2101ba0b7c315865503aa05f40508df90f263e1c21a8b910ea93ebe2e58fad9d361bda7d5c4d50f6131160f08c449f5309ac1a24bfd80a22ff27d3c58704ca38c41a185b50bca17a43b04fa5895233aa597ce01165e396a7abc34906c6196c7ab4fa389fa389a7d0ce05188509ee02f827a98af15e42bf82d70fc50c5e2ca83168d4b16241f086a48c6f15841ed84dd0c6e17622dfc5bf18ad1b7e36f85a481f703ec25b8ade9f2b2b042898d5707a614ea6e0c51503de14da6b6cdc11ad91b4e04086d29e172c6c0c18bee825b14042fe400989923e5409640059e1600240024bf3834e06c45f94afd80ee01f457e4e0789ca12346b941299c0e04a21fec47f07f93e7e1a5833e9f3b33a42604d6b8b6612fa02ec05d08fe35aa7cdcac1097d00fe01f83c8875700fc1d583c89f3312c4257802e824f069c0934f9790ee0b9444f4f9588fe381a7c9c00d07913e466f880cd1f013e3e797848f0ec13c2616f8f089f1b1d841328587067e17a42f24f8b83da0afc12b4f898b0e147c131857a9f0f0d2c13286f4821305c425881088313020c0c44f858a3a147c5604b738fda20225afc36303670d2419f405b835606cc5af405980b2016c5b945cd996617346234f838a3a110c2c04f8181de12926bfcd7f04a53dfe13281529efb02742c68a4e9ef73d242ac4f79990e16cc6c04e4b89be392a6a6c4df1a993dd61f583d70ad105de0e18176900f16547014015802a201a7b9c55d15a13dbe28885b89ebf0f0478f4f1387ae3c7a717c48f0889386618489209bd701fc15441818b8e0cba001c181000520c641881d11265373629d841b0a6d35160ae8e2e9583045408e802e825f04bc5604d178a2e3d7a5b6cf591ee502b61a580ac95c300a45b646fd86a21bf20d7c0c915c1000e0d7800297d3137c7b74b378a2e2cda069c0db17d100c606980308c63120c31841ff898a07fa1b2c32706c933c62c18dea8f2301dc3c8446781ca119a660c36f1c3131361a68dcc96db005c68b4b41823633c2570c36918990ae61a482b887730bf45b643af875e0ee2274c0e11c15126e274849a95bf013c6a24961809a0ec423183e8881b25847898411081a2b7a4b0cccd1982104c570494d85b209124a1c5cf0de21b3c3438b410a4524de3678ed29107137c719427d83a209f2419c94d1106258426a85c90df21afc49b8833128624a249bc88312c213547ba8a31126d250e441896109aa172437c86bf0a0a255427b8e28910717fc44189431ef212742708a869ef3250c26e8955150e391c21185da9107220c4948f739ee607ea441c8331eea24dc0e8888298af138462b4943928625327b9c58d1dc5250e269894309a23dd449b89551ee2))) (q (ReplayFast.packedGroup 6 0x18e41989fd00c627b2002c10106ae040c26881231d6e1a6c1be837f02fe29f40d580dd00c20dc41b6805f018a2bcc7138e2b0262395c6848a4514d629dc0b082b708fa00120bfc4f71a5d058653e8e2b0996342453b41238206017c03081611c5229f44f789fd00c20dc41b6805f10a2048c52284cb14ee34246fc85951cf9048e07b8e5b027628fc526817f14a9040e030837106da017c53d812313de05840818a7c82c327f402f80610bd617cc17a8125893a29e2091c12300be00846a34103898e13145228a771cb6040c68484f482472e8453d4101818a24b4091810102c2042c0924161818a32e478889c682470314496806106da25a44e2835700be05840858135061219f43448311045232e44e385bb045630fc2ca85170efa13f40918f48845725a44e1822f112d0586080812580be12a406289c700be2bc42e486f90d7e1bc435680c5138a017c26083c10fda202471589bb086a114a080c0c5125a01841b68161038a04040924161818a24b40918125912e0314030836d12d227141ab812502c20c1c341867d0d761a2424f8311138208bc18b89c282c30814472834b1f1904964e2851118c62702091c0c5137a16ec030836d12d227141b7805f0b6e0ce419b872b093a291c5288a6f024604940b08647112e002c3368a6704560afc12d41118b2a044217ac43f0b0a15f419885e480bf03144df82f50bfe017c4f9806105ca23d4194c5870ff1017e17a80c5137e017c22483570f5e0df217ac9f5018a26fc450815785ce308202fc0c5137e27cc03085910b2a27c41cd89f500be0db4194405f82ae27cc2ca89f10b36164406289bf00c2330c05b81bd0386017c132842f11ea0bd44ad82e514a60744426405f80c20d0c1a6805f109a07441c6442f80c20bec19441578b221fbc0ab89f4873716440ab439786de166c2fb438d874a314c5fd438b8b2a159a194c97111420b9c36f8c8082af03144df8e7305ce2282062c157065227d406284f70c6e27a2194c00113e6031403083631dd638347ae8449065224f44f885910e4622844b8822f14d215142b388f5031a02b20abc0c500c213f40ab838d065a0e2a1c6c00106c63bac7ab8d85170616c4740826916bd0e2e030834902ae18042f285830b0a15ac13dc49d151507e612a8f3282af000406284ff09fa13dc03083631dd60d24300815713fa2e1c25385c9039a1bc41d1867f1c92229447c8b951065055e000806106c63bac7bb40c580c218041b185fb069218cc70f856f13e6030e1ca8e2a80cb165476b406180c2260c5508061130618044cb8065132224844c7843f13321354061836b018e17cc55286050b66250c4c940c380c2260c30089971322248406185f70b5a2a92061c0c5039a01844c186010b22172437886f70cfe183c2d282df07460d3c46c8b9511190196061827b1332055c03281f882af01844c186010bf613dc0ab427b80c2260c2dd87ef089213dc2c88e430a0a3a6c36240c3893a01844c180c309ee055c1968a7882af263c31b8998818701844c1836b093a03144cb89911512140c0ab8999018607e46fc898f1c4e38045238d0909962a0a0fcc5911f5a17220abc06113060d9c4b189970d7a30fc2c889950b461b8c363888c818f10fc2c2880909e233dc2588172818b03144cc80611542260a062c9210b961be435f89911972042c6a384d10a19030e03089830c02265c1a880c30c1a264a061c9211b6e2232047c367011d01860308920816b161c2f24061800226442548061133216ec2ff8799016a1a4c65585bf09c220f42ee8e471a8e07440a2814101fa04545608381111a2b7c0fc82df154502d64c88061133219fc2708d4702163862030c0610d0e019626a898e80c32644254810b1a8e13044c784d107821efc37886f90d5a1afc3f689910952265c7158809086a114c4c6405f91ea0d2c4c840558c22143200fc5170b2a15ec2ef8ed68027376c0d1401181d61ada000c0550002180c00f80130022138c2ee401f82ae004e000832d00a90006000874d0026007c16f800100aa018402f872d00ca0564008838b0736199c2fb40658026007c02a806100be0e5c0aa8021821632e200fc0010e9a007c26f8d42803f004400f80210e5a1cf4085806389aa1a1a00fc0551b0a1cca00ec3db1e3d004e26f8d430003004c3ef80130f9a004c3df86f10cfe000426a86c9172a1d6402a834f0c0200040098753041a39043e7401380aa018402f8013003e0074031801104461a7c16f84df0c02056413d838b071a32dc08585f70b0e0312031c01d00c63a7c02a402180aa180406380c300c2017c010401d802210bc02a80c70186018402f84df0c0201941ed83d50aca0074010c1551a8e0e2477f401d8042031c32a844700aa18041938011018600740858141023612dc05a85011d9e0d241b183a30bee0b7c062c5910e1a32e440640b580aa007400f8bd90f060c142a3406580aa137c062842f018e030c05a806500be2f0425d8e47085a3e9428084a315de3de42b286550f4910be26f80c7016a019402f842f08620f5425140c5818a180402a4737957a2ac41248aca818b004c00f80c504391b362c3857a818b01541a78013003e2afa031c0c5016a018c02f8013003e0bcc10e8aac8d170b8c610460d8b0617922abc34d19290c3e2c58cf88303161c67c40558d9a) (q (ReplayFast.packedGroup 6 0x50c0a483a08faf0f4c1c547d59e1a37942fa47d187a23b423e7c1531bc6166422242419d2609023e6c04b009e068a3e5c3bf0345180e08b811f0c050b361e987ca8483090416682aa894702e406684a28f97143c1f3879283cb07ec0f247c79d2635023e1c3db17811ef657d82ae8e9b137c6a3874d1c8d1ee61a88b288f67389c24687ae8f6306942be47af89520e3a3d6c35103451e965aa887e8f3701340d147999a5207ec7d24797895216e23c9c2c9098d0c860a7813b06411e3604d8a4e8f171e1425e84bb079e18da3c2c4ab059218dc1f184c28a33146c2d985190c6e12f23b6cbe309791d6674e849508c1023e193808e8e9b0f2c31b455786da155a399c3670e651d2626a88ac8e8f0d742dc47438696397239ec2df18411cee04b83e88e13110c2bc4645813a067a009c013013a1c22245c5970c8a122c701422b8456380a139ce8f04e503fe07f83248e67170c19386108e5b2e142fb4723859212f22a9c5c105f216e20d4c5950352100c2a9470d82ca10ba384cd47097a12b469a44519632329c2288c9e8da73abc20340139a8e12f426184ad09560fa4369804d00251bbe72a83a48dc705b46328fa3021e0a6a36fc43f18c91b2618383090406042c36446dd8b0e201a369cbfd07d105be21f816e8d93394458f87888d8f165467946c5865e32b20b0c35302c1066e6de8701033617e235ccdbb05551ade2d985b71ef51a7e1b1860117b2312c2fb46898aea05d41818bda81f7038c0524001800203ea33ec0011f39062600081888cf70004369467980023e82336c0011ead199e0008f9a8cab00047c2464780022b7a31bc001158104be000812e81af000406b46118002310a301c0011e8916960008e7e85f3000417c454580023582294c0010cf513d60008d7a89e3000476444e980023b0a263c0011805129e0008748894300045b540538002014a24cc0010db910be0008e48880f000470243f5800238b21e6c00118990efe000878c873700046a7438d8002362a1c5c0011a710d760008d488677000424c43398002128219bc0010cf10cc6000835c862300043f3430b80020f3217ac0011cd9033e00080ce805f000401742c9800233a215bc1d107490a0e0e8877e84b70b9c2d5424780ba1d82115cd090ab1079e2c68d1c81db000404e8e5115da396407681a08363145c6fd417f8b0a39120b7c585100d05862c6809d0561048e2a98b3719fa345a090c5170b2a1602087c34b1f4d04361328b4d1e5d0426000834d02da3194221867882070f9c76d84c0814f029c766804b1e3d03766d28d9681a3034419d872a81a3161421f85f30af9017e40482830b66017a031c49f05ce1b52030c6e117f5017e21f8f2b0f3613c202ac1d100a900c60008f990e1200ba002c05f095200142608ea300c2018c01880dd01a2040600083e90e5605c479640d180c2017c2548ea3000a130403180dd020200c46a384e1079e0342080c0010b82145c2ca85b906020c0c2508d8b1f060cf427940dd8062018c02f80051a8e138425484c100c20f8c59a804d1e8603744f3894513f223ec1098a35011221441a6816d1795037602f84a9000a1304026806100c62cd47a180311a8e134406e88f7127e228c3a940d1893a034206ec05f000a12a426083c11a8e13446d040c580ba16e2018c0dd00be00146a384d10b92000403080c500be3a8c0028d4709c2018c6e384a909820f9c28884a10b72170c19785c11ab2073c1f089c70fb21f544f789fb10a2251453b8a3f03a20fd4087810d14aa04ec0a684e9021228b451c802f0062079c73440dd8202031406e89bc8203000437c86bf00c2017c00284a900c6144475184c107ce371c25085b9039e351c26880dd1462212a06ec0010dde1ae402f8ea30952001426083e700c2371c25080631a8e134406e826b005e2bcc08484f7024103760008061018a017c75180051a8e13840318dc7095213041f38511094216e42e1832f0b0615ec2f68aff1cb605845224063800a017c6a384e109a2031403089c513fa27b43df86f902021afc03181cf1462213a031cea30952018403180dc820327dc02f84a9000a130407bc3c11db1037600084a909823a8c3528dc707ce2f1c250802f0b7205c41df406380021bc436784c10782018429189f71b8e0f9c29484a10b71001602f80610216001408d80dd00c6213c45281d110661f941844063800216ec2ff84e1095212ec2ec811d1d463e1403185b909e6128419c83d30716112206ec00100be12a400284e109760f042dd811d02163a8c0628061138a24b444b8f8500c60c2c2dc8f2f13820c042c18f9480c7000425484bb1d460ec421f84a11ede2d2a02ec0011b950016085805f0952018c06e800500ba13ca06ec00100be3a8c08580631f0a12a403085e301ba13cc19a857e81bb0004030805f1d46031408580631f0a04742548443158212845b185b90b8615a41978a7e80bb000402f8ea30216018c7c280610952001402e85b9067a16047958de3093a1654068c56315150176000805f000a38ac27e8ea31f0a0474030816f02e216c42e185c10be217b407b8407067e15e4302826904d6091c0c38cff019e00bc5468a691502292454280d107520b240d8854100b90016000805f1d463e1408e84a900c210fc2218ac1094209ac2dc833f0bde00140a981491695) (ReplayFast.packedGroup 6 0xbfe1a5826505fd291e1318f891bc6165c2224a458d1a01347a14a4392d20faa4fbc5690b0614444fb4a3f82e2290c1f589ef91b227ba27dc511147e13ea521c171146b0fac78f85c713cd1ae622985a3086a28d211dce9304761ae251fc54b19fa181251ac5910c0903fe07f8eec8a7315a429c44eb9be213ac69649f184c60bfa0bfc9f11f2d007e28b817f003d28b605980bf05ee3bf24cbca2d0b71007e28b801f0b7110062cc82ab01c60ac20d2c08300fe02cc05f8edc825b020c4cb41238b661654091801f0ad6106409684010efa099c2ef8cfd03490dd62e180c906ea1cb2516c2010591007e00f8e07024128462ca8152940b3af42cc486390c60012500c4a31be127fe24484870bf527ee40d88a9011221da4fcc21715760924564422b8a2e08aa4f8c2e713e127be28885830b8216544f7822a8e13348c0ba426984d2033a2f3c5870bce17922ccc59b0b32033a2f3c0310bce1c22200c5c10b2a01942fb84011b5127de2e08595137e201c67e855893e718041b48e3693e30b8c47749bf8b2a07dc74189be93df054c302855d03ee3982200c5950a2e10024f6c89d0ad526362ae889c880310042468d170ef90ffe1ff898c93d70b9c7aa49e99eea3c7a226ce350899090e2c1824311b237024f3c3db0ad1141e30081cd0712332c28349df90ca07444f049d385c639ca065c0cb02e527360d78e7688672f7c21949bd85761682277c38f088e2fdc0658e4d09dd09b62bf85790b3639da113ccf3044e17da096c26d1a6e0324066859b025915be2b789bc938f0f7471d49c589fe357a4e1c5990af1012634680491e85219e7b18df88e13219c041805d0e1200ba4e0c3c10a4526fe28b85950b82106400f857b17ba2e324dec4770bed26ee064826f067f0cfc0e08344837306e47b543b59a7a0ed24d0c089121d266654c8470895f05b4257844309e5265e75982aa932b16146f688830af1264e01584431d9d263e21e8dec931b100428b83c6927f0aa415985871e39000e64b8bd318da32fc5ab80031665248666d8cc708262baa476cd091cfa181246cc1f71e9a054a44ecd090a961812441c2d704d9219e2bd857d010a0172145c28b17c9218e201840c90af328c5be8ad6909f0b442d048499ea6168a411c3e7023e38ea3e9cbe707c21f4a226c63d17ce0f842c48dc7149e012c33e8eb1013e02ec072844d1a6520662548945076213ca3e2ce5f05f2131a3e0c16b005d1c860e8845989aa06d43df433195523b6213fcbe70c7a360408a811d094d060e1018cee82e305c40c188330b961bc433f893e82e3172c378867f1066060c3908cb902161be435f8307040607ec356845906622e5445b8833030632e408587210b961bc433f8307040618f437c86bf03f61ab422c83310dee1aac3248dc7128a05740b88b4f04fe3842198c82311060cc222cc8ed109218f44e6808913b238ec1e084588e43060c41987210f8a07ec3e047c58b961bc433f88d911c10af6041807f1d31060e0c18833057a1e142688cb912421d4a15ec2bd03061c844198cb90216392c3e285cb0df21afc00284d914611f162e586f10cfe218c49688188e4320cc4ef85cb0de219fc496889c8307060c4198d750406172c378867f0612042c3e2858b0e420af437c86bf0dee1aac0b8833183a20cc2390c4df07b635ac29d4331970e14320b8c72110ae217c2548e3b1b8e220c1e083e71086251419c884f02e20cc467288668f8b0af40c187c18b961bc433f88330612042c37c86bf0d9e1f043e289839a8e250e2688a308f8b172c37c86bf1422135451847c190c6217c371caa90a45060e15e8833109232e44e689d309aa172c37c86bf0de21ab408589d91c760f04286818308b113e60858aa8857b13e42e586f10df619fc34d82bd0d9220ca15ec2bd0b961be435f86f10d5a046c3e188331aea080c73283c10f8226843718a008f830d4c5c3850d1642116215ec833057a28143b4c9ff09aa250c2548a00857b046c2e586f10d9e1da42918ed305791da64d986e314390af61e08bc1000906ae2d1850d0a0a16ac3b482bd0356356a27cc9d30f8a1f040be84d50b921bdc37c860f0d7e13e24b8c63d07c23ac410d867c89f3143428285a3035616ac27c82bd1ab525a62e3856892c737f46a286b08d1f071434785f892b7256c4f5478597ce3ac43c28c8692b7135c002430b86163cd24a2c4a91ac6389a49fc893172a2382496c20d060d2486101810b0c7923ee2988aec91cf0b8c47348f98f1200440b048f7823e045c25348f5845e24d2472caed071a34b2437c86f1e0e082446348d9961226ca207c40f15b1232604980ce875f0ebc20247fd868e1ff2369c3630da522b61a78c44877b12341de43118fa20c423a6cea30e9904361a5810c914b00ac57047d18a261f42451c07915f918d62558cc885ff18d42bd40d785fe035a278c07f09e119760648cc0877b0ef432e406d849601b2450cdef1e291a362c38eb889d31a3427444998cb6126244bc3a5119122362d786b68f671ebc22380cb1c9a1eca428c59d0cf10bd61b8836f05e921361b8834117a9212e1b1872c907b046c79e480d8592200626f84bd09be3da431b47d38b661f4c25347fd869a0ce466747ed89be391a3f3c35318651ef63de82aa855f038415747e58f5e351a344c1c30d111f7e10287528fb3))))) (q (q (q (ReplayFast.packedGroup 6 0x18041b183650b9632e476c810b078209621b9c34f0c020dcc43c43758042224402488ba863b0b3418e8db706ea24a466b82cc86eb0b3418e8db70c020b341a7837386c60d94419431d80420c7466b89b2863b0d3c300836306ca0dcc1b186011972308450e810b05be0c721b9c6010b96308437b86f905be183c35f89250b460d8c6c285910746252c26a850686cb09940568632859b0b34198c3651b6e32e42e5835f02160cc21b2c36519de21e410488c486cb18041a4836306ca172c610887f1db20b7c27383c11b0a0e8c0a784ba86cb0d941b183490c02172c37b86f91842183c35f82df0b4636141d185910a0e13544654365841233ba1afcd7d10e10c9e67782db84122332166c021059a0b6c44842cd859a0d8c1a4860105b632e4610810b05be22cc18ecd8504820e8a16dc2cd0b963aa437b89091972183c08585ab1a8e1d4c26f849c859b233c34588808483053c6a3404984ca1a345228049002e006c71d81ad0b6a1c2471841ad9e5e3e3c222413384ca04347708743091e1c32092c2e30511037e07e82db07d1035e0a284c2817f077c574403d9daa2c0a010c02101be143c06b8f35007a06941e986d9035a04944d6850f1e6a0f4c36c8133017d049628786d907a606b452382cc81af035c01080df063a105c5c340d78042037c18e8327135a008406f850f082e0c7419380d7047a3a8c2548241059a13040a48124864f037c01085c50a1e0bec1b68797064e14ec2ef85e315ca21346258626864f008406f82fb082e2fc4259827a863b105c1f58ebd1e3e1654166889d16a5090675184a91c8e0ee416641ad9d4612a42634163869a2e5a06fc1630f86037a0b1c0df007a00842e38a43093a0c9c1a98eab0fbe0f9c1e9835d0b86090418783530b1615a411d8c99035a16cc253838b022e058c2e18d7106420dcc2f585e91e320c74067424187a60f9c751835d04810c9e2e385691486037c0fd80210b861ea41b283e707a60d744d68241914a129c3cb41899a42062211dc23b04810b6e08c879a81bf0c9c2688a3501be0b6c1af40df8042170c59680df06bf28d45478327807a173c37c86bf146a0c9c4c48a3110850c9e01e85cf146a00842e18b2d01be1be435f885f1462276206fc2fb0952037c3cb8bc70a26129c1f386371c75085e2bc8e070bf904b610b89f9155d00f601e8417007a04b41ed80210c023a743ac83750a02391c71d84d10216173c378867f061220ca18fc5b311ee130218ecd590896125a16dc7e51a8e391c1d887b2807b0084047803c82cf005c08f8d34817f08f4166403d807a04b401082db0a1e02fc1768f351c16162c1a782b10106143c79a85c50db20f4c099835d0d3a059a05fc2db0a1e00f409680210b8e02fc6da823d1d2a0b343ed85e30e650b6e01e812d004218041b385c308c20b445c242a783be0e9a139c4030ab104ce1308792807b008401e836708c20e0c1ce8f3b15a2153418e8b9f027604cc25e423d85fa08f206bc5c5054e09c46798273019a1ada05fc5c505f60d7c7298b01054e2cbc746403d825a00842e380d706a202fc2c582ab007a0c9c2b4869d193206b46c18e3c817f171c06b8351025a00840fd860106ce170c230872d0bca089c05f82db0ad20d941e983e706ba0c7a1b2c5390b66180c260431f87ce14ac4cb40d7870604b401083650c020d9c2e184611d3a1d643968f3b073a0b6c6868e3d063e2e7c29d810301ad10063ba8e4687070c9c010416787060e6418f412d946a00841f585c71e3e0f6c28883d31d7a0f9c4f687930b2a2d4a01ec58b06a233e42f087df07a60f9c01e826105560e0c24c403d86720e2c164802f09721f9a010c021007a3a7c0b8403d9e3e00f4010812d07b6171c0c683eb0bce27da096c021007a12a478f83530b163af44e2812d0802054a096c4a907a6144436c858b19f23af412f8263025a00bc25c891502d6059c0ee85a509e5179e74f8021807a179c01081fb112504b636c87d6804304b42f381710d723a7c2688813004238ca409c5cb0de219fc5ca84d509b223ca35cc03d0bce05c40968e9f0d711f7e79a88f71cc91ae63ef81fb11c1179e78f83db0b8e0fac4f7856882cf0d4c79e8dbd1e3205ac0b380970b323e242f3441787b6204a096c8330b963c7c1ed849d07d6236449d812c849f180467b412d8dee1aac78f83c1025a093c49c412d8dee183c37886ad0d7100f620b803d07b604b42688e471e3e172c378867f12aa21f42e586f10cfe2e54485495587b613447238f1f12a9105e01e85cb0de20f6c78f841690fb3cd42d98b42825b00f41ed8a3f10fa0d3c2c58f350b66144c28a8be9025a199a43ec03d07b63c7c2e486f1082e20cc3ef84df1c8e242a409c55d17e9199e26f8666882f19fc419830902160962127c4170786093c1268c06807b00f42c58d1d147d01a633f8b94807b00f4034427b893a2a1a01ec49d007a09ec26885cf0dee183c2d5875389a21d4c53c824f02a228ba13dc4d10b9e1bdc355849d000a20cc78f83c118423cc452f42599c7622da01ec03d00d3127400284d9150d00f6268812502a2173c37b860f0de2127451f83790b8e09ec2b4853f10261a1c3a9803d0b4628bc2d580db00d2096430a8a6f1aca07dc7748a6690271ab44098f5f1065204e43e886d1dee204a49dc4d9127529260ed81e31409) (q (ReplayFast.packedGroup 6 0x130224bc11f138d10f621e8e5889270bec70e42e185f6123c1a582e106da1cb2025c04b1e45123e17d836d1c39122e21f8d311bd2265400c8f2288eb148443743dd84c600c21e7c5a71b6603a423943b9891606a216ec58702360d4c5e08f7116760f741e585b3095a0b241dc89f082cf025c0b34273819a0b74139429581220f3c21e829508e10f660418dea813302641ec445984c60582225c09d06a6161447c81610f1239440cf825f04c637c407c82f708de3b7c23944278a420cc42e3832f01ca31ac2b58a7e8063245401843c78b220f1a210c559084215521deca3b02f50cc61de81e70661105e68a8647060a2c0a201c491092617ea099c1331f0d0ef60728521007609a430082a50f710ee62c381ad1a6a0a542bf857b091e35ca1c3c02d0e090dce1ab810883571be435f86f70c1e1bc43568e1b035504260b68109023e2ff471d42f58846109c25d4269843e00ea07bce6703ee2cda072c2c706e605c407b826905ea172c6ba8203012a03942e586f90d7e32e40858d7d000e0f041dc88e8820318d42548e3b1e7e040217ac5cb1afa35d437886f704061b3c3078095103e2704050426984d203dc1b98171058e0e1c17a8cb90b961be435f810b000e0f041dcc94309850bd61b9898484d30dcc0b882c7070e20fa07bc3730b960b1c0b882f5077203942e586fb0d3633bc101809512620adc46640e58dee183c07b80a1887e16146988de91bee03942d1859101423d8c2be84fd04d10ee617a83730b961bdc30782c702e220a4417805919ce207217ac37302e20b1c1c38922812b16141a582651e86026c04a809100fe0ce424c833f05ea166421c857c87173d0c1b4809b06710e0e71d87d91c8d0dce16381e707060dcc6be82c70c02161470f88dd070f0e1c35d8dd087070b1c41985850c02387c16385cb0de21b3c1c1838793823d3a1c1ce4f1246084c46e4059887e3cbc08685b300b10b1e0c1818b83160084163803b1396214c0b881d10b961bec34d899d00920e9447f41b5836a252a0c5c2c700420e1c0c583830e42216a1c1c38707060e2c2e58cb90df2042c1d3c6bf13050e2e01082c700760e1c0c581710f7e1bdc30788410b560b9416f80f510410e0e0c5802100760b1c0dac831070613540da418b804200ec163838702e221544a581d1141a00841638855134a012448280890316042c6a38e3b1d9a28cc0a78a38870f00ec01082c702e2211c4e8893309aa1efc34386f113aa261c08586ad009238ec47583c11ded0e0e3df894a864f0f74261431d845e2562163c32707061da41938383063a01240038cb90782042c71d82c687070c7401d8327125e20ac0e8870b1066012444b4375800e13e465c43699c3a2c9c07a4327800e0f041938db71972042c71d8369116d0dce6be8db710e90da600383c1064e32e40858e3b1afa0c74024881f06d2074422c890286d300ec4744327906600ec00383c5000a0c74024836906e624c419388cc86e70f043f64369905220741afc2e518410c7618e8007078232e40858e3b1b6e223a18ec31d000e0f0441385cb12461bc437c84a91c8e38ec32486bf09a2042c4b1432785ca3d5218ec03b063a36dc48f431d8076222a174c6f909b20ba2163cd7d11f9096626c8258854f13f42208866854701244194259878a368200fc5c1003d08f6254899281db0d4c0764123831a334a06fc51b047903462d983bc812314744c7408f8b6e1e6202fcead0f95004e1a9801280633afc018405981a2017a020c0e309e100ee12c808f0c02008412c8351008202441b180df1cea171c01d8059070e0bb42f985ef06d60d4475f84f510a2159465640df812200ec020825906a23ad4091859d01be101a091c25906a2010475a809100760d8c1b582a3024616644d642a38be60da466b85a1049f123c715403b84b20d44020809106c600ec1278e750c02016667c82a300b2067a127c02104b20104048836300760dac1a88601054e0e243dc811b107a025c6ca88a11bde00ac26f83e90981048e1a881e10dfa024c61e8059834603e46ca403b81220d8c1b58041004209641a886010b8e335c452813102460bb473a803b1dae13f47508406807739d41c3827702fa15944a68eaf00b22fbc6118c4719662e242178cf7058e069c23a82910546319c58d807b007603546d1412384b202441b1836900820d443008eb50246170476b84fd080e22b40498107127d048e01082590082171c048836319ae15944a684a911262e0455a81511c45037e04987b8812309640208601017e33e415187b880830b3401082590242171c01082590122093c18e85f106c60dac30085011b56123406f804110f20d7c44840df8246037a020c565129a2ad402087b8863b0964048824f0c0201944a685c7004215941b189ab063a0d7c43c431d804209641a883631356077c193820d18460e1c55a8041028a068a127c601017e17ec6cf8dab0a0102460108259012204862c7824e81bf201c2b781208123008412c831d06c60d440ef80910be2037a048c3631d5e0da41a8860100ca1e0c48a894d0b5e16c42d684ed19ee15c422082010da600c404881190f950c7612c8601017e18042fb85ad0bf6077c08d83510f5a067473d849b0b01037e2548f7101be2dc2166c5911f5d0966166834f0c020c741ba8259016a224a12cc373069e) (ReplayFast.packedGroup 6 0x18541058c7f16ee3e4c0934085881604d4211841b1906082c35085910a7e0eb47878b79010a0ec45a98636825f073429f84d1043e303c0ac815b158600d406c83f900da185453286a10a9a153c63d8c7107fa11fc1fd83ad098a1bac1d48c7318ee31bc042811d076a12dc097433d839a134410f830d065e172c607815b0dee11d4085860f1972339c46740d7867615ac0f282f1085231d419d856b084a0c4426880d6867707941788a74862307941e182ad85e2087c0bf859d14b9002e12285c10015091e30084688467317466f854119a1075e2cc824683430d6468c81fe82f70e342bc416181e608ca091c495019d044e6b6846c8213104400240f98bfe16ec35e8de70bed02762ff8b6c81331b7c0fd40818a4a148c10184c680d3161c1a982b3055a025c1ee402799f6009c72883530c8a03e404081e7013a01a40b083df0e5a364421d812302f501a603480271ca20d4c32280f90212020404e80990e5a0f4421d8e5916060cf43b98e6a8133009c72883530c8a03e4084808103ce1e240898bed094e3cd41e8802f04c20262089c78905960d4c01386451ca203e4034810903ce05b42758f1c80d3009c72883530c8a03e404085af0b6216b436d806906223cd42e883d7022502666c8817a80d301a40138e5106a6191407c81090102027439683d10876396404c877302f502660138e5106a6191407c80810e5a1f442e8821900d216b436d85b10b5e09740b280990227154c2b440698b5a1b6c2d880271ca20d4c32280f90102079c04e816107be08643968d9111ca10ec6f885e102f5009e0138069022e042608485110db63af43968459005d04261e8843c80d3009c75e8970804f079c04e83530b16075c01386d115da11bc38283d10212068447c82190e5a05a40b580690f4e03346c383de8213162c0138aed07a21c140898108804f009c0eecbe70a0d009e0f38be7004e23e404e83530a621cb46e98f7c804f07740eb81e7013a05f42c58277004e1f441e885130876396479a8d250a8a120c33484b90676102c0df837304ba0f7c0b18dad1b5e0cbc0b8805509d22ae43318b150a822c12274cadb0cc62c721b9c17113710cee0f385610ece23ec47c410983ce1cb447c4069877a10ec3e040559446257c034833b13c6042443489b706e601542688d471c8e042c5c586b102ba043c40c405586e601a44db810909d2015459a8049145513a6084833b13c6257c4348d4702162e2c35881d102ba296c543862f1c4d015608488690676278c274835700a913a603489b706e60424434833b13c6202c274802d101a12740e88a79029e29621b9c069136e01645154069917e244408488690676278c03481d11b1901a6488895f00d21a4a084c95f136e1dd40fd8a230212289c1a683730ea51dd64db8a2b14461da60b6810e821328ac19d89e3136e063448882e5069a1d6434b837d06ae042451147598c1e339a3a9c33b13c6244450a82e51bad1b96254851a815b0434056839486771d4c3ac89b70dca0d3c515860106c902662c6833b013223923acc363136d1b963a9886912221b94504808912be049445f46e5936e1b945154125972a0814341867302491d4e51589b706a2288c1b181088e670814140470398b232341268ae68e0322a44a3820512011b961a48ea68b3b167457c43cd87ca0f32313c34905f63be4399459d8b3a2b545ae88d28bb3367c381459d917a2b54487455586a23aea1f2c3e51e3e2fb21e6c589094e359c1e6436f8b1614440c682651e3e0bfc7958a44861f17fc18742d9831a0d92139c2e3045e39c45ca423f840635d205ec20d050219c43408b94803f007c25584a90b6616bc2ff81bb198635542df837705b209ca00fc4e10fee08fc05e801e83cb15542ec401f89c2073425584a90b6e16cc2ff81bb0bb63c446618d5502960d5c1b780050c4e361c00f85910b3a0fd42ca88630dca384c35b81e5150e134c50e8833041a22ba372c005043e079423a837f1d361a5a0f2cd4b1859007e0dd8cc30efa1af40fb86e51a420aa400f81e48bb3226c17188ea847f02f42708237895616bc2d98c550ab62e9c25685b70bb2130c2ef8237047d03062ad8694817b030405e84a90b5e17fc5598d0d1d560d342df87008e5b086c10c802e88eb11d47838933040a23aa2fecf4d0bf91c8619881708e1b087c06f470580fe021423746fd944625f411788b882670d2c300836302660d9214ac2190b120a5431b89708d730d2c02c85111efe099436d809109320ce47188d2319d6340a35bcd3b1cc51a9605c80b706ed1a76101868d9b0200820ddc1bb037a1fba1ddc3bb0fa90b3e73782cf1b111a2e12f82b08c8f0a8417846278b7a152c65e8f488c070b9c473422b8b2a08aa2fec44917ba1af22f5c0cd1b4d179e0fb83f1055117861678f9e8b1f26ec0ba8b588a7b0f8429e4581896a12dc216456f892a36c22aac2e705ca21ca008c2b100220aca29cc9bd0d790f4e25d83d30c6d14ae2d986d905910abe15787bc890b0edc2428d5908d5139627285008a3710fc76745078a0e145469345078fa218dc35244f984fe0082246c4a9091913d61e08414891b2cd45ce423d891a347a0f7c1ef0f8d040e25485830a221e5c11e810306b913c61a58b98898f05843c483c1059637c457642db8f4a2d5416d44b993321272259c11f17fa))) (q (ReplayFast.packedGroup 6 0x1e403d8bbb0932041c2ff81fd0be633d45e7819717522f141168503179908b603c807d0bae2f42083c49903fa17fc2dd807900fa01ec224810717762f2420c8227110633d42278bb103e2065c06e8bad17522f0c124837b0e71041e3f78107195507f62ff85bb00fa01dc03d8b0d1146089c0fe87ef0892041c67a844f18ad07f62ff85bb00ee01f403d8b0d044e228c69b847703fa3d1c5958c3f162e0eec1168b2305e22bd42658b130c061cfa253c07700f60cac58543719c620994181834306e2075a24cc5ff06a609621dfc6731c410eb65ca874e871b2a843d58601069209660c385e4821b082408682590009043605080e5084e043446d838d09ee38a447e438d8142109c08682090c2623c2086c0e50412109c390852106a6060475581ad16e20b4c69d810d071a0012086c10d12c214a47a1410d84ca161c08685e90af90e36072872106a63aac1c68097023e059c59a83ad03460efc22084fd1c550e360728209084e148439083531d5606b45b88d3b05a6161c1c6805d0af216444cd8543133e1b7439041ad8b6612b425484ab044606b40b3802e8413039421387210412122e19885210b8e0022104c3531d560b72018c35300d21f340184099813238ea050cd7d0141073e2d18c270a09028624585cf0dee183c19880a119ce24c2050c48b1066001c1e085cf0de2028437b860f0662082424c8771123e24bc25781cf126e00142548e3b092e045c19c80c48933122c248c5cf0eb21bda104c6df19ce247a050c48b0b9e1be435f86f70c1e082413b882f000e33bc1e08203106602840c5448b8412135441684d9000a11fe0068bc0841335f46778209000e0f0423f42b79246189c15b893081432dcc2d980a1091511fe101817d031621fc2548e4709a2173c37c88330d7e2dca23ace150e2511be6cd82b2844700b42c3851f08dd020e041844483eb161c11181f508df098c222446d805e0ce46a8443b887600ba234cb310445116628686af0a4511162bd8e2f0afd10f644f81d1103506f626180470e45048e0de8122887707cc0f887091a5510a62148dde83ef07dc1f882aa885312446f2855f1a2110966848dd908d90e461c88926883b10146ac8ee68823145c2a58cfd0af10ff60af8d5912410fee32d8eae8047008c16943f9888e3b3a1f3c94d07e20e7a04fcb11089a0f842c4811d1c8e027a047cee7097e16dc2568dbf0e5a163c04781f1067d0f761ee810b197220ca1eec4d11a8e2a3a0c4c5c306962e641b68b9715ca070c0c485f687af152c6ef86bc804700a4011878a841705a40488f5900ba1614105849887a316f46a943c984261d521e1c7a3088d0ed67bc802087630fcc66643a98406042c31e8020821f14446934099869a12a4632880502da02641d88bf7021e2eaa008c5df002236f204cc66b0131071e0e381551a02130a0d4c3a9035102ae75e80aa875b161c34543ab87da179a0b3c35302cd0ea62cb8f2082ef1a240bb42178b5e085a1bac4fb166d0bfe2c382fe86e70fbc0ba42ad8b2a399c08882ac86b3009c35c42e18bfe16ec170433d8b961bc437b866f0c1e091e67181f917f502162ca85c1048e021219dc4a91c7637a47a781910e550336288858300360f9c36c87cf1e3e39dc13680cd08890cce2d28d170add0c6e2ba8e96815702ac1b743199c8e1cc471d4311840a35fc5ca4253841a0b9c12987410cc90c161e2820d160e24b2162c79705a634ec18242ad84be03e2127c32f14c908e627e824e8423083445c420b8bd215ea103c34f0169069e1ed81a683a703f45a241b18c023c0a0d3c55d19e1056e6d28db882b3367429b40ff85f603fa09cc3611e0104be02a88b107e6229a095c3330bc904a62ce8c22824f160c70f40d79a4e0f845f3831e810b18042ca89f300ca170404240af9e260082055c5111e5e086410d8ec1088600ba04fca4f013e2a5479240a9845e2992042c50f0b0628440d88c0b08321f8c73b8dcd111901b62098c1c807f080c3bd40378b0e270a019c6e10b55003e17282e310f50026007800919de0ab2007c475001e002415682db05ca0b9c1ba886c801f3084156400d8782001a004c2ad043e0bc40f28311067615942b5853f00120034197830d001e2f5c0a0813902962ce45b08aab09aa03cc019840b025618fc30d806b015202ac7438129083a3052007c2ad001207943978474801b07941788a7080130cec2b5840b0aca14fc18881e5055a087c17880d7067a04bc1978009155600dc1fc86150c2e3594329800d16c20c6c09a831918022ce460882c50472003c01f806c801b102c1fc86170ca6185410581271e1e003460a841b0792304a01bc03700db304c2118c16801311d4004820710e608444404009881604bc0e6853f09a200240aa831b0632021406c83f900da185c59e86531872108c20e8c35075630da042ca91156e2b140f482c50472197c3298acb0816108c20e8ac707562b22004c1d3081604bc09a853f001202140ac8a9715a62b242a68f0f09922adc320864303d2357435380af0471056629f83f900da185410581590a9a32247878b7e82b32da47878c36810b14fc2a5854f15a601b46204009881604bc09a853f010a2a5c0d38009159210745654085826a102c29f83f900da1854105808502b605642a78a6282b711fc78786eb16e905661fc86170ca6) (q (ReplayFast.packedGroup 6 0x6c0748cac803700f42d38b1b00e636cc7828043184632845a481971962006c652847d02c2189432b8137195e04f40a68b8900b62fbc78580f30996035401c867703aa02c463c827706f20ad417741378342140c5c4813717dd006e039801b083e32b20cbccad094a121c65641618d4618e40ff8caf027a05845c4419590660834514419399320c2c2b4416b82ea3cdc051413b8aca15a4298842c822f25dc4588273120d041e4be88b904e62432051c601022e081c08b80a50b82028c30085af0272041c30082eb05da168406784ff0bf504e627e8e910bf5000e08b81e7007616ec05286010b8216c42d785e51d3e02d41528297054215941f7838707ba06cc05f83a309de053c2678002822f045c2e586f70c1e168c300811702720f742e586f90d7e16442fd84f70e7a083a09cc6010dfe00ec306821e822f16ec30085c1022e183410f859d0aca298208bc5c10b7601542e188c1130220cc1398912820f0e8c075c1410481029608b81070c0217042e183e707420e7c07585bb0b6216bc74f85e505e636ac6cf82cb05a206cc0ef85890946160c052811f007604e401581730eee0a4c2b4413980aa160c2c48a650812111c11885cd0e0214b4228411f9aae364c1fc4117822e18042e085c307ce0e842dd8565193a04ec0dc4117820e18042e085c3073e0e842dd811712fe222448e820d0bca159454e8c22822f03ac0e686010b860cc44ba871109ee17ec713823905a219ea083c6010b82170c1f38a65073e0b7c2dd810709ee17ec2c88e730df9041e2dd81070b8618042e083e70dfa2992083c5c30b8218041d081cd0e220f9c5078973015222aa064c5bb0b8216b42c5853b13ce3262051ceeb1d5d02465ec869f06920d0203ec35101920d840b28139033a067c2858e851dc101ee1b183510c0204cc13286330e86024c1a181c30b3101e6370825a80ef251c41a808911a501d62cc85ef039500f601e80750de2172a03ac0a300ee01ec03a8649020e01e423a87690ef101ee03a876a80ef01d4337807900ee01ec710875080eb024403a810715c6080c03e87a107c23c7a03ec07500fa2b8a048c67f060e01d401e820300421e8403ec20d0e6901d633f8af700fa064c048803d0cde01dc03d8021031606541a6810700ea38ec0b684af023e045c19c8fa9005d01f60c98091007a1ab4337807d00ee01ec1e08197004205ac31684570eb5065e33f8af6832719fc57b8192832b1fac316875c8327024403c803d0cfe0de42e38309021618f4004418f8b6e0c2408586351e7e0ce2048c0790df61a6c33f810700ea09940c7809115ee0e2a0c7c1070cfe00f40c7876903232bdc0c5418f80f21bec34d867f020e2b8c10183690b6e16d418482ff0c75062657b836e830f02ac553416b8cde01e403b807b1c421d7a083c03d00f20de40b84079807a172c03c803d0662041c30082770c52346a083c03d06621bc433f866f00ee01ec08387ff0ec620cc18483a9050d041e01e8331020e1d7c288868d0de219fc10183070ea1041e01e83310de219bc03b807b050a0a1c17182030e8a021451a40a38b9600f203cc76f007a05c403b807b00f21d5c30e87bb0a223a94338869d050d01e601e817100ea01e43dd80a30f2a1ae405587b4814706343ca4079807a05c407287950ed21ed201ec03d071a1ce401e838d0ede028c3ab8077024900f605180790e5200f470a864f0d320a0a03cc03d03a20b945c9807700f611e201ec38d007a1c5c051870f00f21c6c25485ff030e17941aa807d00ee01ec71086750d6a1c7c22a8719087e1cac19a8a6c814700f4051871b00f2028c1c687790f6a38540e8864b0c9e1a0434c830906fe042c1ab84e10fde31f466185db1a4234340e340dd8bfe0622051c0dd00f217fc051876a81bb01e41c685ff01ba028c3ca40dd81ba01e470a81d10c96194432786810d961a64184837f02160d5c3f784f715e237f206ec079007a1c542ff80a38696096203cc38d0f9200f4392807700f6028c3b28e2100f219d2051c80f0fe601f403b80a30c9a1acc3d5805908aa1f82051c38d0f9200f470a872480f3193c70a403d807a1e1c01e80790eca00f4407803d0f561da43f94079807a0e343e4807700f60eb41df8682807b0e3401e85ff030e3b8a01ec4990b7617fc083816b007a1af4051879100f201ec3188bbc814715dc113403d82d6041c24c85ff0b7601e403d818f0146112406e803d06562ed206ec07b00f22edc3c8856d0ae6065c06e8ba517660dec3ca403d807a1e442a48f6d17ee179423181990981028e03c807b02d61264083818f0f22028c22f8bbc8147041c24c816b031e17cc068807b00f22efc0e487910f4616ec03a85010e56110c0c8857b0b72178c25980a306ba1a920c8c07900f6145c28f871d076e2ee42a08d69175d063e3d185ff0b76089c2bb84490392139423b416b820e17fc2dd849902d6089c2bb86bd08923d1c23b416b82d6041c0c885ff0b7617940c9818f0936129c0cd416b820e064424d87a30b7601d403b807b0fde1af415d81c10ada0ddc11a83bd02d62c2c18a8b0307861f743e285a083231e8c2ff819503221794232829b0ada126c35e4107820e07f40e08def195507f6083849903fa17fc2dd807900fa01ec5dd82271a6e11dc16a8019045a1af43d88585014612a4690422d80fa) (ReplayFast.packedGroup 6 0x3c02045c331135500c6001833100620d8c4d540318c02170419880030bee165450e40038c02050c065803109ee000c134808b0216392c3098004811732e43098833000a0f5419d4031800618040b9808b039602dc06380cb02e6022c0cd81cb04d2078405b8ebf06a2161c217809308de00c20e5c19b1d7e180420384a10bf616bc4e28598833711047128f608117032c30081730006022c2fc836b018e062c6b786010287081c0b9408b8116050c1a780a2828705cc06585af1012066a045c1730b5e20240c585ad0006032c1b585ef01162bfc3668142811718040b985ef10ce16bc404818b011615c42f241738006032c19889b2828708840b9400386c618041a480030bee16440a181b105be39ca0a1c34906c60d1c0a184e7029e050425e41438006184209cc8d90ad21704115411f82c215a2065cea30952171c300829309f2072c0ea80cb0a6238ec7238149028604541c7811f06d60d9c78b8e270be2105a08fc5311c7614bc74f84a90c0204e41ce8f8116b639e40cc85691cce047a0eac60106920d8c70f85330705032e74f81dd0c0213e40e581d50952355c6c9811f019625120eac4f91d3e2cd46cc82cd02a5072e2548cf70a662dc20d9c1b310f5072621e8055045e25bc0e8883a8187254c49381c90b921bdc30788d1052625043098ce709ee030c49a41c989a2136472383db1281071e17381c38b56070657186e0837f2e5472a8d8c836723d448b404f809e2e720acc1591b3105860d9850f02c106ce0d981a7106506e61f083ce8367172c37b860f0366318423041b38b8a24ec2e586f90d7e1bdc30781cf06da21e412d891e834316542c1850f05f60db410b8bf0833f086c36d80208337087c0c541998b1237220a6c9d30c0e1644338814c832f08fc27c4161847e1a3201ec03d0c55055e0598f04829b055c0a9413b9942103c652411787c60b22074c3ed03ed016e48389a900b621640e883a50d2619fc5ca88b080b70d34483805b142e253c1098a1302da04ea02dc1fb0b060d34483811700aa284c07485c10b2a2844403816d129e385c09d805b1a11045e4a780e9022d04ee1728dd716a2065a074c5571425035629583d3097901ce2b280d50acd01b63d78e3a80c71484030840b09c2176c2b3806d01d201cc09d849d00c6018445584d3150d04ee2dd86610bfe16fc2c68e13055a26b2039c5bb0cc201b42ff80731c262612039c0610b7619844e784d301d2226410684e10bb6148420589c9093a0f1466286b7185901b607480610a4216ec33084e105e204dc16d821f183201b444c88e916120c4434184131c7101b678882db0b76198409b84e10a42087c60c806100e601b436a887115562b740a28c6881d3018429085bb1e221984270893110fe0b9c07482f105b6087c36a852718320f0420984c3028a2aaa074c9490b761984498887f05ce01842ff84d304fa20bc0c08832814306dc0d8406180c2028407480070276053400280210b160d2c15e821b043220320a6c13b0696162c07482bd06b205c209dc0e90b961bdc307898504b6223a02dc2031ee5001e03080a100b6001c4d58a1d18423c246ba4007800a016c104813b091e32e400383c102161e7472582c7035a130209dc9ad041204ec23f82c682770d2c5cb826106da196c2c68cb9000e0f04085867d0c6a1e32074c05b0c0235d4101834f19da00ea064c13b019102f62d88b5f035e17041b186010b4217ec1a08c2e8143018407480a1015b28943fa89af00f70d8c03d80ac814303a4030805b13b6028445c8c63143e096c4d786e10cfe0622050c0e91449018602d80e9014202f40a689f502c2018451281990aba054c30280551d26041c2e182fb06da0c9411e878083330f6c6784061921a276c2c880610cfe2e5445c41978c32338a0b0c0e90011055e12a8732829b028409b8c20817b03a44c88009017a26bc05789ac817b26bc46e8203130a0cf44d640a180b603a400280a1017a35d465c82030216392c01040bd817a04f631389ae817b041c02a808514490286050890d1172287c17180bd04aa3d443328251045204f437e8a250b2a0ffc2c9413d817a095472989ae8143028416d8cee814322cc754890880b703a449e895710fe016c0ab8930811f0744385877e80b7255c43f808f00b61554198895080b718046e1882f12ae2334050870b12a206fc4a98833056e02bc48c8203045e016a047c95710fe137c19885cb12a200ec37b83db0f86183c49183490b4616ac606859105be23347bf81b11b0a050404740f38c1e096a074c00501d2248c2ff8c5512a2137443f8a9f12620b9c07986d50a460f042928203069633b45cd82a281d3137454f8c5501d20b7c09b813d11661dec101888f01ea22da09ec2e718c6275209bcc1b17fe23a2074c4dd153e17fc6aa8c55026e03a409e89d711d209cc2df896a827b31542ff8d5509ba2a7c09b80e90daa04f424f8a1a827b137436a8c550bfe2a7c09b80e9093e242413985bf12f103a60748870826f137454f85ff18aa04dc45988990daa148c29283c1040604f41a58ced1736012445b413d911e04de26e8a9f0bfe315463189d5143a161c67c89eb10b503ce21b86d5126103a645983c9113103562718a9e816300841f287d30d1901ce173820d00da094a02dc2e31b1e172a021c45b088d00e61cc82f08037)))) (q (q (ReplayFast.packedGroup 6 0xfe03080ad01fe03740038a1f03a2182c16f82e5121a00fc07a40ff92ae03be2e581d105d103760cb88b880b700ec056882f106e016c43080bf832e001a02dc03b106e205c42f882f015a211403185ff10b60c5c42e8273017e207c1ab834b05b100ee07780dd00c20db405681010246074407f8957144a124c01d84d300b503fe2e1836d05f602b422487ef09ee1424365869b070204dc2788f9f01fe0b842a8831a824719fc1b6882f10be124c40b8b95103d0406360806106da01e440b81d10a1a142426984f70fde284a06ec36d015a276c22485911132040437085a901ba04da080c0ad126219fc4ec8493172a23a2077c36d00c2170c2e586f90d7e1bdc30784d9039d02b65508003015903960b089e8815b04f40308003154202b450f895701ca32ec48640e58c02000c55080ad143e255c1a78ced14060c1445c40ad9542000c4ab8861015a243445c8107172a049417180550d06021c044850f0ce6183c501873304aa16241f0827f033211c46ab8483149e0f1c2d440ad80062a84056400781ca001c077818b047e24ca077c0e5000e27440b8893309aa1a1c0858e4b000a2754254880909ee184a076c51f005209ac18080931e562a6a003c0ed0a7e171c2b280ed01de0404091840b1a9a001a091c0e5129605c42c2853f000a12141f984d7194a33540a7883117f10406072817101de35d41018101134a02541af8904820303bc65c810b1c9603bc2e3830d01da32e408586350a7e001420283f3065e3292077c18b040603946ba81b481db03940b880ed1aea32e4101810b031603bc3fd8e4b1362040450d40ef82e235d4101818b0b0a32e408585c70b82392c2b583b881db03942e586fb0d3603b4418838081db0394173888081cf171c07340eb8ad2349a073c2770011038612f8da50de9035e08580ec819f30240fc8280819708140a640c9833e170c3468161043215a41648df50e8d031e1a681a3033a2b3404381691c420a2412a820317d60f32061c56901ad02fe37986911a7d02f62c382ac814b000c2e3848f0011028e43688c705062072050c0c303660cf4461822f10d9027e2c185110b8e28d42b4815881270c047d44091869a014c0be80030b8e09dc2c3818d0ed20994088807d1f0e0ac47458565065e0af41c383ef18ce2c6c53282bf03da377456c804503ea082c236407d869a01fc049809706e205a40b281d680eb12242fa40698316080c034407382a2006a034cd75124501961ac818680a7000c0b8404f8df21afc28681cd0a0a13dc37b860f0de219fc0d585ab060e064467382df04062b3403488de803b00740d840398b5a16c401c403b921a276c43082e504f900e670e85ef0ec1007600e803901d619b201cc363003a0d24051401d86c63bac1a481e303be06dc550801d0006180401c85b116be188c0d78175019e00a420189ff04de02940a7814b0076057c21889fc80771704064807280730d8c77583490c022f642fb865d0245007600e81e30b8218042ca85f707120e141b18ee500ca145c4f983330cf100c64838cbb142d007600e8031007200ec0018601040e087c094403b806200742b24039806200742b283930712180401c85f70bf6028c0a5814f1a1e10cc1fe800480730e4c1c481db03c60fec2cc40318b7600c4196866c806300c40dd8eaf03c61662018ca9f003a11241c48ecb159d0076300801d149211241c2860c803b007424e85110b06000c02a856907d614d40f78d59149208ca00ec1e314923a7c30281530b06180400e8cf7054e1b4c2fd85a504ce1d3200ec60502a606bc2d28395139a0072001c0311d3e00c401d827f000600c401d85550072113402784b5013d000e0188511010a00ec00185c71a4e022c2b4403b800600ec0188021139a355c3e789ac8077180401c803b03f60e5c1b18bd9000602fc69082f2807700c401080390c020d8c2fb8bd91dd60d2400185c702ee188c15c8d2b0b6e0c0c042805319e2355c3338568807300c42e0803b146a000c04889cd1aae1f3c2d78c8700fa00c401d80030122170451a89cd02a601d450285ef0072039c0a8839c807300c42e0803b146a024400189cd02a617bc2d68d570f9e01f403a8a050b0609b421c85af014200e40a480bd1e7203c205ec32303b902861ce80ef01c611cc2988cac80fb00c42e0803b146a01d40018091139a054c5028d570f9e166c75e80e107ea066203ac0310b8200ec0018a35012227340a98a49007600c400180910b8228d44e681531b3e02dc2f685ef00fa364c0bc8ebd073a01d409f81351525024603e8031007617042d8860106920d8c3118a351b2617640b5407d8062180401d858319ed00ee2e185c1000620cc485897b144209cc45b4031866200c401d81d90c0201f400189aa80770cc401d8003143900ee01883510c021bfc134803103be024401883510c021fa457483a1085e02842d78cfb00762d02050c5f9092a17da048c363066200c43008181136500ee14f803a8063000c018808b88160182018c60101220d3c676808b000600c4048834f0c020d8c1b280bd0b62188c5af818b051602841b940bd8c021974425408b8006022a048c003066225441988003018e18044ad8d750406062c2e486f10cfe3a546d5808b0692063c37f80bd0121031e198895b00060cc42e486f90d7e26ac30083630e0e) (q (ReplayFast.packedGroup 6 0x20c0d6407b8b0e0aac0ad82b0801b172c37886cf001a2704260400d8306003408d818a806f110401b400d801a122c0568045084e02fc056807b0b961bc424580810f120f7c101825d01ae2e8a040c48b015a0d2c2138ef1010201ec2e586f10b1a02a41018ba3021618d471d84c1149e12b404d843a8153122c2c680ad0696109c17d8ef1008a14842e382b31b8a026c13082c9015212ec0a38637000a397c0a48485016102fe2c6834b017e0a3c5cb40bf88e211cc2418f808163158c09d40ad815a02044d340ad8b961bc4022800509ae02b403d86cf0d0e042c37140ad935a020603d823f010102a66fb867c8103122c04a85cb0de21b3c04086e3004d020604081150dca009a040c48b0006112a03dc4271066020403d802680fb0c4c0d2407b887e172c37886cf00f601f4258838f0dc5020600185cb0de21b3c040848a80fb172c37b860f004e146c2d98c61154901ee247848a80db13b40134039816226d4514807b13be01b401c8005093a01f452c8a79029e2a1a01cc06d140e01ec432895d13c2200c26f802709521d346a3876d00520c0408580c5171600e44d0874a80db01ec01380b113be0114002806d00fb134c50b406d808a0014058886500f6278413e850d05ca1b0c48786a91452285c0b7843f00b2015427a806c80f726d403d890f06f225740548a07117a0494044807c80f726d4401807b145101f6432807d015902c64da807d145102b609089e0815318041a486ff145101f64ae807d121e02b44f08027095e02a4349867f0612042c04c40a985ca05b41a683a506fa07341ab8b670ff901f6401811100fa123c0998055075625fc19780a9117902b6313897f12ba02c42e080ac81631804313897f06c625742fb8595015b015413988bc813b10342168004811f08fc0c5408b823e0772031c01b02c2030a022cd4d004d00c6018894e807f20cc48989e50dde0c2200dc06301160114029803f043a016c75e82c91af20114164801b0a6203540a384c0807f014c03181f100b61454016808b0b06054c01f81b9088900fe045806303e6171c254803f0a8e15a2045c05b0b8e022c2c481dd0272014a045c003093a016c031808b0b8e14c4362408b893a000c02d85c7000a05c41978cf110ae2634476406380b600847b389690a79016e086804f8006013c4e88003009e25b400284d90b921bdc355800702e2046c01380991c760f0402d841513b9016e28b816f0b820b12027c04f000a016c46b84d90921016e02d809112c9016e0778838809f016c001800712b6046c2e486fb0d361bc433f800702fa05c403088df124a1e7c364899d009e009a030c099004d016e00180e6807f000c2e3832f003500ee02c80aa804f018401f802700b61edc0458005007613846558b9b0236273c1f08237083a134c24e83b113ad016e030803f00b62752030c027196a00ea02dc063004d00fe0138063004e00ec01f89ab013a283403084d3004e1384205827a807f009c030840b00762e6c1bc83e1061e04dc178849d14e5009e01f805b02e200fc0568027032e21fa013c03f015a009c2e586f10cfe016c01d8931172a23a40c680c0804f00fc056808f007602c410180bf1aea0cf47a088cd045208bc013837512a502fe01d803f0162080c0e38918815b00fc047810d011e016c00489ab0076024401f408f80b602b4047803f0b961bec34d80bf13aa22cc173837d06ae124c4d540bf807602b40c680bf0183016c4c240bf911e0b9c610803e815b02b4438803f0b96016c47480f30ded02b602d8009007e172c37b860f0de219bc05f80ad0042080c12340ad807e016c05680bf80b6002401f893101962262056c0090b961bdc30786f10cde091c10180e4811f016c29080090a42022c047820300b600ec22583530b0e00fc2e58223145a1bdc30781ad16e202942d182d302ce164402e817a811f33bc01f405b800600fe4ab805b143e084401f8a0300b6287c03083c50e4e255a02dc05b007626bc0c68a2480b726bc01d895700b6023c0fd8085020e0152047c05b007e0184205849d065e29e202dc03f00c2102c02d81a1093a15a4545405b83f600ea01fc9af00b618044ed808f0dc200fc2d5408f8076023c4868027143e255c3a088b8811f00ec4d7805b0c02276c2ef89570fea0b946548a1f07c20c7c6738c910c1614ec3708357039a080c337867f0c42031a02dcb6d007700ec0568985007620fc0e8806101ba26bc02d827d05ce223a02dc4d31156074414182e70d2e1a6430786bf0b523144284403f85ce22e201dc0ad007e018c02d89d5113224c42ff803b0d2a156c4eb827311d20ca44ec405b807e0184205806300b602fc29f808f0ace1a52047c05b03a2023c7b288b6811f016c01f80c103a2023c33f8307040602b41b781370c1502fe05f80c193d621fa05fc1d1017e27ac45a40bf818228744598111037e2422047c6930d820dfc1ab8ec50fdd00ee02d803b015a24644b5888705061a4c34b867f0e82183c4bd89790312339c46a403f80b600ec05680ff007e02fc4b5808f12f902fe07f803f00b604042e586fb0d3602b405f8283126102fe05680be820303fc01f80ad00b6276c4ab81d1050606fc349890d0cfe1d040c48a1e81ff02b40b88a24807f016c01d80ad007e24c44ed80bf12d500fe030803f01de25f206ec4d90dd9) (ReplayFast.packedGroup 6 0x30ac0028030803b02bc30285110afe0b5c29d80a908e239dc01c804a802f3d2c0134011802e00ac0088099010201ec01f8b95000e1a0c35d86730c1e127c06780028023004400e8dab007203ec01080971d1228f2010c0110c0200840038c63024e000a010c011003a36ac01c8e8901f601dc51e40118072010c00482f1002201dc02740118022010c00482f10042081404b804f946e029c003402180c6013c0104011808600441788a5c8023010c58781c3006e0224008404f93d601ca021c2df003a0242015c01700d2017c02782e3040a070a00bc0070b0e005c0158039091e0d2c088826501d2159466b832f14ca028c5f786d7055d00ae001804f1a3a01a410680871c9e01e200bc5870a223af40218069002e00b401580ab100e18140c98591040607042d140178086013c75e85110b0e01842bf88070c0a098c02a8591018a005c03280931092014a030c043009e3af42888061002e01940498cd7010e0cbc1738a79140229c2030c43500c2013c75e85110b0e1cb478f83eb0782114c35a86e904b6168c043859108c23e24185813880873af428880431e5e0444760830101560312054c0af08d5022604482f1012228da049c5c30e8d00e601c81fb069a3aac0548083004e024c25980ab073501fe03f88c8818b1cb40c9400d8006008459f800c8187044c04e406d80da009c0828224818304ac01340bf810612f2058c08300d901be205806e80d7102c0354071881601c2047c40b011d00161f98004804f13cc01340af887e009a055c443004d02a60b6802680cb12c401340598abe0f5a024cebd0529010e75e80648077120c0214039800e009c02c803b1e861da407a80e3007100ee101803b0006149436786e1009231843b040498222123c01d82650b6a2d7c197856514fd00e657d80488007000c01c4031800600c2051c003039101de00180768143000c09740558006015204fc0030b3902660018700812f000c4fd4091800605fa047c00309b5022e00189a8810f000c4c540818006240203dc003128d01ce001882480d3000c4954063800623ba030c0031345017e00188e280a7000c4b3404f8006225201fc003115100de00188d28043000c43b4011800620d2006c0031109001e001801113ca006c74f8003137200444f2860100360d246e78a0b000e21ac41989130112003200dc0031182065401c800310662304592872702162aa451240118022009c0018a19000e21ac149800509a609f417388c08023000c00d88330022001c43581d11022289425480210216045408e8309171606143a5868502ba021c35f8e2709e6258c268846d1bfe1002010c003007221ac0e88d471c7613441e084588037000c489800710d607441bc8a25007e0e9408583a70d31004e2c587f88023000c4dc40078006001c4dc400d824a2302003c02702360262001c0530b8e000c00880130b86001c00485830a221a340458d571b32123422240078022000c2e380090026003400380530116208c06640138022000c006800700a6171c00d80630026125c06680088027018c2e38003065e006c008804f00a600242c18511015e0f6c12182031aae366453280a106321112008c0070006014c1a98a2d0022006c03182dc8023001c1a980530b0e000c5168cf900c201a400986550b66147428f8b7108d2112c39d80108027001c1a980530b0e004c00680210232025c0b380e1006e017a009c00700c2014c0018353145a01a4006811b00250086029800700060d4c516806100d2013c2e385690b86161c67c802100e6046c03d8dd503de16dc04083211ca101ee1a9858700f608ec55a828f002101a62c385c70a220322030c00706a6014c0018a2d008a0b72006c00700a600342478090801b003400380030b8e1f0c004400d80a6001c001804f0b8e018400d8009013e058a003c00700a600342888ebd0146161c2e380c90035001e00683db00d2062c10180a9000d01a6022804f0b8e15a4029810f001b01a42e586f70c1e014c051848f0006008400680c280d3001c031808e800f001c02980a3009e171c2e1848f01563af42888103014a01a2055c00d000606d2003c00d0156246c00180068157013c031818b07da02c40298063014602ac01340b1809e00842e383910006093a051c04f00a6171c0018009146a080c6ba85c7009e000c0048053146a080c01085cb0de21bdc37d866f0c1e1a6c06780a2814b0114075404f816203040298587014a003405f804f0a2e000c2e0859501ee044402289bf0b26108420d8e47082102fe05f82fb0b96029400686f70c1e008400180c384b6261a060c0a50b8e09a400440bf80a6145c2e2809a8163011405280530b8e02b62b581a8814b058400d81a700a5018e022801a80b72cc45ce402180a6016c010851100c6029400d406380b602bc10185110b0600840d381ef00c6029617d85c301371e5c013406380b6018c00185c7065e29940cb80a080c7016c01080530076009a030c48f0035016e02d809b001a008403188810d0e042c0304063801a1d2202dc021001a011402d80a51175008600688910042018c2e586f90d7e20540018a31111502a618c802680c721e4268823f076900860318021040635d443c40638b8e0114031408b808a171c045409b801a023c440400d801a020e2548026810312a425585b30b0e))) (q (ReplayFast.packedGroup 6 0x6f426180071e0900060298057003600ac07e8001008e0fa40058f048003014c02b802b01fa00bc00a801b0066005c011808500f6021c00e8025000614640aa85590002074c08d84b70b3e002c016804f0112224a017c0850ace006e029805700c20154038800d002e00740108029004a006c0458423004e0552016c46700a200b403e807505520f64747802e805b017c021401f807a010a00ac0430282010c01880410092007c01a8d3b002a00f425e802d0e4500d60218031007a383a00fc053008600c401e804900c6050400b84bd0986384c676801d003e045c152829900f63bba018c043029e019a016c04d003d00ae019801b810612ea00bc01b0216005c041808505ea001200dc033017d005e00b8033093a001408580be802f002c02280331622006c00b84bb098616bc085811d171e001421284b908ba00ac252401780160114016810b000a341400b84a4805b010c022800b1e0a006c046803307c2008c01884bd0b5e02140128567003e0552005c0450066002a012c0610d1d006e01980831c45005e244806a801702cc3c58007800e02fc0a2803e800f002c0038019004a00a402e802d0672015c04d400780ce001c2b3800b000e02ec05b805700ee1e3c5e3400b80ce014c05b808b0016018401a849d0036005c0aa4035816e00fc014808b00da009e0858004802f3ac46e7811b00c9002e2b3800780d2002c033805b0bbe00d4047803b05fa16dc025800700e6012404580b7005204c4013808108ba005a034c04b016e228201dc00b000e16340338049043e002c00385850b1a02e4025827100ce037c01d404b8016001c02585e3004a00a400c82f900b600b419c83370b723ca42ba80688097012c003c067009200b400c83e9011e001a025c05b0016019c02480250052006417c802d0b1a161402583390135012e05b80b9009609c4386400b801600b4012802900320be402d835d0135002e041800a80db04c4040403b8092087c012802900320be403d80790d8e0802005c025003200b45b1833900c2002c2f2806f00c9005e0458029013a03c44b0811b002d002e01f808b00ce00a405b81310102042c030805b005a2d8c04780b90016164c68a8e8f00fe01b401d800480ff02ec05b80b900fe37ca047c0bb1e35022e01f8141017d0226381812d02121cda03ec5310fe100160218a410292003c0a28083097600145178a8702122a0a036c0c100d9003e5208043028a003c5174059828a010a00ec01d00f9000e02c8002810f000c00e80bc810b1a540014081803a0eca00fc003003a007a03dc003003a17f203cc01d01f2000a03bc539000501d600e8f9080e7007426640719a26000a037ccab000501ae35e800280d31fbc00140678bb6000a032c01d06a9018e2ea800280c317fc001405f8ba6000a02dc5bd0005015e2dd800280ab1374001404f803a0bda025c01d06ed01262ad80028083157c001403d8bae000a01ac5dd000500ce2708002801f003c02740318656000a007c003001e290402180310656000c2af8561008617542e98135028200f45f080d900661fc40254033803a30e417880330c8e0a742f24033803a16dc61c82f104ee03642f58033006a01ac30a8d7700aa30c402481eb059e01047a18257109e0b0c62f405585220a342f24049989209dc61881eb058100f6001855f0ac2010c2e9805707e2292c7498f4d07ee25341228c1716f6034c64982b5006a2fcc0358615007a11ec2408c8b01a2323a019cc0707e2305a018c00f006200cc001824b0abe15840298c9b063a246a019c0310496003c0194031800615840078031009200ce5d180328093326c44040318062182430b8048806300740f48035001e00c410a827705e229ca018c00f0b56316c370400f8006015412680db1482010c26e805b00e204d430d8659001e30b45b2808f099230a42ff8030801f000c00e8c5500be09dc007821303c9017e0018055049a290402d80db00e218542dd8d77023a0b7c1ad880d04f2020c7478a6e80b7000c62a8a41043e09dc70481f100aa093406d80710c2a35dc7c58a6e80ab000c5208c5500aa292c533405581b629040278053009612ac02a404b8006010c09a855f0ba6137425d83f70836301c62c8c4f16de00d4264804a80ab000c2af80430baa174c03387d50b01014e7ad8002809f3bec001404b80d6187c0474049806a01ba021cf11000500fe373800280730074001834b016a33b425e84c30b6e12ac2568d3b07d206f4026801f034605540048e5b038a097413a4037805a0ce41308f9e8063000c04184bb07960f4421483b7016100166f0800480430084400401d9542000a00dc029026100460018c550939001e24e809c8007000c00d801104fe0124003401b8022000c2c483e1003a001a002cd090161000e00880450036000c2c684850ac60154018808b000a2a1200dc011008a02b400d4031800e0044001834b0072025413280ed001211a2015cf270186121c03a40098b6e0cfc7d2834480070024003801103ce011400181a9010a15aa010c4df09560b2431b8326801b020c2154003800600443008589014a01141f08dc30b6616b402d87da8007000c2b28011008a079c04f821f0a4a1b3c370800d0042303401b400d813e087c050800d1856042c1d7402180aa000c00881e7008a2c940858635080a) (q (ReplayFast.packedGroup 2 0x600f800700a600040028017003a008400c8029006e0714004811b01160552004c001003e00140038017003a0084130834b00120bd425e810b001d001600f800700a6159c00b801d0002018401c810b1c261274002400780020184009801680030214000801f002e1e140088027003e02fa001c03300b2) (ReplayFast.packedGroup 0 0x21400f8001001a016400181570985))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23230 : (runProg 6 (evenMask 217) (s23230,get4 s23230 0) p23230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h48 h52 h54 h56 h61 h64 h76 h84 h90 h106 h107 h110 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s23230 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4686,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R (R Z5728 u45 45) u53 53),Z859,Z859⟩,⟨Z1797,Z7490,Z1797,Z1797⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5082 u84 84) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R u61 (R Z6595 u52 52) 61),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R Z7707 u40 40),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3566⟩,⟨⟨(R u65 Z427 65),Z5266,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R Z6941 u40 40),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2449 u107 107) u112 112),Z3875⟩,⟨⟨Z657,(R Z5504 u53 53),Z657,Z657⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7248 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2771 u125 125),(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4931,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z913 u84 84),(R (R Z5828 u45 45) u53 53),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1852,(R (R Z7526 u28 28) u40 40),Z1852,Z1852⟩,Z3372⟩,⟨⟨Z295,(R (R Z5130 u45 45) u84 84),Z295,Z295⟩,⟨Z1115,Z6761,Z1115,Z1115⟩,⟨(R Z2079 u120 120),(R (R Z7746 u28 28) u52 52),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3642⟩,⟨⟨Z493,(R (R Z5328 u29 29) u90 90),Z493,Z493⟩,⟨Z1391,(R Z7011 u40 40),Z1391,Z1391⟩,Z2560,(R Z4108 u53 53)⟩,⟨⟨(R Z703 u110 110),(R (R Z5538 u29 29) u53 53),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1655,Z7287,Z1655,Z1655⟩,(R Z2874 u120 120),(R Z4399 u29 29)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4973 u29 29),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z966 u84 84),(R u61 (R Z6151 u40 40) 61),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1911,Z7587,Z1911,Z1911⟩,Z3428⟩,⟨⟨(R u71 Z326 71),(R (R Z5188 u53 53) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R Z6816 u52 52),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7798 u40 40),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3759⟩,⟨⟨(R u76 Z584 76),(R Z5358 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1496 u125 125),(R Z7102 u40 40),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2632,(R (R Z4158 u45 45) u84 84)⟩,⟨⟨(R u71 Z745 71),Z5592,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,Z7346,Z1712,Z1712⟩,(R u127 (R u121 Z3055 121) 127),(R Z4453 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5034 u45 45),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,(R u61 (R Z6395 u52 52) 61),Z1054,Z1054⟩,⟨Z1956,Z7627,Z1956,Z1956⟩,Z3501⟩,⟨⟨(R u71 Z362 71),(R (R Z5231 u29 29) u53 53),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1193,(R Z6864 u40 40),Z1193,Z1193⟩,(R u106 (R u76 Z2284 76) 106),Z3827⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z5413 u53 53) u90 90),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1582,Z7204,Z1582,Z1582⟩,Z2706,Z4235⟩,⟨⟨Z798,Z5641,Z798,Z798⟩,⟨(R u106 Z1755 106),(R Z7418 u40 40),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u126 Z3203 126),Z4547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4703,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z877,Z5745,Z877,Z877⟩,⟨(R Z1817 u107 107),Z7497,(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3321⟩,⟨⟨Z267,(R Z5100 u84 84),Z267,Z267⟩,⟨(R (R Z1102 u30 30) u54 54),(R u61 (R Z6679 u40 40) 61),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),Z7717,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3572⟩,⟨⟨Z436,(R Z5286 u45 45),Z436,Z436⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z6966 u40 40),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64),Z3927⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5517 u29 29) u53 53),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1638,(R (R Z7255 u28 28) u52 52),Z1638,Z1638⟩,(R u126 Z2815 126),Z4318⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4939 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R Z5858 u53 53),Z917,Z917⟩,⟨Z1863,(R Z7547 u40 40),Z1863,Z1863⟩,Z3378⟩,⟨⟨(R u7 Z304 7),(R Z5146 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1123,(R Z6788 u40 40),Z1123,Z1123⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z7757 u28 28) u52 52),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3654⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5336 u29 29) u53 53) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1427,(R Z7020 u52 52),Z1427,Z1427⟩,Z2589,(R Z4123 u84 84)⟩,⟨⟨(R u7 Z713 7),(R (R Z5557 u29 29) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,Z7301,Z1659,Z1659⟩,(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R (R Z4408 u29 29) u53 53)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4987 u53 53),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z971,(R u61 (R Z6227 u52 52) 61),Z971,Z971⟩,⟨Z1921,(R Z7600 u40 40),Z1921,Z1921⟩,Z3452⟩,⟨⟨(R u71 Z330 71),(R Z5197 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),Z6832,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2198,Z7812,Z2198,Z2198⟩,Z3763⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5382 u45 45) u90 90) u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 Z1530 126),(R (R Z7135 u28 28) u52 52),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2644,(R Z4171 u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z5600 u45 45),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1736 u42 42),Z7364,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),Z4463⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5049,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1064,(R u61 (R Z6443 u52 52) 61),Z1064,Z1064⟩,⟨Z1969,(R Z7668 u40 40),Z1969,Z1969⟩,Z3517⟩,⟨⟨(R u71 Z367 71),(R Z5239 u45 45),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1203,(R Z6875 u40 40),Z1203,Z1203⟩,Z2336,Z3831⟩,⟨⟨Z631,Z5431,Z631,Z631⟩,⟨(R u127 Z1588 127),Z7216,(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R (R Z2717 u84 84) u120 120),(R (R Z4258 u29 29) u90 90)⟩,⟨⟨(R u1 Z814 1),(R (R Z5672 u45 45) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,(R Z7439 u40 40),Z1761,Z1761⟩,(R u127 Z3246 127),(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4716 u53 53),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z881,(R (R (R Z5792 u45 45) u53 53) u107 107),Z881,Z881⟩,⟨Z1827,Z7513,Z1827,Z1827⟩,Z3337⟩,⟨⟨Z284,(R (R Z5109 u29 29) u84 84),Z284,Z284⟩,⟨Z1106,Z6737,Z1106,Z1106⟩,⟨(R u71 Z2021 71),(R (R Z7725 u40 40) u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3614⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z5305,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z6985,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,(R u121 Z2538 121),(R Z4058 u90 90)⟩,⟨⟨Z683,(R (R Z5524 u29 29) u45 45),Z683,Z683⟩,⟨Z1643,(R Z7273 u40 40),Z1643,Z1643⟩,Z2825,Z4362⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4946 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z932,(R u61 Z6039 61),Z932,Z932⟩,⟨Z1869,(R Z7573 u40 40),Z1869,Z1869⟩,Z3412⟩,⟨⟨(R u7 Z317 7),(R (R Z5163 u84 84) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1127,(R Z6801 u40 40),Z1127,Z1127⟩,⟨(R u121 Z2128 121),(R (R Z7766 u28 28) u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3674⟩,⟨⟨(R Z545 u107 107),(R (R Z5344 u45 45) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1475,(R Z7030 u40 40),Z1475,Z1475⟩,Z2602,(R Z4130 u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z5572 u29 29),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z7326,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2957 121),(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5000,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R u61 (R Z6275 u40 40) 61),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1931,Z7614,Z1931,Z1931⟩,Z3458⟩,⟨⟨Z334,(R Z5203 u90 90),Z334,Z334⟩,⟨(R u71 Z1165 71),(R Z6837 u52 52),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,(R (R Z7825 u40 40) u52 52),Z2242,Z2242⟩,Z3778⟩,⟨⟨(R u76 Z592 76),(R (R Z5391 u45 45) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 Z1542 126),(R Z7158 u40 40),(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2652,(R Z4191 u90 90)⟩,⟨⟨(R u48 Z774 48),(R Z5619 u107 107),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1744,(R Z7386 u52 52),Z1744,Z1744⟩,Z3102,Z4494⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5065 u45 45) u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1073,(R u61 (R Z6495 u28 28) 61),Z1073,Z1073⟩,⟨(R Z1975 u110 110),(R Z7690 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3530⟩,⟨⟨Z386,Z5247,Z386,Z386⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6896 u40 40),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R (R Z2345 u110 110) u125 125),Z3859⟩,⟨⟨Z644,(R Z5446 u45 45),Z644,Z644⟩,⟨(R u127 Z1595 127),Z7224,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2755,(R Z4264 u90 90)⟩,⟨⟨(R u65 Z843 65),(R Z5682 u45 45),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,Z7454,Z1771,Z1771⟩,(R u127 Z3256 127),(R Z4642 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4917 u53 53) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,(R (R Z5812 u53 53) u107 107),Z897,Z897⟩,⟨Z1846,Z7518,Z1846,Z1846⟩,Z3353⟩,⟨⟨Z291,(R (R Z5119 u45 45) u84 84),Z291,Z291⟩,⟨Z1110,Z6756,Z1110,Z1110⟩,⟨Z2057,(R Z7734 u28 28),Z2057,Z2057⟩,Z3618⟩,⟨⟨(R u76 Z477 76),(R (R Z5319 u45 45) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1373,(R (R Z6996 u28 28) u40 40),Z1373,Z1373⟩,(R u121 Z2547 121),Z4079⟩,⟨⟨Z695,(R Z5530 u29 29),Z695,Z695⟩,⟨Z1650,(R Z7278 u40 40),Z1650,Z1650⟩,(R u127 Z2865 127),(R Z4376 u29 29)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4960,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,(R u61 (R Z6063 u28 28) 61),Z943,Z943⟩,⟨Z1900,(R Z7583 u40 40),Z1900,Z1900⟩,Z3422⟩,⟨⟨(R u71 Z321 71),(R (R Z5170 u45 45) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R Z6808 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u106 Z2177 106),Z7779,(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3716⟩,⟨⟨(R u76 Z578 76),(R Z5352 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1485,Z7084,Z1485,Z1485⟩,(R Z2610 u122 122),(R Z4139 u84 84)⟩,⟨⟨(R u71 Z736 71),(R (R Z5582 u29 29) u53 53),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),Z7336,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4446⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5027 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1046 u53 53),(R u61 (R Z6331 u40 40) 61),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z7623 u40 40),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,Z3489⟩,⟨⟨(R u7 Z339 7),(R Z5223 u29 29),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),(R (R Z6846 u28 28) u52 52),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u48 Z2259 48),(R Z7843 u40 40),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3787⟩,⟨⟨(R u76 Z597 76),(R Z5403 u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1558,(R Z7183 u40 40),Z1558,Z1558⟩,Z2665,Z4206⟩,⟨⟨Z787,(R (R Z5628 u45 45) u53 53),Z787,Z787⟩,⟨Z1751,Z7404,Z1751,Z1751⟩,(R Z3118 u122 122),Z4507⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5074 u29 29) u84 84) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R u61 (R (R Z6551 u28 28) u40 40) 61),Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R (R Z7695 u28 28) u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3545⟩,⟨⟨(R u65 Z418 65),(R Z5254 u53 53),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6920,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u48 Z2406 48),Z3863⟩,⟨⟨Z650,(R Z5482 u45 45),Z650,Z650⟩,⟨Z1606,Z7242,Z1606,Z1606⟩,(R Z2766 u125 125),(R (R Z4283 u45 45) u90 90)⟩,⟨⟨(R u65 Z851 65),Z5696,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,(R Z7472 u52 52),Z1787,Z1787⟩,(R u127 (R Z3260 u125 125) 127),Z4675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4688,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R Z5730 u45 45),Z864,Z864⟩,⟨(R Z1813 u107 107),(R Z7491 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5084 u53 53) u84 84) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1099 u54 54),(R u61 (R Z6635 u40 40) 61),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2007 71),(R Z7713 u40 40),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3568⟩,⟨⟨(R u65 Z428 65),(R (R Z5277 u45 45) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R Z6954 u40 40),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u48 Z2461 48),Z3881⟩,⟨⟨Z663,(R Z5509 u29 29),Z663,Z663⟩,⟨Z1634,(R Z7249 u28 28),Z1634,Z1634⟩,(R u126 Z2803 126),(R (R Z4299 u53 53) u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4933 u53 53),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5830 u45 45),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1856,(R (R Z7529 u28 28) u52 52),Z1856,Z1856⟩,Z3373⟩,⟨⟨Z296,(R Z5132 u84 84),Z296,Z296⟩,⟨Z1118,Z6779,Z1118,Z1118⟩,⟨(R (R Z2080 u112 112) u120 120),(R (R Z7749 u28 28) u40 40),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3645⟩,⟨⟨Z509,(R (R (R Z5332 u29 29) u45 45) u90 90),Z509,Z509⟩,⟨Z1392,Z7016,Z1392,Z1392⟩,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),Z4114⟩,⟨⟨(R Z704 u110 110),(R Z5540 u29 29),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1656,(R Z7290 u52 52),Z1656,Z1656⟩,(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R Z4403 u29 29)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4975 u29 29) u53 53),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z967 u84 84),(R u61 Z6175 61),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1914,(R Z7590 u28 28),Z1914,Z1914⟩,Z3430⟩,⟨⟨(R u71 Z327 71),(R Z5193 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),(R Z6829 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z7801 u52 52),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3760⟩,⟨⟨(R u76 Z585 76),(R (R Z5359 u53 53) u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1497 u125 125),Z7120,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R (R (R Z2634 u49 49) u52 52) u59 59),(R Z4166 u84 84)⟩,⟨⟨(R u71 Z746 71),Z5593,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1713,Z7347,Z1713,Z1713⟩,(R u127 (R u121 Z3057 121) 127),(R Z4454 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5043 u53 53),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1056,(R u61 Z6407 61),Z1056,Z1056⟩,⟨Z1957,Z7636,Z1957,Z1957⟩,Z3505⟩,⟨⟨(R u71 Z363 71),(R Z5233 u29 29),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u56 Z1195 56),Z6865,(R u56 Z1195 56),(R u56 Z1195 56)⟩,(R u76 Z2288 76),Z3828⟩,⟨⟨Z626,(R Z5419 u29 29),Z626,Z626⟩,⟨(R u127 Z1583 127),Z7208,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R Z2713 u120 120),(R Z4239 u53 53)⟩,⟨⟨(R u76 Z801 76),Z5645,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u106 Z1756 106),Z7427,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u126 Z3208 126),(R Z4598 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4704,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z878,(R Z5748 u53 53),Z878,Z878⟩,⟨Z1818,(R Z7499 u52 52),Z1818,Z1818⟩,Z3326⟩,⟨⟨Z268,(R (R Z5102 u29 29) u84 84),Z268,Z268⟩,⟨Z1103,(R u61 (R (R Z6683 u40 40) u52 52) 61),Z1103,Z1103⟩,⟨(R u71 Z2016 71),(R Z7718 u40 40),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3579⟩,⟨⟨Z440,(R (R Z5288 u45 45) u53 53),Z440,Z440⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6972 u28 28),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R (R u48 (R Z2479 u40 40) 48) u64 64),(R Z3939 u107 107)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5519 u29 29),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1640,(R Z7260 u40 40),Z1640,Z1640⟩,(R u126 Z2816 126),Z4322⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4941 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,(R Z5864 u53 53),Z919,Z919⟩,⟨Z1864,(R Z7550 u52 52),Z1864,Z1864⟩,Z3382⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5157 u45 45) u84 84) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1124,Z6795,Z1124,Z1124⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z7759 u28 28) u40 40),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3656⟩,⟨⟨(R Z517 u12 12),(R (R Z5338 u29 29) u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u76 Z1430 76),Z7024,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2592,(R Z4124 u84 84)⟩,⟨⟨(R u7 Z714 7),(R (R Z5560 u29 29) u45 45),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),Z7313,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R Z4415 u29 29)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4993 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z973,(R u61 Z6247 61),Z973,Z973⟩,⟨Z1922,(R Z7607 u40 40),Z1922,Z1922⟩,Z3454⟩,⟨⟨(R u71 Z331 71),(R (R Z5199 u90 90) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),(R Z6834 u40 40),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,(R Z7813 u52 52),Z2207,Z2207⟩,Z3764⟩,⟨⟨(R u76 Z589 76),(R (R Z5384 u90 90) u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u126 Z1535 126),(R Z7147 u40 40),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2645,(R (R Z4175 u53 53) u84 84)⟩,⟨⟨Z754,Z5602,Z754,Z754⟩,⟨(R u106 Z1740 106),(R Z7378 u40 40),(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5052 u53 53),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1067,(R u61 (R Z6455 u28 28) 61),Z1067,Z1067⟩,⟨(R Z1971 u110 110),(R Z7673 u40 40),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3521⟩,⟨⟨(R u71 Z368 71),Z5241,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1210,(R (R Z6876 u40 40) u52 52),Z1210,Z1210⟩,Z2339,Z3832⟩,⟨⟨Z632,(R Z5435 u45 45),Z632,Z632⟩,⟨(R u127 Z1589 127),(R Z7217 u28 28),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R (R Z2718 u84 84) u120 120),(R (R Z4259 u29 29) u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z5674 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1767,(R Z7446 u28 28),Z1767,Z1767⟩,(R u127 Z3247 127),(R Z4627 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4905 u84 84) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,(R (R Z5794 u45 45) u107 107),Z882,Z882⟩,⟨Z1833,Z7514,Z1833,Z1833⟩,Z3339⟩,⟨⟨Z287,(R (R (R Z5111 u29 29) u53 53) u84 84),Z287,Z287⟩,⟨Z1107,(R Z6743 u40 40),Z1107,Z1107⟩,⟨(R u71 Z2022 71),(R Z7726 u40 40),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3615⟩,⟨⟨(R u76 Z467 76),(R Z5308 u53 53),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z6986,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,(R u121 Z2541 121),(R Z4059 u90 90)⟩,⟨⟨Z684,(R Z5526 u29 29),Z684,Z684⟩,⟨Z1644,Z7274,Z1644,Z1644⟩,(R u56 Z2832 56),(R Z4370 u29 29)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4948 u53 53) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z938,(R u61 Z6043 61),Z938,Z938⟩,⟨Z1870,(R Z7578 u28 28),Z1870,Z1870⟩,Z3413⟩,⟨⟨(R u71 Z318 71),(R (R Z5166 u45 45) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1128,Z6802,Z1128,Z1128⟩,⟨(R u106 Z2164 106),(R (R Z7768 u28 28) u52 52),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3675⟩,⟨⟨(R u76 Z573 76),(R Z5346 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1479,(R Z7032 u52 52),Z1479,Z1479⟩,Z2605,(R (R Z4134 u29 29) u84 84)⟩,⟨⟨(R u7 Z723 7),(R (R Z5573 u29 29) u53 53),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),Z7332,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2961 121),(R Z4438 u45 45)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5006,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R u61 Z6307 61),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z7615,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z3465⟩,⟨⟨(R u7 Z335 7),(R Z5206 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),Z6838,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u48 Z2247 48),Z7827,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3780⟩,⟨⟨(R u76 Z593 76),(R (R Z5392 u45 45) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1546 126),(R Z7163 u40 40),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2660,(R Z4199 u29 29)⟩,⟨⟨(R u48 Z778 48),(R (R Z5621 u53 53) u107 107),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u106 Z1746 106),(R Z7393 u52 52),(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z3106,(R Z4498 u53 53)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5067 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1074,(R u61 (R Z6515 u40 40) 61),Z1074,Z1074⟩,⟨(R Z1976 u110 110),(R Z7691 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3531⟩,⟨⟨(R u1 Z389 1),(R Z5249 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6910,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R (R Z2346 u110 110) u125 125),Z3860⟩,⟨⟨Z646,(R (R Z5473 u45 45) u107 107),Z646,Z646⟩,⟨(R u127 Z1597 127),(R Z7225 u52 52),(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2757,(R Z4266 u90 90)⟩,⟨⟨(R u65 Z845 65),(R (R Z5683 u45 45) u53 53),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,(R Z7456 u40 40),Z1773,Z1773⟩,(R u127 Z3257 127),(R Z4643 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4919 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,(R Z5823 u45 45),Z909,Z909⟩,⟨Z1847,Z7519,Z1847,Z1847⟩,Z3355⟩,⟨⟨Z292,(R Z5121 u84 84),Z292,Z292⟩,⟨Z1112,Z6758,Z1112,Z1112⟩,⟨Z2069,(R (R Z7736 u28 28) u40 40),Z2069,Z2069⟩,Z3619⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z5321 u90 90),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1375,(R (R Z6999 u28 28) u52 52),Z1375,Z1375⟩,(R u121 Z2548 121),(R Z4091 u45 45)⟩,⟨⟨(R Z700 u110 110),(R (R Z5533 u29 29) u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1652,(R Z7283 u40 40),Z1652,Z1652⟩,(R u127 Z2866 127),(R (R Z4390 u29 29) u45 45)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4964,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z954,(R u61 Z6079 61),Z954,Z954⟩,⟨Z1902,Z7584,Z1902,Z1902⟩,Z3424⟩,⟨⟨(R u71 Z322 71),(R (R Z5179 u53 53) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),Z6811,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z7780 u52 52),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3729⟩,⟨⟨(R u76 Z579 76),(R (R Z5354 u90 90) u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1487,(R Z7090 u40 40),Z1487,Z1487⟩,(R Z2611 u122 122),(R Z4142 u84 84)⟩,⟨⟨(R u71 Z739 71),Z5587,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),Z7337,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u127 (R u121 Z3045 121) 127),Z4447⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5030 u45 45),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1049 u29 29) u53 53),(R u61 Z6335 61),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1951,(R Z7624 u40 40),Z1951,Z1951⟩,Z3495⟩,⟨⟨(R u7 Z340 7),(R Z5224 u29 29),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R Z6847 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R Z7844 u40 40) u52 52),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,Z3789⟩,⟨⟨(R u76 Z598 76),(R (R Z5404 u53 53) u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1559,Z7195,Z1559,Z1559⟩,Z2694,Z4211⟩,⟨⟨(R u76 Z790 76),(R Z5630 u45 45),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u106 Z1752 106),(R Z7406 u40 40),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R Z3119 u122 122),Z4531⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5075 u84 84) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R u61 (R Z6555 u28 28) 61),Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R Z7696 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3550⟩,⟨⟨(R u65 Z421 65),Z5256,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),Z6925,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u48 Z2408 48),Z3864⟩,⟨⟨Z651,(R (R Z5484 u45 45) u53 53),Z651,Z651⟩,⟨Z1614,(R Z7243 u40 40),Z1614,Z1614⟩,(R Z2767 u125 125),(R Z4290 u90 90)⟩,⟨⟨(R u65 Z853 65),Z5700,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,(R Z7474 u40 40),Z1788,Z1788⟩,(R u127 (R Z3261 u125 125) 127),Z4676⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4695 u53 53),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z875,(R Z5739 u53 53),Z875,Z875⟩,⟨(R Z1815 u107 107),Z7494,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z3317⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5086 u84 84) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R u61 (R Z6647 u52 52) 61),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),Z7715,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3569⟩,⟨⟨(R u65 Z430 65),(R Z5279 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1282 u90 90),(R Z6961 u28 28),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64),(R Z3903 u84 84)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5513 u29 29) u45 45),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1635,(R Z7250 u28 28),Z1635,Z1635⟩,(R u126 Z2806 126),(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4935,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z915 u90 90),(R (R Z5833 u45 45) u53 53),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1860,(R Z7530 u28 28),Z1860,Z1860⟩,Z3375⟩,⟨⟨Z297,(R (R Z5134 u53 53) u84 84),Z297,Z297⟩,⟨Z1119,Z6780,Z1119,Z1119⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z7752 u28 28) u52 52),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3647⟩,⟨⟨Z512,(R (R Z5334 u29 29) u90 90),Z512,Z512⟩,⟨Z1393,(R Z7017 u40 40),Z1393,Z1393⟩,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z4115⟩,⟨⟨(R u7 Z707 7),(R (R Z5553 u29 29) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1657,Z7295,Z1657,Z1657⟩,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R Z4406 u29 29) u53 53)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4983 u45 45),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z968 u84 84),(R u61 (R Z6195 u28 28) 61),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1919,(R (R Z7592 u28 28) u40 40),Z1919,Z1919⟩,Z3446⟩,⟨⟨(R u71 Z328 71),(R (R Z5194 u29 29) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),Z6830,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2194,(R Z7808 u40 40),Z2194,Z2194⟩,Z3761⟩,⟨⟨(R u76 Z586 76),(R Z5361 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1498 u125 125),(R Z7123 u40 40),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R (R (R Z2635 u49 49) u52 52) u59 59),(R Z4167 u84 84)⟩,⟨⟨(R u71 Z748 71),(R Z5594 u53 53),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1724,(R Z7356 u28 28),Z1724,Z1724⟩,(R u121 Z3059 121),(R Z4455 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5045,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1058,(R u61 (R Z6411 u28 28) 61),Z1058,Z1058⟩,⟨Z1960,(R (R Z7647 u28 28) u40 40),Z1960,Z1960⟩,Z3509⟩,⟨⟨(R u71 Z364 71),Z5235,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u56 Z1197 56),Z6866,(R u56 Z1197 56),(R u56 Z1197 56)⟩,Z2332,Z3829⟩,⟨⟨Z628,(R Z5425 u29 29),Z628,Z628⟩,⟨Z1585,(R Z7210 u40 40),Z1585,Z1585⟩,(R (R Z2714 u84 84) u120 120),Z4247⟩,⟨⟨(R Z808 u112 112),(R Z5648 u53 53),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1757,(R Z7434 u28 28),Z1757,Z1757⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4714 u53 53),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z879,(R (R Z5790 u45 45) u107 107),Z879,Z879⟩,⟨Z1820,Z7505,Z1820,Z1820⟩,Z3333⟩,⟨⟨Z269,(R (R Z5103 u29 29) u84 84),Z269,Z269⟩,⟨Z1104,(R u61 (R Z6711 u52 52) 61),Z1104,Z1104⟩,⟨(R u71 Z2018 71),(R Z7723 u40 40),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3611⟩,⟨⟨Z446,(R Z5290 u45 45),Z446,Z446⟩,⟨Z1341,Z6976,Z1341,Z1341⟩,(R (R u48 (R (R Z2480 u40 40) u46 46) 48) u64 64),(R Z4050 u84 84)⟩,⟨⟨Z679,(R Z5521 u29 29),Z679,Z679⟩,⟨Z1641,(R Z7267 u40 40),Z1641,Z1641⟩,(R u126 Z2818 126),(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4943 u90 90) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z922,(R u61 (R Z5991 u28 28) 61),Z922,Z922⟩,⟨Z1866,(R Z7557 u40 40),Z1866,Z1866⟩,Z3384⟩,⟨⟨(R u7 Z314 7),(R (R Z5159 u84 84) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1125,(R Z6796 u28 28),Z1125,Z1125⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R (R Z7761 u28 28) u40 40) u52 52),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3661⟩,⟨⟨(R Z518 u12 12),(R Z5340 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u76 Z1439 76),(R Z7028 u40 40),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2598,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5562 u29 29) u45 45) u53 53),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),Z7314,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2955 121),Z4422⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4994 u45 45),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z976,(R u61 (R Z6255 u28 28) 61),Z976,Z976⟩,⟨Z1923,Z7608,Z1923,Z1923⟩,Z3455⟩,⟨⟨(R u71 Z332 71),(R (R Z5200 u45 45) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),Z6835,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2210 u41 41) u59 59),(R Z7823 u40 40),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,Z3775⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5386 u53 53) u90 90) u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u126 Z1536 126),(R Z7150 u52 52),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2646,(R Z4182 u84 84)⟩,⟨⟨Z758,(R Z5604 u53 53),Z758,Z758⟩,⟨Z1741,Z7384,Z1741,Z1741⟩,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z4482 u45 45)⟩⟩,⟨⟨⟨Z164,(R (R Z5057 u84 84) u90 90),Z164,Z164⟩,⟨Z1070,(R u61 Z6471 61),Z1070,Z1070⟩,⟨(R Z1972 u110 110),(R Z7683 u52 52),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3524⟩,⟨⟨(R u71 Z369 71),(R Z5243 u53 53),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1222,Z6878,Z1222,Z1222⟩,(R (R Z2342 u110 110) u125 125),Z3854⟩,⟨⟨Z635,Z5437,Z635,Z635⟩,⟨(R u127 Z1592 127),Z7220,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2748,(R Z4262 u90 90)⟩,⟨⟨(R u1 Z823 1),(R (R Z5676 u53 53) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1768,(R (R Z7448 u28 28) u40 40),Z1768,Z1768⟩,(R u127 Z3254 127),(R Z4631 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4907 u29 29) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z885,(R (R Z5803 u53 53) u107 107),Z885,Z885⟩,⟨(R (R Z1839 u40 40) u52 52),Z7515,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,Z3351⟩,⟨⟨Z289,(R (R Z5113 u29 29) u84 84),Z289,Z289⟩,⟨Z1108,Z6749,Z1108,Z1108⟩,⟨(R u71 Z2023 71),Z7727,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3616⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R Z5313 u29 29) u90 90),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1368,(R Z6994 u28 28),Z1368,Z1368⟩,(R u121 Z2542 121),(R Z4067 u29 29)⟩,⟨⟨Z686,(R Z5527 u29 29),Z686,Z686⟩,⟨Z1646,Z7275,Z1646,Z1646⟩,(R u127 Z2862 127),(R Z4371 u29 29)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4950 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z940,(R u61 Z6047 61),Z940,Z940⟩,⟨Z1871,Z7580,Z1871,Z1871⟩,Z3415⟩,⟨⟨(R u71 Z319 71),(R (R Z5167 u45 45) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,(R Z6804 u52 52),Z1129,Z1129⟩,⟨(R u106 Z2166 106),(R Z7777 u40 40),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3677⟩,⟨⟨(R u76 Z575 76),(R Z5347 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1481,Z7045,Z1481,Z1481⟩,(R Z2607 u122 122),(R (R Z4135 u29 29) u84 84)⟩,⟨⟨Z728,(R Z5575 u29 29),Z728,Z728⟩,⟨(R u65 Z1695 65),(R Z7333 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2962 121),(R Z4439 u45 45)⟩⟩,⟨⟨⟨Z88,(R Z5023 u107 107),Z88,Z88⟩,⟨Z1023,(R u61 (R Z6311 u28 28) 61),Z1023,Z1023⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z7616 u52 52),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,Z3469⟩,⟨⟨(R u7 Z336 7),(R Z5214 u45 45),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R Z6841 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u48 Z2248 48),(R Z7828 u52 52),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3783⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5393 u45 45) u53 53) u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1547 u90 90),(R (R Z7165 u40 40) u52 52),(R Z1547 u90 90),(R Z1547 u90 90)⟩,Z2661,Z4202⟩,⟨⟨(R Z779 u12 12),(R Z5626 u45 45),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u106 Z1749 106),Z7398,(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z3115,Z4505⟩⟩,⟨⟨⟨Z194,(R (R Z5069 u53 53) u84 84),Z194,Z194⟩,⟨Z1075,(R u61 (R Z6527 u52 52) 61),Z1075,Z1075⟩,⟨Z1977,(R (R Z7692 u28 28) u40 40),Z1977,Z1977⟩,Z3533⟩,⟨⟨(R u1 Z392 1),(R Z5250 u45 45),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1232 u120 120),Z6911,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R Z2347 u125 125),Z3861⟩,⟨⟨Z647,(R Z5475 u107 107),Z647,Z647⟩,⟨(R u127 Z1598 127),Z7240,(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2758,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u65 Z847 65),(R Z5685 u45 45),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1779,Z7461,Z1779,Z1779⟩,(R u127 (R Z3258 u125 125) 127),(R Z4644 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4921 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5824 u45 45) u53 53),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1850,(R Z7520 u52 52),Z1850,Z1850⟩,Z3357⟩,⟨⟨Z293,(R (R Z5123 u53 53) u84 84),Z293,Z293⟩,⟨Z1113,(R Z6759 u40 40),Z1113,Z1113⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R Z7739 u28 28) u52 52),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3620⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R Z5325 u90 90),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1388,(R Z7000 u28 28),Z1388,Z1388⟩,(R u121 Z2550 121),Z4103⟩,⟨⟨(R Z701 u110 110),(R Z5536 u29 29),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1653,(R Z7284 u40 40),Z1653,Z1653⟩,(R u127 Z2868 127),(R (R Z4392 u29 29) u45 45)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4967 u29 29),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z958,(R u61 (R Z6083 u40 40) 61),Z958,Z958⟩,⟨Z1903,Z7585,Z1903,Z1903⟩,Z3425⟩,⟨⟨(R u71 Z324 71),(R Z5181 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R Z6813 u40 40),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z7787 u40 40),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3732⟩,⟨⟨(R u76 Z581 76),(R (R Z5355 u45 45) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1490,Z7096,Z1490,Z1490⟩,(R Z2612 u122 122),(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u71 Z740 71),(R Z5589 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),(R Z7338 u40 40),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z3046 121),Z4450⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5031 u45 45),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,(R u61 Z6359 61),Z1051,Z1051⟩,⟨Z1953,(R (R Z7625 u40 40) u52 52),Z1953,Z1953⟩,Z3498⟩,⟨⟨(R u7 Z342 7),(R (R Z5227 u29 29) u45 45),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),Z6852,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u106 Z2282 106),(R Z7845 u40 40),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3823⟩,⟨⟨Z599,(R Z5406 u90 90),Z599,Z599⟩,⟨(R Z1574 u29 29),(R Z7197 u40 40),(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2695,(R Z4223 u45 45)⟩,⟨⟨(R u76 Z795 76),Z5638,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u106 Z1753 106),Z7412,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R Z3120 u122 122),Z4535⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5077 u84 84) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R u61 (R Z6559 u28 28) 61),Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z7698,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3563⟩,⟨⟨(R u65 Z422 65),(R Z5260 u45 45),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),Z6926,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u127 Z2441 127),Z3866⟩,⟨⟨Z652,(R Z5486 u45 45),Z652,Z652⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7245,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2769 u125 125),(R Z4291 u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z5703 u53 53),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,(R Z7479 u40 40),Z1790,Z1790⟩,(R u127 (R Z3263 u125 125) 127),(R Z4678 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4702,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z876,Z5741,Z876,Z876⟩,⟨(R Z1816 u107 107),(R Z7496 u40 40),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z3319⟩,⟨⟨Z247,(R (R Z5094 u45 45) u84 84),Z247,Z247⟩,⟨(R (R Z1101 u30 30) u54 54),(R u61 (R Z6675 u40 40) 61),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),(R Z7716 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3570⟩,⟨⟨(R u65 Z431 65),(R Z5283 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z6964,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,(R (R u48 (R Z2477 u46 46) 48) u64 64),Z3923⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5515 u29 29),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1637,(R (R Z7252 u28 28) u40 40),Z1637,Z1637⟩,(R u126 Z2807 126),(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4938 u29 29) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5855,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1861,Z7532,Z1861,Z1861⟩,Z3376⟩,⟨⟨Z298,(R Z5136 u84 84),Z298,Z298⟩,⟨Z1121,Z6782,Z1121,Z1121⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z7754 u28 28) u40 40),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3651⟩,⟨⟨(R Z514 u12 12),(R (R Z5335 u29 29) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u76 Z1426 76),Z7019,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4122 u84 84)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5555 u29 29) u53 53) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1658,Z7300,Z1658,Z1658⟩,(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R Z4407 u29 29) u53 53)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4985,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,(R u61 (R Z6215 u40 40) 61),Z969,Z969⟩,⟨Z1920,(R (R Z7595 u28 28) u52 52),Z1920,Z1920⟩,Z3447⟩,⟨⟨(R u71 Z329 71),(R Z5195 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),Z6831,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2196,(R (R Z7810 u40 40) u52 52),Z2196,Z2196⟩,Z3762⟩,⟨⟨(R u76 Z587 76),(R Z5371 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1499 u125 125),(R (R Z7132 u28 28) u40 40),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2640,(R Z4170 u84 84)⟩,⟨⟨(R u71 Z749 71),Z5596,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1734 u42 42),(R (R Z7357 u28 28) u40 40),(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z3071,Z4462⟩⟩,⟨⟨⟨Z141,(R Z5047 u53 53),Z141,Z141⟩,⟨Z1062,(R u61 (R Z6431 u40 40) 61),Z1062,Z1062⟩,⟨Z1963,(R (R Z7650 u28 28) u52 52),Z1963,Z1963⟩,Z3512⟩,⟨⟨(R u71 Z366 71),(R Z5238 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u56 Z1200 56),(R Z6874 u40 40),(R u56 Z1200 56),(R u56 Z1200 56)⟩,Z2334,Z3830⟩,⟨⟨Z629,(R Z5429 u29 29),Z629,Z629⟩,⟨(R u127 Z1586 127),Z7212,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R (R Z2715 u84 84) u120 120),(R Z4254 u90 90)⟩,⟨⟨Z811,Z5661,Z811,Z811⟩,⟨(R u106 Z1758 106),Z7437,(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u127 Z3245 127),(R Z4603 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4715 u53 53),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z880,(R (R Z5791 u45 45) u107 107),Z880,Z880⟩,⟨Z1822,(R Z7512 u28 28),Z1822,Z1822⟩,Z3335⟩,⟨⟨Z270,(R (R (R Z5107 u29 29) u45 45) u84 84),Z270,Z270⟩,⟨Z1105,Z6714,Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R Z7724 u40 40),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3613⟩,⟨⟨Z457,Z5301,Z457,Z457⟩,⟨Z1358,(R Z6982 u28 28),Z1358,Z1358⟩,(R u121 Z2535 121),Z4055⟩,⟨⟨Z681,(R (R Z5523 u29 29) u107 107),Z681,Z681⟩,⟨Z1642,Z7269,Z1642,Z1642⟩,(R Z2821 u120 120),Z4346⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4944 u45 45) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,(R u61 (R Z6011 u40 40) 61),Z926,Z926⟩,⟨Z1868,(R (R Z7559 u40 40) u52 52),Z1868,Z1868⟩,Z3385⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5161 u53 53) u84 84) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1126,Z6799,Z1126,Z1126⟩,⟨(R u121 Z2126 121),(R (R Z7764 u28 28) u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3672⟩,⟨⟨(R u76 Z522 76),(R Z5341 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z7029 u40 40) u52 52),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2599,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u7 Z719 7),(R (R Z5564 u29 29) u45 45),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),Z7320,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2956 121),Z4426⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4998 u53 53),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z982,(R u61 Z6271 61),Z982,Z982⟩,⟨Z1924,(R Z7613 u40 40),Z1924,Z1924⟩,Z3456⟩,⟨⟨(R u71 Z333 71),(R Z5202 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),Z6836,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2212 u41 41) u59 59),(R Z7824 u40 40),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,Z3776⟩,⟨⟨(R u76 Z591 76),(R (R Z5388 u90 90) u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 Z1541 126),(R Z7153 u40 40),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2649,(R Z4183 u84 84)⟩,⟨⟨(R u48 Z768 48),(R (R Z5617 u45 45) u107 107),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u106 Z1743 106),Z7385,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4490⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5060 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1072,(R u61 (R Z6475 u40 40) 61),Z1072,Z1072⟩,⟨(R Z1974 u110 110),(R Z7689 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3528⟩,⟨⟨(R u71 Z370 71),Z5245,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1229 u84 84),Z6880,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R (R Z2344 u110 110) u125 125),Z3858⟩,⟨⟨Z641,Z5441,Z641,Z641⟩,⟨(R u127 Z1594 127),(R Z7222 u40 40),(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2749,(R Z4263 u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z5678 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,(R (R Z7451 u28 28) u52 52),Z1770,Z1770⟩,(R u127 Z3255 127),(R (R Z4635 u45 45) u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4913 u45 45) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z887,(R Z5805 u107 107),Z887,Z887⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z7517 u40 40),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,Z3352⟩,⟨⟨Z290,(R Z5115 u84 84),Z290,Z290⟩,⟨Z1109,Z6753,Z1109,Z1109⟩,⟨Z2024,(R Z7728 u52 52),Z2024,Z2024⟩,Z3617⟩,⟨⟨(R u106 Z473 106),(R Z5314 u90 90),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1372,(R Z6995 u28 28),Z1372,Z1372⟩,(R u121 Z2544 121),Z4071⟩,⟨⟨Z692,(R (R Z5528 u29 29) u53 53),Z692,Z692⟩,⟨Z1649,(R Z7276 u52 52),Z1649,Z1649⟩,Z2863,(R Z4374 u29 29)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4958 u45 45),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,(R u61 Z6059 61),Z941,Z941⟩,⟨(R Z1893 u45 45),Z7581,(R Z1893 u45 45),(R Z1893 u45 45)⟩,Z3418⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5168 u45 45) u53 53) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),Z6807,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u106 Z2171 106),Z7778,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3679⟩,⟨⟨(R u76 Z577 76),(R (R Z5348 u53 53) u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1484,(R Z7048 u40 40),Z1484,Z1484⟩,(R Z2608 u122 122),(R Z4138 u84 84)⟩,⟨⟨(R u71 Z733 71),(R Z5579 u29 29),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),Z7334,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2963 121),(R Z4440 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5025 u53 53) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1044 u29 29),(R u61 Z6323 61),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7618 u40 40),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3471⟩,⟨⟨(R u7 Z337 7),Z5216,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R (R Z6843 u28 28) u40 40),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2250,(R (R Z7835 u40 40) u52 52),Z2250,Z2250⟩,Z3784⟩,⟨⟨(R u76 Z596 76),(R (R Z5395 u45 45) u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1553,(R Z7168 u52 52),Z1553,Z1553⟩,Z2663,Z4203⟩,⟨⟨(R u76 Z785 76),(R Z5627 u45 45),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1750,Z7400,Z1750,Z1750⟩,Z3117,Z4506⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5071 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R u61 (R Z6543 u28 28) 61),Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z7694 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3534⟩,⟨⟨(R u65 Z415 65),Z5252,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6912 u40 40),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2401,Z3862⟩,⟨⟨Z649,(R Z5479 u107 107),Z649,Z649⟩,⟨Z1600,Z7241,Z1600,Z1600⟩,Z2761,(R (R Z4282 u45 45) u90 90)⟩,⟨⟨(R u65 Z849 65),(R Z5694 u53 53),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,(R Z7463 u40 40),Z1782,Z1782⟩,(R u127 (R Z3259 u125 125) 127),Z4674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4929 u45 45),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5826 u45 45),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1851,(R Z7524 u28 28),Z1851,Z1851⟩,Z3359⟩,⟨⟨Z294,(R Z5125 u84 84),Z294,Z294⟩,⟨Z1114,Z6760,Z1114,Z1114⟩,⟨(R Z2078 u112 112),(R (R Z7743 u28 28) u40 40),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3633⟩,⟨⟨(R u106 Z484 106),(R (R Z5327 u29 29) u90 90),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1389,(R Z7004 u40 40),Z1389,Z1389⟩,(R u121 Z2551 121),(R Z4107 u53 53)⟩,⟨⟨(R Z702 u110 110),(R Z5537 u29 29),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1654,(R (R Z7285 u40 40) u52 52),Z1654,Z1654⟩,(R u127 Z2869 127),(R Z4397 u29 29)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4971 u29 29) u45 45),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),(R u61 (R Z6131 u28 28) 61),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1905,(R Z7586 u52 52),Z1905,Z1905⟩,Z3427⟩,⟨⟨(R u71 Z325 71),(R Z5185 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),Z6814,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z7792 u52 52),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3756⟩,⟨⟨(R u76 Z582 76),(R Z5357 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1495 u125 125),Z7099,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2613,(R (R Z4155 u84 84) u107 107)⟩,⟨⟨(R u71 Z742 71),(R Z5590 u45 45),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),Z7342,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z3048 121),Z4451⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5032 u45 45) u53 53),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1053,(R u61 (R Z6383 u40 40) 61),Z1053,Z1053⟩,⟨Z1954,(R Z7626 u40 40),Z1954,Z1954⟩,Z3500⟩,⟨⟨(R u71 Z361 71),(R Z5229 u29 29),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,(R Z6858 u40 40),Z1182,Z1182⟩,⟨(R u106 (R u76 Z2283 76) 106),(R (R Z7848 u40 40) u52 52),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,Z3826⟩,⟨⟨(R Z621 u45 45),(R Z5410 u90 90),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1580,(R Z7200 u52 52),Z1580,Z1580⟩,Z2700,Z4231⟩,⟨⟨(R u76 Z796 76),(R Z5639 u53 53),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1754,Z7416,Z1754,Z1754⟩,(R u126 Z3201 126),(R Z4539 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5080 u45 45) u84 84) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R u61 (R (R Z6563 u28 28) u52 52) 61),Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z7705,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3564⟩,⟨⟨(R u65 Z424 65),Z5262,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),Z6939,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u127 Z2443 127),Z3868⟩,⟨⟨Z653,Z5497,Z653,Z653⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7247,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2770 u125 125),(R Z4294 u90 90)⟩,⟨⟨(R u65 Z856 65),(R (R Z5721 u53 53) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1794,(R (R Z7481 u40 40) u52 52),Z1794,Z1794⟩,(R u127 (R u126 Z3291 126) 127),(R Z4679 u53 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23230 ok23230)
