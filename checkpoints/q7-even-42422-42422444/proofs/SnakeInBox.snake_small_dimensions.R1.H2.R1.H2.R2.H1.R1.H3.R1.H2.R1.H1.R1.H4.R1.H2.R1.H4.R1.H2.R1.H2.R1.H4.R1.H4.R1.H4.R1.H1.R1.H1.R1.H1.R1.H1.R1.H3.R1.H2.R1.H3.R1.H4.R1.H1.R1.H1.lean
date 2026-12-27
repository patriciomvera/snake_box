import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s36154 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864791188308672523) (lf 855760900383555596) (lf 57349)) (node (lf 1368103) (lf 136347495776296) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 119859653034048) (lf 48933703852101) (lf 48933703852101)) (node (lf 2007277) (lf 137999849668640) (lf 2007277) (lf 2007277))) (node (node (lf 13490004101) (lf 15033253899) (lf 7453250302382673575962) (lf 13490004101)) (node (lf 3288719403) (lf 1117015864433901612) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530389) (lf 14631469162) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244321) (lf 1130507971483648042) (lf 3244321) (lf 3244321))) (node (node (lf 1812127763) (lf 105563586117696) (lf 855775194034716710) (lf 1812127763)) (node (lf 105015777091751) (lf 139652607492148) (lf 105015777091751) (lf 105015777091751)) (node (lf 6778806339) (lf 1130485978969063432) (lf 6778806339) (lf 6778806339)) (node (lf 3178833) (lf 1103512763877933126) (lf 3178833) (lf 3178833))) (node (node (lf 103914386186381) (lf 139646432870440) (lf 909835981749305414) (lf 103914386186381)) (node (lf 175926222913568) (lf 1144014369366818870) (lf 175926222913568) (lf 175926222913568)) (node (lf 13503516619794991923246) (lf 1130494775867523092) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 94568470110252) (lf 7231871349203642138632) (lf 94568470110252) (lf 94568470110252)))) (node (node (node (lf 1597573) (lf 7114014731) (lf 738671708118220820) (lf 1597573)) (node (lf 1035927981531652230) (lf 981884785868062764) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 972888033719779464) (lf 1144037463540351040) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1148555359906676926) (lf 138003608223776) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 86321394720901) (lf 10469408808) (lf 107757508788256) (lf 86321394720901)) (node (lf 16040452267) (lf 123157516566580) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151174) (lf 125358956118102) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195179) (lf 1103490772168654896) (lf 3195179) (lf 3195179))) (node (node (lf 10537312403) (lf 136353670201464) (lf 972878685991010346) (lf 10537312403)) (node (lf 16711622839) (lf 119858981716022) (lf 16711622839) (lf 16711622839)) (node (lf 15369789637) (lf 1130507969201946632) (lf 15369789637) (lf 15369789637)) (node (lf 3424613) (lf 1130534362850115672) (lf 3424613) (lf 3424613))) (node (node (lf 6375596055) (lf 7114014760) (lf 6375596055) (lf 6375596055)) (node (lf 6644392003) (lf 1026930672914726970) (lf 6644392003) (lf 6644392003)) (node (lf 1666396739890462770) (lf 1130534358286712852) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 126454307012619) (lf 891813890416492552) (lf 126454307012619) (lf 126454307012619)))) (node (node (node (lf 1409392645) (lf 1026930675263766600) (lf 693636811356061718) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 8412580083304722071596) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 565261) (lf 1144030867007455304) (lf 565261) (lf 565261)) (node (lf 3260681) (lf 1103492970386636836) (lf 3260681) (lf 3260681))) (node (node (lf 1302673) (lf 14228357172) (lf 7010555471708161441828) (lf 1302673)) (node (lf 11215908654132547092496) (lf 123158187737140) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 122610245066955) (lf 125359359737956) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424565) (lf 134703731900490) (lf 3424565) (lf 3424565))) (node (node (lf 12282224791) (lf 136354475507832) (lf 891817192172601406) (lf 12282224791)) (node (lf 35738356244527) (lf 9371810780636921724982) (lf 35738356244527) (lf 35738356244527)) (node (lf 16577781959) (lf 1103464381473275916) (lf 16577781959) (lf 16577781959)) (node (lf 3309935) (lf 7010429355525432049672) (lf 3309935) (lf 3309935))) (node (node (lf 2886000675) (lf 1117002666804314152) (lf 2886000675) (lf 2886000675)) (node (lf 125908377215173) (lf 125358956118074) (lf 125908377215173) (lf 125908377215173)) (node (lf 9224480056518695862450) (lf 1130511268676403222) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 125351036780551) (lf 8781532959386884407304) (lf 125351036780551) (lf 125351036780551)))) (node (node (node (lf 1105927) (lf 15033524310) (lf 8191210135125922136086) (lf 1105927)) (node (lf 103915460059301) (lf 116559776137260) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714439) (lf 1026930673317609544) (lf 16040714439) (lf 16040714439)) (node (lf 3227925) (lf 1103489671985922086) (lf 3227925) (lf 3227925))) (node (node (lf 5435957261) (lf 1116992773615976502) (lf 8781623046772594769956) (lf 5435957261)) (node (lf 12282388643) (lf 125358553464884) (lf 12282388643) (lf 12282388643)) (node (lf 140202833862815) (lf 1117018066946818148) (lf 140202833862815) (lf 140202833862815)) (node (lf 3350935) (lf 1130525565012131902) (lf 3350935) (lf 3350935))) (node (node (lf 118759605059720) (lf 1035922479140667432) (lf 999917876880851032) (lf 118759605059720)) (node (lf 106115691372703) (lf 1144014369366655030) (lf 106115691372703) (lf 106115691372703)) (node (lf 58830516477995) (lf 1103492968776024076) (lf 58830516477995) (lf 58830516477995)) (node (lf 3219847) (lf 6272586614173472079880) (lf 3219847) (lf 3219847))) (node (node (lf 29140078370853) (lf 125358956118056) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 1144050653250650170) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712130791) (lf 1130496975293464602) (lf 16712130791) (lf 16712130791)) (node (lf 1116987274648551468) (lf 76971182915596) (lf 1116987274648551468) (lf 1116987274648551468))))) (node (node (node (node (lf 548869) (lf 123157517230134) (lf 7969885229540465754124) (lf 548869)) (node (lf 56628540153895) (lf 94561892728876) (lf 56628540153895) (lf 56628540153895)) (node (lf 12101460473106039095364) (lf 1116998268757917760) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2089087) (lf 16443179040) (lf 2089087) (lf 2089087))) (node (node (lf 106507) (lf 1035953265466703879) (lf 765702099425329184) (lf 106507)) (node (lf 3154468903) (lf 9150611975841031946284) (lf 3154468903) (lf 3154468903)) (node (lf 1098997070630109332) (lf 126458871316582) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3195173) (lf 1130514568553513002) (lf 3195173) (lf 3195173))) (node (node (lf 10134659219) (lf 109961632464968) (lf 882796791798988838) (lf 10134659219)) (node (lf 135802102669479) (lf 136354475212852) (lf 135802102669479) (lf 135802102669479)) (node (lf 15369789635) (lf 137997836353544) (lf 15369789635) (lf 15369789635)) (node (lf 3342673) (lf 1130522267282505802) (lf 3342673) (lf 3342673))) (node (node (lf 103364630364300) (lf 100061329932328) (lf 8191327255104513048646) (lf 103364630364300)) (node (lf 106115557171377) (lf 105558888153146) (lf 106115557171377) (lf 106115557171377)) (node (lf 17114718415) (lf 134702523645972) (lf 17114718415) (lf 17114718415)) (node (lf 10470121530) (lf 6494019600652427411464) (lf 10470121530) (lf 10470121530)))) (node (node (node (lf 1204363) (lf 116561117970439) (lf 747678907372978196) (lf 1204363)) (node (lf 26940786663433) (lf 900814488306401324) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175328513094792527882) (lf 1035933474525855808) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3227907) (lf 1130494776941264932) (lf 3227907) (lf 3227907))) (node (node (lf 702640716170477700) (lf 15033663528) (lf 1071975465952673824) (lf 702640716170477700)) (node (lf 8781505959783715651750) (lf 109955995090996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426882121) (lf 139652607492182) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326251) (lf 134701986218032) (lf 3326251) (lf 3326251))) (node (node (lf 14295474325) (lf 10469851222) (lf 972878686393663536) (lf 14295474325)) (node (lf 34638576050203) (lf 100062672142390) (lf 34638576050203) (lf 34638576050203)) (node (lf 1892455) (lf 1130512367248523272) (lf 1892455) (lf 1892455)) (node (lf 3408231) (lf 6051162634893771505672) (lf 3408231) (lf 3408231))) (node (node (lf 14966579355) (lf 105558888153128) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 14227783738) (lf 15235326147) (lf 15235326147)) (node (lf 2007251) (lf 1103472078725873686) (lf 2007251) (lf 2007251)) (node (lf 136349911965816) (lf 1071957875511640072) (lf 136349911965816) (lf 136349911965816)))) (node (node (node (lf 4630814725) (lf 1117002668079775816) (lf 6272631657866327261206) (lf 4630814725)) (node (lf 94569476931722) (lf 954873083708637228) (lf 94569476931722) (lf 94569476931722)) (node (lf 6376005711) (lf 109958277021768) (lf 6376005711) (lf 6376005711)) (node (lf 3195149) (lf 1103500666968145956) (lf 3195149) (lf 3195149))) (node (node (lf 1433739) (lf 126454307012660) (lf 7969786163542802956324) (lf 1433739)) (node (lf 106114751766673) (lf 1116998268757737524) (lf 106114751766673) (lf 106114751766673)) (node (lf 1126021967331868826) (lf 139653010899070) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3408183) (lf 134704671424600) (lf 3408183) (lf 3408183))) (node (node (lf 14563860629) (lf 136349911810154) (lf 1071961177267748926) (lf 14563860629)) (node (lf 69823350956087) (lf 9150485880549023481910) (lf 69823350956087) (lf 69823350956087)) (node (lf 9076870067985174806694) (lf 137998104789004) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391859) (lf 7969660047360073564168) (lf 3391859) (lf 3391859))) (node (node (lf 11476967587) (lf 125358553464872) (lf 11476967587) (lf 11476967587)) (node (lf 1026930679425286276) (lf 139652607492154) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2023543) (lf 134700241387542) (lf 2023543) (lf 2023543)) (node (lf 126452897726504) (lf 972852292208951304) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 581639) (lf 136348770959446) (lf 891795194960723990) (lf 581639)) (node (lf 130304007577765) (lf 1026915279752052780) (lf 130304007577765) (lf 130304007577765)) (node (lf 1513254010252492816) (lf 9371981927318366765128) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3211543) (lf 1103492970520854566) (lf 3211543) (lf 3211543))) (node (node (lf 3288604689) (lf 14228357178) (lf 7010555472807673069606) (lf 3288604689)) (node (lf 169328347856916) (lf 139652204838964) (lf 169328347856916) (lf 169328347856916)) (node (lf 1008928926708908190) (lf 136354475212906) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522881) (lf 1130512371275055172) (lf 3522881) (lf 3522881))) (node (node (lf 1270031589404983306) (lf 100059182432296) (lf 891817185193279550) (lf 1270031589404983306)) (node (lf 140200551833775) (lf 119858982109238) (lf 140200551833775) (lf 140200551833775)) (node (lf 13355938164155175485482) (lf 1103503963892465676) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3408255) (lf 882780298318970888) (lf 3408255) (lf 3408255))) (node (node (lf 29140078338053) (lf 139652607492136) (lf 29140078338053) (lf 29140078338053)) (node (lf 927851487757353094) (lf 8412616123096857378880) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16577781943) (lf 1130507970409906202) (lf 16577781943) (lf 16577781943)) (node (lf 100064618266676) (lf 738667310071709708) (lf 100064618266676) (lf 100064618266676))))) (node (node (node (node (lf 286739) (lf 105557411708939) (lf 8781623033578455236620) (lf 286739)) (node (lf 88859811084653856798556166) (lf 94563771777068) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514274869385) (lf 1035947773948379200) (lf 110514274869385) (lf 110514274869385)) (node (lf 1720444884563509310) (lf 134703462531104) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1155211) (lf 126450951569419) (lf 855775192826560544) (lf 1155211)) (node (lf 7449468967) (lf 1116987273641803820) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 1035953272848695396) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227943) (lf 1130522265135022122) (lf 3227943) (lf 3227943))) (node (node (lf 10403111059) (lf 1117002669220626504) (lf 972868784883367974) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 1144039658134208564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1035953273856082082) (lf 1130494775062216712) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178841) (lf 134704670638160) (lf 3178841) (lf 3178841))) (node (node (lf 2214846491) (lf 1144014369366392872) (lf 1071975465952673872) (lf 2214846491)) (node (lf 106115624272048) (lf 1035933474257109050) (lf 106115624272048) (lf 106115624272048)) (node (lf 16040960177) (lf 1103490770289606676) (lf 16040960177) (lf 16040960177)) (node (lf 14228357255) (lf 828759097586614280) (lf 14228357255) (lf 14228357255)))) (node (node (node (lf 1597587) (lf 1035933476472012864) (lf 882786896194338836) (lf 1597587)) (node (lf 1333091880732491784) (lf 1026915279751823404) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 981897982089117834) (lf 9372062987713613070400) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3318163) (lf 1130500274499485732) (lf 3318163) (lf 3318163))) (node (node (lf 253969) (lf 94568469397548) (lf 7305658340891777351716) (lf 253969)) (node (lf 35737416605737) (lf 125351036928052) (lf 35737416605737) (lf 35737416605737)) (node (lf 136904298930389) (lf 136354475212886) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522861) (lf 1103503966308384816) (lf 3522861) (lf 3522861))) (node (node (lf 1237015) (lf 125358956576868) (lf 7305793455477668479024) (lf 1237015)) (node (lf 1414164371814563866) (lf 954868686333149238) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 13208400242012121219142) (lf 137997836746760) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3359083) (lf 7231754255613330292744) (lf 3359083) (lf 3359083))) (node (node (lf 999903581552459926) (lf 105560230330408) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14161633475) (lf 126458065109050) (lf 14161633475) (lf 14161633475)) (node (lf 2023635) (lf 1103475377260806166) (lf 2023635) (lf 2023635)) (node (lf 105562176487464) (lf 7969849198544423469064) (lf 105562176487464) (lf 105562176487464)))) (node (node (node (lf 13221568645) (lf 15034122379) (lf 747680006884605974) (lf 13221568645)) (node (lf 26941055131661) (lf 8412616112101741101100) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 1035947774485250120) (lf 7449731147) (lf 7449731147)) (node (lf 3162383) (lf 1103475378334548006) (lf 3162383) (lf 3162383))) (node (node (lf 1695879) (lf 900819991501799478) (lf 7305793448880598712356) (lf 1695879)) (node (lf 864788446912544912) (lf 119860189790260) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 69825364418639) (lf 126458467795046) (lf 69825364418639) (lf 69825364418639)) (node (lf 3359035) (lf 138004682702958) (lf 3359035) (lf 3359035))) (node (node (lf 12416360585) (lf 94561892663336) (lf 1071964475802632260) (lf 12416360585)) (node (lf 69823216705591) (lf 1026937275487649846) (lf 69823216705591) (lf 69823216705591)) (node (lf 2040039) (lf 1130496974353940492) (lf 2040039) (lf 2040039)) (node (lf 3375481) (lf 6051207670890045292552) (lf 3375481) (lf 3375481))) (node (node (lf 12013854883) (lf 139652204838952) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 136354475212858) (lf 1630279) (lf 1630279)) (node (lf 8121147447) (lf 1130525562327777302) (lf 8121147447) (lf 8121147447)) (node (lf 94567328596012) (lf 8781623031379431981064) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 1630343) (lf 126458467762187) (lf 972859988790345750) (lf 1630343)) (node (lf 130303739076749) (lf 1026940573351444524) (lf 130303739076749) (lf 130303739076749)) (node (lf 1522263958621798418) (lf 15034122326) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 3326231) (lf 1103500667102363686) (lf 3326231) (lf 3326231))) (node (node (lf 11879456909) (lf 10469851194) (lf 855785095410728998) (lf 11879456909)) (node (lf 30239992635415) (lf 126450683002932) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101313240) (lf 1144040757645885542) (lf 15101313240) (lf 15101313240)) (node (lf 3227975) (lf 1130525565414785092) (lf 3227975) (lf 3227975))) (node (node (lf 120407060603027) (lf 14227505192) (lf 8191327250706466537534) (lf 120407060603027)) (node (lf 1144019871287656606) (lf 1035951071812173878) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1957999) (lf 1103464382010146836) (lf 1957999) (lf 1957999)) (node (lf 10470121479) (lf 6493992579054663139336) (lf 10470121479) (lf 10470121479))) (node (node (lf 125905692565667) (lf 136354475212840) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177349128326) (lf 116561118150720) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 206716307161176) (lf 137999044706330) (lf 206716307161176) (lf 206716307161176)) (node (lf 14630158343) (lf 747674509326467084) (lf 14630158343) (lf 14630158343))))) (node (node (node (node (lf 1106053) (lf 15032860683) (lf 81369229426708) (lf 1106053)) (node (lf 127005875298467) (lf 1035922479140732972) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270277) (lf 1026943873228505152) (lf 14564270277) (lf 14564270277)) (node (lf 140203773386943) (lf 16844980256) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1155085) (lf 136347495776267) (lf 108863999754272) (lf 1155085)) (node (lf 12819243183) (lf 864791188308672564) (lf 12819243183) (lf 12819243183)) (node (lf 47834326425623) (lf 1144040763417411686) (lf 47834326425623) (lf 47834326425623)) (node (lf 3408169) (lf 134702523875376) (lf 3408169) (lf 3408169))) (node (node (lf 14161240211) (lf 15034122396) (lf 828759099868315690) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 139646433312820) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 195719848542244) (lf 1130500272620437512) (lf 195719848542244) (lf 195719848542244)) (node (lf 3318163) (lf 134706147213392) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 14630207528) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 116561654906938) (lf 5033730115) (lf 5033730115)) (node (lf 974947) (lf 137998642053140) (lf 974947) (lf 974947)) (node (lf 14631010443) (lf 792708306576998408) (lf 14631010443) (lf 14631010443)))) (node (node (node (lf 872488965) (lf 1144019866924613643) (lf 972858889278717972) (lf 872488965)) (node (lf 58827831894059) (lf 1144008871808286764) (lf 58827831894059) (lf 58827831894059)) (node (lf 5033730061) (lf 1026937276695609416) (lf 5033730061) (lf 5033730061)) (node (lf 3383707) (lf 1130507971080994852) (lf 3383707) (lf 3383707))) (node (node (lf 647199) (lf 1026915283510263852) (lf 7010528450110397169700) (lf 647199)) (node (lf 91880723694654925561987088) (lf 900825483422728244) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101272265) (lf 126450951569494) (lf 15101272265) (lf 15101272265)) (node (lf 3260721) (lf 138001461477438) (lf 3260721) (lf 3260721))) (node (node (lf 10256777044239291965446) (lf 139652607737982) (lf 972874282441506864) (lf 10256777044239291965446)) (node (lf 12684992669) (lf 8412580088802280210486) (lf 12684992669) (lf 12684992669)) (node (lf 15504007367) (lf 1130525561388253192) (lf 15504007367) (lf 15504007367)) (node (lf 3539307) (lf 6051198663690790535176) (lf 3539307) (lf 3539307))) (node (node (lf 1297071879269629968) (lf 119860189790248) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 6778560579) (lf 14630436922) (lf 6778560579) (lf 6778560579)) (node (lf 2056371) (lf 138001058545686) (lf 2056371) (lf 2056371)) (node (lf 9060401192) (lf 7453367386077380771848) (lf 9060401192) (lf 9060401192)))) (node (node (node (lf 11074183301) (lf 136353669906443) (lf 7305703369191469744150) (lf 11074183301)) (node (lf 1351104630041640972) (lf 116559775973420) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13893198023) (lf 1026943873765376072) (lf 13893198023) (lf 13893198023)) (node (lf 3293455) (lf 134702523793446) (lf 3293455) (lf 3293455))) (node (node (lf 7600842271574581133446) (lf 123157517402166) (lf 7969885242734605287460) (lf 7600842271574581133446)) (node (lf 3557187619) (lf 1144024264971190324) (lf 3557187619) (lf 3557187619)) (node (lf 123710025195727) (lf 139652607492202) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522875) (lf 134702925742142) (lf 3522875) (lf 3522875))) (node (node (lf 101165137297544) (lf 94563771711528) (lf 1071965575314260038) (lf 101165137297544)) (node (lf 96114251527134608856825886) (lf 119858981945398) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 2040009) (lf 1130507969470382092) (lf 2040009) (lf 2040009)) (node (lf 3473785) (lf 7305586267904576503816) (lf 3473785) (lf 3473785))) (node (node (lf 8338730055520019054755) (lf 126450683002920) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151028807) (lf 126450951569466) (lf 56630151028807) (lf 56630151028807)) (node (lf 7986798679) (lf 1103472078994309146) (lf 7986798679) (lf 7986798679)) (node (lf 123156845395979) (lf 675616915288408076) (lf 123156845395979) (lf 123156845395979)))) (node (node (node (lf 9740205138888510980100) (lf 139652607565950) (lf 6272640667264605274138) (lf 9740205138888510980100)) (node (lf 8707709976289488486540) (lf 1144034163663290412) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569923) (lf 139652204838998) (lf 14698569923) (lf 14698569923)) (node (lf 3293467) (lf 1130534359494672422) (lf 3293467) (lf 3293467))) (node (node (lf 1543675923) (lf 105563585953856) (lf 101166210482214) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 125358956118068) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843416) (lf 1130480481410842632) (lf 1843416) (lf 1843416)) (node (lf 3457353) (lf 134703462613062) (lf 3457353) (lf 3457353))) (node (node (lf 981870491076804746) (lf 125351036878888) (lf 7969885260326791331908) (lf 981870491076804746)) (node (lf 1581121) (lf 8486529194683838267446) (lf 1581121) (lf 1581121)) (node (lf 69826438324303) (lf 137998641659924) (lf 69826438324303) (lf 69826438324303)) (node (lf 9060401163) (lf 738665111048454152) (lf 9060401163) (lf 9060401163))) (node (node (lf 1026915284114751620) (lf 1117018059967332392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 1035944475413495872) (lf 40136939708425) (lf 40136939708425)) (node (lf 2089211) (lf 1130534358689366042) (lf 2089211) (lf 2089211)) (node (lf 125353654517812) (lf 7969786150348663422988) (lf 125353654517812) (lf 125353654517812)))))) (node (node (node (node (node (lf 90117) (lf 900819990092513334) (lf 7969849200743446724620) (lf 90117)) (node (lf 30239321546787) (lf 139646433312808) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535120437257) (lf 123158187917376) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007229) (lf 134701583253536) (lf 2007229) (lf 2007229))) (node (node (lf 13490069641) (lf 136354475335800) (lf 765696604417376282) (lf 13490069641)) (node (lf 3288719399) (lf 1144037462198173740) (lf 3288719399) (lf 3288719399)) (node (lf 117112149942421) (lf 136354073313400) (lf 117112149942421) (lf 117112149942421)) (node (lf 3277089) (lf 1130511270018580522) (lf 3277089) (lf 3277089))) (node (node (lf 5570224147) (lf 1116998271174115392) (lf 7969849215037097885734) (lf 5570224147)) (node (lf 105015777091735) (lf 125359358771252) (lf 105015777091735) (lf 105015777091735)) (node (lf 6778806307) (lf 1103466580228128776) (lf 6778806307) (lf 6778806307)) (node (lf 3211601) (lf 1130534361642156102) (lf 3211601) (lf 3211601))) (node (node (lf 103914386137229) (lf 100059450884136) (lf 8191264204709729747014) (lf 103914386137229)) (node (lf 106115691421881) (lf 9372062982216054931510) (lf 106115691421881) (lf 106115691421881)) (node (lf 13503584176538449985582) (lf 1103475377126588436) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 10470121524) (lf 7305658325498614562824) (lf 10470121524) (lf 10470121524)))) (node (node (node (lf 1204359) (lf 136347495383051) (lf 6494001592850987663380) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1008906383632285740) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 8486529200181396406336) (lf 1663051) (lf 1663051)) (node (lf 3162371) (lf 134706147213344) (lf 3162371) (lf 3162371))) (node (node (lf 95118293082253) (lf 109961632350248) (lf 108857020432416) (lf 95118293082253)) (node (lf 12819226791) (lf 1026920777309929524) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151126) (lf 126458467762262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244331) (lf 1130512369932877872) (lf 3244331) (lf 3244331))) (node (node (lf 14295408787) (lf 139652205084798) (lf 7969849217236121141290) (lf 14295408787)) (node (lf 16711688377) (lf 123157516599350) (lf 16711688377) (lf 16711688377)) (node (lf 15906676933) (lf 1103489669972656136) (lf 15906676933) (lf 15906676933)) (node (lf 3457381) (lf 1103512765488545886) (lf 3457381) (lf 3457381))) (node (node (lf 6375858207) (lf 136347495383080) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 1035937872303685690) (lf 13356277955) (lf 13356277955)) (node (lf 2023669) (lf 1130488178931875862) (lf 2023669) (lf 2023669)) (node (lf 10469851143) (lf 101164197216264) (lf 10469851143) (lf 10469851143)))) (node (node (node (lf 2483134469) (lf 1035937874518523976) (lf 891795194289324054) (lf 2483134469)) (node (lf 783720904639398026) (lf 8486367059599694495788) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 123158724788296) (lf 1695823) (lf 1695823)) (node (lf 3293449) (lf 1130514568150859812) (lf 3293449) (lf 3293449))) (node (node (lf 1433745) (lf 14631010356) (lf 7231916400593078714404) (lf 1433745)) (node (lf 106114751783085) (lf 1026926274868150324) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610245066907) (lf 126458871365734) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473717) (lf 138002266783818) (lf 3473717) (lf 3473717))) (node (node (lf 819742003734659206) (lf 139653010391166) (lf 909831590682116158) (lf 819742003734659206)) (node (lf 69823350956091) (lf 900819986804178998) (lf 69823350956091) (lf 69823350956091)) (node (lf 16577781927) (lf 1130485979237498892) (lf 16577781927) (lf 16577781927)) (node (lf 3342703) (lf 7231790284410349322248) (lf 3342703) (lf 3342703))) (node (node (lf 3422871587) (lf 1144024264971190312) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182341) (lf 126458467762234) (lf 125908377182341) (lf 125908377182341)) (node (lf 2040053) (lf 1103490770423824406) (lf 2040053) (lf 2040053)) (node (lf 125351036780555) (lf 891787498379329544) (lf 125351036780555) (lf 125351036780555)))) (node (node (node (lf 73735) (lf 126452897726550) (lf 7305793441184017317910) (lf 73735)) (node (lf 95119232770189) (lf 1117009267364134956) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 9150611991234194735176) (lf 16040845519) (lf 16040845519)) (node (lf 3277077) (lf 1130511269750145062) (lf 3277077) (lf 3277077))) (node (node (lf 2214731785) (lf 1144014371380248630) (lf 828755801064947750) (lf 2214731785)) (node (lf 12282388627) (lf 126458065109044) (lf 12282388627) (lf 12282388627)) (node (lf 140202699612367) (lf 1144039664711090276) (lf 140202699612367) (lf 140202699612367)) (node (lf 3375425) (lf 1103512763341062206) (lf 3375425) (lf 3375425))) (node (node (lf 118759605043336) (lf 94565113888808) (lf 7305793463174249873470) (lf 118759605043336)) (node (lf 140200686117047) (lf 123159933534262) (lf 140200686117047) (lf 140200686117047)) (node (lf 1630363545429098570) (lf 134699570298892) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3416479) (lf 6493947543058389352456) (lf 3416479) (lf 3416479))) (node (node (lf 55528357437477) (lf 126458467762216) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768226848774) (lf 954873085050814528) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16712130743) (lf 1130500273828397082) (lf 16712130743) (lf 16712130743)) (node (lf 1116987273641295883) (lf 6272631652368769122316) (lf 1116987273641295883) (lf 1116987273641295883))))) (node (node (node (node (lf 155659) (lf 1026920779659116598) (lf 999876089399083020) (lf 155659)) (node (lf 56628540137507) (lf 864785690750517292) (lf 56628540137507) (lf 56628540137507)) (node (lf 12101460469257547055112) (lf 1144019866924793920) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 69826438225983) (lf 16845832224) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 221195) (lf 1035953267681312868) (lf 891802890870751264) (lf 221195)) (node (lf 4228243499) (lf 9371972904725949218860) (lf 4228243499) (lf 4228243499)) (node (lf 9002984002601856041108) (lf 15034122346) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260709) (lf 134701583564842) (lf 3260709) (lf 3260709))) (node (node (lf 10403094675) (lf 119860190478408) (lf 7969876236634862157862) (lf 10403094675)) (node (lf 105015642841239) (lf 139653010145332) (lf 105015642841239) (lf 105015642841239)) (node (lf 15369789603) (lf 1103472077786349576) (lf 15369789603) (lf 15369789603)) (node (lf 3277139) (lf 1130525565817438282) (lf 3277139) (lf 3277139))) (node (node (lf 846763051944411276) (lf 119858981683240) (lf 999910174259544138) (lf 846763051944411276)) (node (lf 869299194305118384) (lf 119859652853818) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17114718383) (lf 1103486372243030036) (lf 17114718383) (lf 17114718383)) (node (lf 105563585773579) (lf 7010528434717234380808) (lf 105563585773579) (lf 105563585773579)))) (node (node (node (lf 1335435) (lf 105562176667712) (lf 7305703368091958116372) (lf 1335435)) (node (lf 26940786647049) (lf 116559775744044) (lf 26940786647049) (lf 26940786647049)) (node (lf 113263322349706) (lf 9371981922920320254016) (lf 113263322349706) (lf 113263322349706)) (node (lf 3252619) (lf 1103475378200330276) (lf 3252619) (lf 3252619))) (node (node (lf 774698310208405636) (lf 125354795368488) (lf 6272640672762163413028) (lf 774698310208405636)) (node (lf 1450033) (lf 14227554356) (lf 1450033) (lf 1450033)) (node (lf 189121973370952) (lf 125359358771286) (lf 189121973370952) (lf 189121973370952)) (node (lf 3375405) (lf 138000521101360) (lf 3375405) (lf 3375405))) (node (node (lf 14295408773) (lf 136349911810134) (lf 7305766433879904206896) (lf 14295408773)) (node (lf 32439015923739) (lf 1116992771199549494) (lf 32439015923739) (lf 32439015923739)) (node (lf 61029808365639) (lf 1103492968507588616) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424615) (lf 6272523563778688778248) (lf 3424615) (lf 3424615))) (node (node (lf 12819095703) (lf 119859652853800) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 14631469114) (lf 13624729795) (lf 13624729795)) (node (lf 2007219) (lf 1130493676490096662) (lf 2007219) (lf 2007219)) (node (lf 139648446742539) (lf 7231979435594699227144) (lf 139648446742539) (lf 139648446742539)))) (node (node (node (lf 9463472261) (lf 1144024265575612488) (lf 738672807629848598) (lf 9463472261)) (node (lf 95668988559498) (lf 900814489246040108) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449747535) (lf 1117002666804428872) (lf 7449747535) (lf 7449747535)) (node (lf 3244301) (lf 1103503965503078436) (lf 3244301) (lf 3244301))) (node (node (lf 1695883) (lf 10469851188) (lf 891813892295540772) (lf 1695883)) (node (lf 12953460909) (lf 1144019866924613684) (lf 12953460909) (lf 12953460909)) (node (lf 1126021967331803290) (lf 1035953273251348580) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3424567) (lf 134705074077790) (lf 3424567) (lf 3424567))) (node (node (lf 12416376969) (lf 139648446742634) (lf 891820490707484740) (lf 12416376969)) (node (lf 69823350956079) (lf 9371846809433940754486) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892581) (lf 1103472078054785036) (lf 1892581) (lf 1892581)) (node (lf 3424627) (lf 8191020976244990836744) (lf 3424627) (lf 3424627))) (node (node (lf 12013838499) (lf 126458065109032) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 125359358771258) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523817079) (lf 137998776270870) (lf 8523817079) (lf 8523817079)) (node (lf 126450682626059) (lf 999873890375827464) (lf 126450682626059) (lf 126450682626059)))) (node (node (node (lf 1122439) (lf 139647037456470) (lf 7969885235038023893014) (lf 1122439)) (node (lf 103915728511117) (lf 1116987273641639980) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 1117002666804592712) (lf 1728595) (lf 1728595)) (node (lf 3227927) (lf 1130514568285077542) (lf 3227927) (lf 3227927))) (node (node (lf 5436088337) (lf 14631010362) (lf 7305703377987562766374) (lf 5436088337)) (node (lf 1387137825643986964) (lf 14630436916) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1144037465621479582) (lf 1144050659827368056) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3547567) (lf 1103492972534120516) (lf 3547567) (lf 3547567))) (node (node (lf 1270046982769172490) (lf 3892740136) (lf 7969885257028256448574) (lf 1270046982769172490)) (node (lf 140200551833759) (lf 1117012566570106934) (lf 140200551833759) (lf 140200551833759)) (node (lf 1941733) (lf 1130525561656688652) (lf 1941733) (lf 1941733)) (node (lf 3441023) (lf 891787497707929608) (lf 3441023) (lf 3441023))) (node (node (lf 55528894341157) (lf 125359358771240) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 8486403099391829803072) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2039929) (lf 1130511268944838682) (lf 2039929) (lf 2039929)) (node (lf 105562176487476) (lf 7969732107153134878732) (lf 105562176487476) (lf 105562176487476))))) (node (node (node (node (lf 548883) (lf 109960223064122) (lf 7305586274501646270484) (lf 548883)) (node (lf 88859811120682653817520134) (lf 119858310578220) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270279) (lf 119859653197888) (lf 14564270279) (lf 14564270279)) (node (lf 140204310388959) (lf 138001997414432) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1269899) (lf 1117019159478976523) (lf 891803990382395424) (lf 1269899)) (node (lf 7449600047) (lf 1144008871808679980) (lf 7449600047) (lf 7449600047)) (node (lf 52232775720983) (lf 1117018066141511780) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260711) (lf 1130525563669954602) (lf 3260711) (lf 3260711))) (node (node (lf 12013723795) (lf 1144024266984898632) (lf 999890383050244134) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 126450951569460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876069) (lf 1103475376321282056) (lf 1876069) (lf 1876069)) (node (lf 3277145) (lf 138003205521488) (lf 3277145) (lf 3277145))) (node (node (lf 2214846487) (lf 105557411708968) (lf 2214846487) (lf 2214846487)) (node (lf 106115490054320) (lf 105560230330426) (lf 106115490054320) (lf 106115490054320)) (node (lf 1958065) (lf 1103492969312894996) (lf 1958065) (lf 1958065)) (node (lf 14228357131) (lf 7010555456314998652936) (lf 14228357131) (lf 14228357131)))) (node (node (node (lf 1597603) (lf 105560230330375) (lf 891794095449096212) (lf 1597603)) (node (lf 1400875) (lf 1035922479140782124) (lf 1400875) (lf 1400875)) (node (lf 5436432453) (lf 116561655021640) (lf 5436432453) (lf 5436432453)) (node (lf 3350935) (lf 134702523777060) (lf 3350935) (lf 3350935))) (node (node (lf 385041) (lf 116559776546860) (lf 747687703466000420) (lf 385041)) (node (lf 26941055115281) (lf 126450682773556) (lf 26941055115281) (lf 26941055115281)) (node (lf 15101272277) (lf 139653010145366) (lf 15101272277) (lf 15101272277)) (node (lf 3178801) (lf 1130525564072607792) (lf 3178801) (lf 3178801))) (node (node (lf 47832447049751) (lf 126458468204646) (lf 882802289357127728) (lf 47832447049751)) (node (lf 1414162721943142426) (lf 864791189785149494) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 13208400242012121219110) (lf 1103500665089097736) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391851) (lf 630578719991365640) (lf 3391851) (lf 3391851))) (node (node (lf 1297071879269629968) (lf 1144019866924613672) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 15235375299) (lf 14227947578) (lf 15235375299) (lf 15235375299)) (node (lf 2023603) (lf 1130496975025029142) (lf 2023603) (lf 2023603)) (node (lf 109960223064104) (lf 8191210127429340741640) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 10000375941) (lf 125358553751652) (lf 8191102048734865047574) (lf 10000375941)) (node (lf 24741897609229) (lf 8486403088396713525292) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 119860190068808) (lf 6375989319) (lf 6375989319)) (node (lf 3211535) (lf 1130496976098770982) (lf 3211535) (lf 3211535))) (node (node (lf 1433759) (lf 116560447635510) (lf 882795692287361060) (lf 1433759)) (node (lf 1466419) (lf 123158724673588) (lf 1466419) (lf 1466419)) (node (lf 1576312102153994270) (lf 1117019166055792742) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3391803) (lf 1130511271360757822) (lf 3391803) (lf 3391803))) (node (node (lf 14563844233) (lf 864785690750451752) (lf 108863999836230) (lf 14563844233)) (node (lf 69823216705583) (lf 1035944474742407222) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892553) (lf 1130500272888872972) (lf 1892553) (lf 1892553)) (node (lf 3408249) (lf 6124994647185017716744) (lf 3408249) (lf 3408249))) (node (node (lf 15235080355) (lf 14630436904) (lf 15235080355) (lf 15235080355)) (node (lf 47833655337027) (lf 139653010145338) (lf 47833655337027) (lf 47833655337027)) (node (lf 8523800679) (lf 1103512760656707606) (lf 8523800679) (lf 8523800679)) (node (lf 900814492534374444) (lf 7231799293808627335180) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 1122313) (lf 14630600715) (lf 765696601867157530) (lf 1122313)) (node (lf 6936768500368374268044) (lf 1035947772606201900) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698586323) (lf 125358553464918) (lf 14698586323) (lf 14698586323)) (node (lf 3162395) (lf 1103503965637296166) (lf 3162395) (lf 3162395))) (node (node (lf 11879456905) (lf 136349911810106) (lf 882806693175001126) (lf 11879456905)) (node (lf 34638307581975) (lf 136347495612468) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101313240) (lf 9372063008604333998182) (lf 15101313240) (lf 15101313240)) (node (lf 3260743) (lf 1103512763743715396) (lf 3260743) (lf 3260743))) (node (node (lf 711654513434574986) (lf 5771788328) (lf 8781623061066245931070) (lf 711654513434574986)) (node (lf 1144019871287591070) (lf 123157516992566) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69826438324327) (lf 1130485979774369812) (lf 69826438324327) (lf 69826438324327)) (node (lf 9060024331) (lf 828752500516749320) (lf 9060024331) (lf 9060024331))) (node (node (lf 125905692565637) (lf 139653010145320) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 119860996079680) (lf 1646665) (lf 1646665)) (node (lf 25233924184) (lf 1103500666297057306) (lf 25233924184) (lf 25233924184)) (node (lf 14630871092) (lf 828755799320117260) (lf 14630871092) (lf 14630871092))))) (node (node (node (node (lf 1138821) (lf 125351036928011) (lf 6125057704176870785044) (lf 1138821)) (node (lf 819750800901554310) (lf 1116987273641361452) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502109321) (lf 1035951072483262528) (lf 119310502109321) (lf 119310502109321)) (node (lf 1148555360443678942) (lf 134704670638112) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3020038157) (lf 139647037456490) (lf 118759604551712) (lf 3020038157)) (node (lf 16040468655) (lf 116560446799924) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 136353669906538) (lf 52232641372183) (lf 52232641372183)) (node (lf 3457321) (lf 138001058758704) (lf 3457321) (lf 3457321))) (node (node (lf 7748434236364146507923) (lf 125358553923684) (lf 7305703380186586021930) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 1144050653250650164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1603336999258325028) (lf 134702523547656) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3514795) (lf 138004682096720) (lf 3514795) (lf 3514795))) (node (node (lf 4228112411) (lf 15032860712) (lf 4228112411) (lf 4228112411)) (node (lf 5570601027) (lf 109956934729786) (lf 5570601027) (lf 5570601027)) (node (lf 974899) (lf 1103500665894404116) (lf 974899) (lf 974899)) (node (lf 15033663623) (lf 7969786148149640167432) (lf 15033663623) (lf 15033663623)))) (node (node (node (lf 1409359877) (lf 116561655423048) (lf 8781623037976501747732) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 954868685662060588) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 614413) (lf 1035944475950366792) (lf 614413) (lf 614413)) (node (lf 3178761) (lf 1103489671851704356) (lf 3178761) (lf 3178761))) (node (node (lf 81605370723245044590002182) (lf 1116987276057837612) (lf 7453250307880231714852) (lf 81605370723245044590002182)) (node (lf 11215841098488869093392) (lf 116561117970484) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711950553) (lf 1144040757645852758) (lf 16711950553) (lf 16711950553)) (node (lf 3309873) (lf 134703329247300) (lf 3309873) (lf 3309873))) (node (node (lf 84023517546408279781031942) (lf 125359359230052) (lf 999895880608383024) (lf 84023517546408279781031942)) (node (lf 105565801250972) (lf 8486367065097252634678) (lf 105565801250972) (lf 105565801250972)) (node (lf 15504007335) (lf 1103512759717183496) (lf 15504007335) (lf 15504007335)) (node (lf 3162479) (lf 6124985639985762959368) (lf 3162479) (lf 3162479))) (node (node (lf 1335331) (lf 123158724673576) (lf 1335331) (lf 1335331)) (node (lf 6778593349) (lf 15033090106) (lf 6778593349) (lf 6778593349)) (node (lf 1859795) (lf 1103486372377247766) (lf 1859795) (lf 1859795)) (node (lf 14630871080) (lf 882780299124572168) (lf 14630871080) (lf 14630871080)))) (node (node (node (lf 13221666949) (lf 14630838358) (lf 792716003158392854) (lf 13221666949)) (node (lf 1351106279510409228) (lf 119860995915820) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972619) (lf 1035951073020133448) (lf 14966972619) (lf 14966972619)) (node (lf 3326223) (lf 138001058676774) (lf 3326223) (lf 3326223))) (node (node (lf 1187857) (lf 1026920781068402742) (lf 7969903257133114802212) (lf 1187857)) (node (lf 3557187603) (lf 14227783732) (lf 3557187603) (lf 3557187603)) (node (lf 140202833862875) (lf 1144050659424714872) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244351) (lf 138001460625470) (lf 3244351) (lf 3244351))) (node (node (lf 118757323341960) (lf 119858310512680) (lf 111063023091786) (lf 118757323341960)) (node (lf 96114251527134608588390430) (lf 123157516828726) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 136354878750920) (lf 1103489670241091596) (lf 136354878750920) (lf 136354878750920)) (node (lf 3506553) (lf 675614716265152520) (lf 3506553) (lf 3506553))) (node (node (lf 1351717) (lf 136347495612456) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 1144040757645852730) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986798647) (lf 1130493676758532122) (lf 7986798647) (lf 7986798647)) (node (lf 1026915279751708679) (lf 6051225687487578062860) (lf 1026915279751708679) (lf 1026915279751708679)))) (node (node (node (lf 79791760605864921497911300) (lf 125359359058020) (lf 828753601236353050) (lf 79791760605864921497911300)) (node (lf 8707709974640019669132) (lf 1026943871886327852) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698569875) (lf 15034171604) (lf 14698569875) (lf 14698569875)) (node (lf 3326235) (lf 1130500274902138922) (lf 3326235) (lf 3326235))) (node (node (lf 1812111379) (lf 123158188490816) (lf 972878685722574886) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 126458467762228) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1859683) (lf 1103463281693196296) (lf 1859683) (lf 1859683)) (node (lf 3490121) (lf 138001997496390) (lf 3490121) (lf 3490121))) (node (node (lf 981871590588432522) (lf 126450682724392) (lf 8191246189211708604484) (lf 981871590588432522)) (node (lf 35738356162593) (lf 1026920777712959542) (lf 35738356162593) (lf 35738356162593)) (node (lf 69826438324271) (lf 1103472078591655956) (lf 69826438324271) (lf 69826438324271)) (node (lf 15033491467) (lf 7969732104954111623176) (lf 15033491467) (lf 15033491467))) (node (node (lf 125355399856260) (lf 1144039658134208552) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852103) (lf 116561118314560) (lf 48933703852103) (lf 48933703852103)) (node (lf 2056411) (lf 134701180551200) (lf 2056411) (lf 2056411)) (node (lf 126452897726516) (lf 882806691430170636) (lf 126452897726516) (lf 126452897726516)))))) (node (node (node (node (node (lf 155653) (lf 100064618528822) (lf 7305793435686459179020) (lf 155653)) (node (lf 30239724216359) (lf 1144050653250650152) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166948361) (lf 1026926274868330560) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941693) (lf 138000118136864) (lf 1941693) (lf 1941693))) (node (node (lf 900799099506311300) (lf 136354475212811) (lf 828759098794573850) (lf 900799099506311300)) (node (lf 4228259887) (lf 8486529189186280128556) (lf 4228259887) (lf 4228259887)) (node (lf 119311307415701) (lf 139652608196734) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293473) (lf 1103490771766001706) (lf 3293473) (lf 3293473))) (node (node (lf 3422773267) (lf 1144019868938387520) (lf 8191210143922015158310) (lf 3422773267)) (node (lf 135802505339063) (lf 126458870415412) (lf 135802505339063) (lf 135802505339063)) (node (lf 7181492323) (lf 1130488177992351752) (lf 7181492323) (lf 7181492323)) (node (lf 3244369) (lf 134703731048522) (lf 3244369) (lf 3244369))) (node (node (lf 86321998758028) (lf 864791188308672552) (lf 972886377069412422) (lf 86321998758028)) (node (lf 106115691421873) (lf 900825483422728250) (lf 106115691421873) (lf 106115691421873)) (node (lf 13503584176538181550126) (lf 1130496974890811412) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 100066028249142) (lf 747672310303211528) (lf 100066028249142) (lf 100066028249142)))) (node (node (node (lf 1335431) (lf 900825487650652224) (lf 828753600833699860) (lf 1335431)) (node (lf 26940786663461) (lf 8412535047308448284716) (lf 26940786663461) (lf 26940786663461)) (node (lf 7181295691) (lf 1026926275271098432) (lf 7181295691) (lf 7181295691)) (node (lf 3187075) (lf 138004682096672) (lf 3187075) (lf 3187075))) (node (node (lf 95118293049477) (lf 14228357160) (lf 972886377069330464) (lf 95118293049477)) (node (lf 16040452263) (lf 1144014369366392884) (lf 16040452263) (lf 16040452263)) (node (lf 103367511405016791359471638) (lf 14630600790) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260715) (lf 1103492971191943216) (lf 3260715) (lf 3260715))) (node (node (lf 117108525670547) (lf 14631010390) (lf 891806190077001770) (lf 117108525670547)) (node (lf 136352328261814) (lf 1026920777309962294) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369543845) (lf 1130511267736879112) (lf 15369543845) (lf 15369543845)) (node (lf 3539301) (lf 1130534363252768862) (lf 3539301) (lf 3539301))) (node (node (lf 10671579287) (lf 139646432919592) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 1117002666804314170) (lf 13624713411) (lf 13624713411)) (node (lf 2056437) (lf 134700240994326) (lf 2056437) (lf 2056437)) (node (lf 10469851147) (lf 972878683709308936) (lf 10469851147) (lf 10469851147)))) (node (node (node (lf 2483200005) (lf 109960223342664) (lf 82468741054486) (lf 2483200005)) (node (lf 783720904639398026) (lf 864785693569187884) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 1026930672914841672) (lf 5436465227) (lf 5436465227)) (node (lf 3326217) (lf 134701180911652) (lf 3326217) (lf 3326217))) (node (node (lf 1695889) (lf 15033663540) (lf 7305703376888051138596) (lf 1695889)) (node (lf 11879702701) (lf 1035933474257109044) (lf 11879702701) (lf 11879702701)) (node (lf 122610245001371) (lf 15034171498) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522869) (lf 16443179088) (lf 3522869) (lf 3522869))) (node (node (lf 10134659209) (lf 1035953269090599012) (lf 972881985465417790) (lf 10134659209)) (node (lf 35738356211759) (lf 1008916279908171830) (lf 35738356211759) (lf 35738356211759)) (node (lf 15503777959) (lf 1130488178260787212) (lf 15503777959) (lf 15503777959)) (node (lf 3482023) (lf 7305577260705321746440) (lf 3482023) (lf 3482023))) (node (node (lf 6644097059) (lf 14227783720) (lf 6644097059) (lf 6644097059)) (node (lf 1026937276696404162) (lf 14630600762) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2007269) (lf 1130512368188047382) (lf 2007269) (lf 2007269)) (node (lf 125353654517800) (lf 7969885227341442498568) (lf 125353654517800) (lf 125353654517800)))) (node (node (node (lf 188423) (lf 126450683002891) (lf 7453367393773962166294) (lf 188423)) (node (lf 103915728511141) (lf 1144030865128407084) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071978770998051014) (lf 1035937872572366920) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3293461) (lf 1103490771497566246) (lf 3293461) (lf 3293461))) (node (node (lf 3288473609) (lf 105563585773626) (lf 7010528451209908797478) (lf 3288473609)) (node (lf 100067571941522) (lf 14227947572) (lf 100067571941522) (lf 100067571941522)) (node (lf 140202699612319) (lf 1117019166458445926) (lf 140202699612319) (lf 140202699612319)) (node (lf 3408193) (lf 1130534361105285182) (lf 3408193) (lf 3408193))) (node (node (lf 1269787) (lf 1116987273641295912) (lf 882809985938522174) (lf 1269787)) (node (lf 140200686117039) (lf 1026940574022533174) (lf 140200686117039) (lf 140200686117039)) (node (lf 1630363545429098538) (lf 137998105182220) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359103) (lf 7231817306008113594376) (lf 3359103) (lf 3359103))) (node (node (lf 29139809902597) (lf 14630600744) (lf 29139809902597) (lf 29139809902597)) (node (lf 98531217821735768159698950) (lf 900825484362317888) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17114783975) (lf 134702523695130) (lf 17114783975) (lf 17114783975)) (node (lf 1116987274916986924) (lf 7010501415318493364236) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 286731) (lf 1035927978913873974) (lf 1071933684510752780) (lf 286731)) (node (lf 56628540203047) (lf 900814488306352172) (lf 56628540203047) (lf 56628540203047)) (node (lf 119310502125765) (lf 123159933616192) (lf 119310502125765) (lf 119310502125765)) (node (lf 1720444884563640414) (lf 134702925594656) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 352267) (lf 1035953265466703883) (lf 90165322481696) (lf 352267)) (node (lf 7449468971) (lf 9150620983040286703660) (lf 7449468971) (lf 7449468971)) (node (lf 1098995421161226388) (lf 136354475966584) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3309861) (lf 138000118448170) (lf 3309861) (lf 3309861))) (node (node (lf 12013707411) (lf 123158725361736) (lf 891803991053746214) (lf 12013707411)) (node (lf 105015642742935) (lf 1035953265466703924) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504007363) (lf 1130493675550572552) (lf 15504007363) (lf 15504007363)) (node (lf 3359063) (lf 1103512764146368586) (lf 3359063) (lf 3359063))) (node (node (lf 103364630315148) (lf 1026920777309929512) (lf 8781623067663315697738) (lf 103364630315148)) (node (lf 106115624304824) (lf 123158187737146) (lf 106115624304824) (lf 106115624304824)) (node (lf 140203773452495) (lf 1130507970007253012) (lf 140203773452495) (lf 140203773452495)) (node (lf 109961632899144) (lf 7231889363602151653384) (lf 109961632899144) (lf 109961632899144)))) (node (node (node (lf 1597579) (lf 123158187737099) (lf 972878684514615316) (lf 1597579)) (node (lf 1333091880732508196) (lf 119858310627372) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 119860593516682) (lf 1116998268758081600) (lf 119860593516682) (lf 119860593516682)) (node (lf 3260675) (lf 1130496975964553252) (lf 3260675) (lf 3260675))) (node (node (lf 774704907479523466) (lf 136349911810088) (lf 828753601907441700) (lf 774704907479523466)) (node (lf 35737416622125) (lf 14630207540) (lf 35737416622125) (lf 35737416622125)) (node (lf 1549304248486510664) (lf 126458870415446) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3391789) (lf 1103500667773452336) (lf 3391789) (lf 3391789))) (node (node (lf 117108525670533) (lf 139648446742614) (lf 7969849220534656024624) (lf 117108525670533)) (node (lf 1414164371814629418) (lf 1144014369366425654) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 61029808365607) (lf 1130514566271811592) (lf 61029808365607) (lf 61029808365607)) (node (lf 3457383) (lf 6493884492663606050824) (lf 3457383) (lf 3457383))) (node (node (lf 14966579351) (lf 1026926274868150312) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 15034122298) (lf 14161600707) (lf 14161600707)) (node (lf 2056439) (lf 1103473178237517846) (lf 2056439) (lf 2056439)) (node (lf 9328558120) (lf 7305766411889671651336) (lf 9328558120) (lf 9328558120)))) (node (node (node (lf 10000343173) (lf 14228185174) (lf 828753600967917590) (lf 10000343173)) (node (lf 1417261) (lf 981894681472860204) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 1144024264971305032) (lf 5302214727) (lf 5302214727)) (node (lf 3260685) (lf 1130525563267301412) (lf 3260685) (lf 3260685))) (node (node (lf 1302663) (lf 136349911810100) (lf 101166076264484) (lf 1302663)) (node (lf 11879686289) (lf 116561654906932) (lf 11879686289) (lf 11879686289)) (node (lf 1126020317460381850) (lf 125358956167268) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3473719) (lf 138003608961118) (lf 3473719) (lf 3473719))) (node (node (lf 14563860617) (lf 1144050655263965304) (lf 909834889216999492) (lf 14563860617)) (node (lf 69823350956063) (lf 119860995997750) (lf 69823350956063) (lf 69823350956063)) (node (lf 16711999717) (lf 1103473177566429196) (lf 16711999717) (lf 16711999717)) (node (lf 3506547) (lf 8781316786604770230280) (lf 3506547) (lf 3506547))) (node (node (lf 15235063971) (lf 14227947560) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276495052932) (lf 126458870415418) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121147495) (lf 1103500666028621846) (lf 8121147495) (lf 8121147495)) (node (lf 136347495235595) (lf 1071931485487497224) (lf 136347495235595) (lf 136347495235595)))) (node (node (node (lf 1237127) (lf 15034171403) (lf 8191246163922941165590) (lf 1237127)) (node (lf 130304007577741) (lf 1144008871808516140) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151171) (lf 1144024264971468872) (lf 5839151171) (lf 5839151171)) (node (lf 3277079) (lf 134701315129382) (lf 3277079) (lf 3277079))) (node (node (lf 5436219409) (lf 15033663546) (lf 792724799251415078) (lf 5436219409)) (node (lf 169328347742228) (lf 15033090100) (lf 169328347742228) (lf 169328347742228)) (node (lf 1144037465621381278) (lf 1035953265735155812) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3162439) (lf 134703328395332) (lf 3162439) (lf 3162439))) (node (node (lf 10404224882845061103626) (lf 105557411659816) (lf 7969903271426765963326) (lf 10404224882845061103626)) (node (lf 864796144030826654) (lf 1144034164334379062) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1941677) (lf 1103512759985618956) (lf 1941677) (lf 1941677)) (node (lf 3473791) (lf 74772159660040) (lf 3473791) (lf 3473791))) (node (node (lf 55528894275589) (lf 126458870415400) (lf 55528894275589) (lf 55528894275589)) (node (lf 1035937878814244998) (lf 9150485886046581620800) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 206716307161176) (lf 1130512368456482842) (lf 206716307161176) (lf 206716307161176)) (node (lf 109960223064116) (lf 828753600296828940) (lf 109960223064116) (lf 109960223064116))))) (node (node (node (node (lf 548899) (lf 14630838330) (lf 675621313334919188) (lf 548899)) (node (lf 88859811120685952419553286) (lf 123156845461548) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119310502125705) (lf 1117012567241195584) (lf 119310502125705) (lf 119310502125705)) (node (lf 140204310388927) (lf 138002265882656) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1400971) (lf 1117019160754192486) (lf 91264834125856) (lf 1400971)) (node (lf 11879702699) (lf 9372062976718496792620) (lf 11879702699) (lf 11879702699)) (node (lf 48934106488855) (lf 1144039663905783908) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309863) (lf 1103512761998884906) (lf 3309863) (lf 3309863))) (node (node (lf 14161207443) (lf 14228357206) (lf 8191327237512327004198) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1144040757645852724) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 55531981545509) (lf 1130496974085505032) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162463) (lf 134705073340496) (lf 3162463) (lf 3162463))) (node (node (lf 4228128799) (lf 109955995090984) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 1116998268757737530) (lf 1597507) (lf 1597507)) (node (lf 1941681) (lf 1130514567077117972) (lf 1941681) (lf 1941681)) (node (lf 14228357259) (lf 7231916385199915925512) (lf 14228357259) (lf 14228357259)))) (node (node (node (lf 7158066364012550996100) (lf 1116998269764829248) (lf 7969885233938512265236) (lf 7158066364012550996100)) (node (lf 58827026571307) (lf 94565114003500) (lf 58827026571307) (lf 58827026571307)) (node (lf 663627) (lf 119860996145224) (lf 663627) (lf 663627)) (node (lf 3449251) (lf 138001058660388) (lf 3449251) (lf 3449251))) (node (node (lf 385035) (lf 119858311430188) (lf 7969741127546529169444) (lf 385035)) (node (lf 35737416605713) (lf 136347495383092) (lf 35737416605713) (lf 35737416605713)) (node (lf 14564368585) (lf 1035953265466703958) (lf 14564368585) (lf 14564368585)) (node (lf 3211569) (lf 1130534360165761072) (lf 3211569) (lf 3211569))) (node (node (lf 10256632915856606773254) (lf 14631010410) (lf 891809488611885104) (lf 10256632915856606773254)) (node (lf 12953559213) (lf 981890284097372214) (lf 12953559213) (lf 12953559213)) (node (lf 13208400238163494748198) (lf 1130522262853320712) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3441003) (lf 5534689829625983565832) (lf 3441003) (lf 3441003))) (node (node (lf 158331889238032) (lf 116561654906920) (lf 158331889238032) (lf 158331889238032)) (node (lf 8338874188302428700867) (lf 136353669906490) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056419) (lf 1130500273559961622) (lf 2056419) (lf 2056419)) (node (lf 14228185128) (lf 8781505937789120135176) (lf 14228185128) (lf 14228185128)))) (node (node (node (lf 11074117765) (lf 126458065379430) (lf 7305676347593705472022) (lf 11074117765)) (node (lf 26941055082509) (lf 9150485875051465343020) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 1117012567778066504) (lf 7449731143) (lf 7449731143)) (node (lf 3244303) (lf 1103478676869480486) (lf 3244303) (lf 3244303))) (node (node (lf 1695903) (lf 100066027814966) (lf 7969876235535350530084) (lf 1695903)) (node (lf 3691421747) (lf 1035937872303685684) (lf 3691421747) (lf 3691421747)) (node (lf 1576329145188204574) (lf 1144040763820064870) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3440955) (lf 1130512370872401982) (lf 3440955) (lf 3440955))) (node (node (lf 14564139157) (lf 900814488306286632) (lf 972886383511928902) (lf 14564139157)) (node (lf 69823216672799) (lf 116560447225910) (lf 69823216672799) (lf 69823216672799)) (node (lf 2040037) (lf 134702523580428) (lf 2040037) (lf 2040037)) (node (lf 3424633) (lf 6493929528659879837704) (lf 3424633) (lf 3424633))) (node (node (lf 12013887651) (lf 15033090088) (lf 12013887651) (lf 12013887651)) (node (lf 56629748359235) (lf 1035953265466703930) (lf 56629748359235) (lf 56629748359235)) (node (lf 8523800663) (lf 1130534358420930582) (lf 8523800663) (lf 8523800663)) (node (lf 119858311290924) (lf 7305586270103599759372) (lf 119858311290924) (lf 119858311290924)))) (node (node (node (lf 40134926016521) (lf 14630871146) (lf 6272631660065350516762) (lf 40134926016521)) (node (lf 8707709976289488486564) (lf 119858311020588) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916739) (lf 14227947606) (lf 14295916739) (lf 14295916739)) (node (lf 3195163) (lf 1130525563401519142) (lf 3195163) (lf 3195163))) (node (node (lf 96766755176584) (lf 139648446742586) (lf 891813892429758502) (lf 96766755176584)) (node (lf 11437260579116744491030) (lf 139646433148980) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843422) (lf 1144050653250650218) (lf 1843422) (lf 1843422)) (node (lf 3293511) (lf 1130534361507938372) (lf 3293511) (lf 3293511))) (node (node (lf 8043492070650799079562) (lf 14630158376) (lf 7453376426261984362564) (lf 8043492070650799079562)) (node (lf 9371810785588483047582) (lf 1117015865104990262) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 61030076833871) (lf 1130488178797658132) (lf 61030076833871) (lf 61030076833871)) (node (lf 100064618266635) (lf 7231862342004387381256) (lf 100064618266635) (lf 100064618266635))) (node (node (lf 94569074278532) (lf 1035953265466703912) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453701) (lf 123159530963008) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711884985) (lf 1130522264061280282) (lf 16711884985) (lf 16711884985)) (node (lf 15033491508) (lf 7969759128750899150860) (lf 15033491508) (lf 15033491508))))) (node (node (node (node (lf 1204357) (lf 126450682773515) (lf 6493992585651732906004) (lf 1204357)) (node (lf 1035923583015338118) (lf 1144008871808237612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490495625) (lf 123158188081216) (lf 13490495625) (lf 13490495625)) (node (lf 1148555360443678910) (lf 138003205521440) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3020005381) (lf 139646433312779) (lf 972881979022753824) (lf 3020005381)) (node (lf 11745452199) (lf 100061329932340) (lf 11745452199) (lf 11745452199)) (node (lf 65427317907479) (lf 1144050659022061688) (lf 65427317907479) (lf 65427317907479)) (node (lf 3522857) (lf 1130507971886301232) (lf 3522857) (lf 3522857))) (node (node (lf 1220629) (lf 126458065551462) (lf 7969786166841337839658) (lf 1220629)) (node (lf 12953526455) (lf 900819985864540214) (lf 12953526455) (lf 12953526455)) (node (lf 1603336999258325028) (lf 138001058430984) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375461) (lf 1103503968992739416) (lf 3375461) (lf 3375461))) (node (node (lf 6375596059) (lf 125351036928040) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 119860189790266) (lf 5033746499) (lf 5033746499)) (node (lf 811059) (lf 1130525562193559572) (lf 811059) (lf 811059)) (node (lf 15033663499) (lf 8781442887394336833544) (lf 15033663499) (lf 15033663499)))) (node (node (node (lf 2483101701) (lf 109960223178824) (lf 6272586621870053474326) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 981890283426283564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436383245) (lf 116561655185480) (lf 5436383245) (lf 5436383245)) (node (lf 3211529) (lf 1103490771363348516) (lf 3211529) (lf 3211529))) (node (node (lf 1187979) (lf 1144008873822109740) (lf 7969759141945038684196) (lf 1187979)) (node (lf 11215908654132681342992) (lf 105558888153140) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711885001) (lf 136347495776342) (lf 16711885001) (lf 16711885001)) (node (lf 3375413) (lf 134703463465030) (lf 3375413) (lf 3375413))) (node (node (lf 10671546515) (lf 126458870857830) (lf 8191327243009885143088) (lf 10671546515)) (node (lf 1564735) (lf 864791191127326774) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 1130534357481406472) (lf 16040911047) (lf 16040911047)) (node (lf 3244399) (lf 6493920521460625080328) (lf 3244399) (lf 3244399))) (node (node (lf 2617548835) (lf 1026930672914726952) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853827) (lf 139646433148986) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859763) (lf 1130507970141470742) (lf 1859763) (lf 1859763)) (node (lf 15033491496) (lf 7969876220142187741192) (lf 15033491496) (lf 15033491496)))) (node (node (node (lf 13221798021) (lf 15033491542) (lf 891813891356016662) (lf 13221798021)) (node (lf 97318390292645) (lf 123159530799148) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 123158724952136) (lf 16040714443) (lf 16040714443)) (node (lf 3178773) (lf 1103486373450989606) (lf 3178773) (lf 3178773))) (node (node (lf 1140957193) (lf 1035927980323160118) (lf 972867685371740196) (lf 1140957193)) (node (lf 3959873587) (lf 14631469108) (lf 3959873587) (lf 3959873587)) (node (lf 123710025195679) (lf 1035953273654001764) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277119) (lf 1103500668712976446) (lf 3277119) (lf 3277119))) (node (node (lf 118759605059732) (lf 123156845396008) (lf 118759604551760) (lf 118759605059732)) (node (lf 96114251522628260181950494) (lf 1026920777310191670) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 61030076801067) (lf 1103490769752735756) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539321) (lf 7969669054559328321544) (lf 3539321) (lf 3539321))) (node (node (lf 29139809902627) (lf 139646433148968) (lf 29139809902627) (lf 29139809902627)) (node (lf 56630687948871) (lf 136347495776314) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986667575) (lf 1103473178505953306) (lf 7986667575) (lf 7986667575)) (node (lf 1026915282369413164) (lf 6272586616372495335436) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 9740205152083120300038) (lf 126458870685798) (lf 6494019610548032061466) (lf 9740205152083120300038)) (node (lf 8707709976289488437388) (lf 1035951071141085228) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 981901281160872082) (lf 125358957035620) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3178785) (lf 134702523826218) (lf 3178785) (lf 3178785))) (node (node (lf 3422724115) (lf 1026926278626541632) (lf 999900283486847014) (lf 3422724115)) (node (lf 11437512784544503480342) (lf 14630600756) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6913040483) (lf 1130484879457419272) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 1103500669249847366) (lf 3195211) (lf 3195211))) (node (node (lf 86322065875085) (lf 7113965608) (lf 972885277557784644) (lf 86322065875085)) (node (lf 175926223028272) (lf 9371972910223507357750) (lf 175926223028272) (lf 175926223028272)) (node (lf 69826438291535) (lf 1130493676355878932) (lf 69826438291535) (lf 69826438291535)) (node (lf 10469310475) (lf 828753600028393480) (lf 10469310475) (lf 10469310475))) (node (node (lf 1026915284114751620) (lf 126450951569448) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 1117009268706312256) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056429) (lf 137999715434528) (lf 2056429) (lf 2056429)) (node (lf 126450682724363) (lf 909828289194442764) (lf 126450682724363) (lf 126450682724363)))))) (node (node (node (node (node (lf 286725) (lf 119858982379574) (lf 882782498147827724) (lf 286725)) (node (lf 56628003282983) (lf 819749693805723692) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933703852041) (lf 105560230510656) (lf 48933703852041) (lf 48933703852041)) (node (lf 137455329968316) (lf 138000520839200) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 1138699) (lf 139653010145291) (lf 972878684917268506) (lf 1138699)) (node (lf 7449485359) (lf 1026915280154820652) (lf 7449485359) (lf 7449485359)) (node (lf 1098997070630109380) (lf 125359359688804) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3326241) (lf 1130512369530224682) (lf 3326241) (lf 3326241))) (node (node (lf 5570256915) (lf 116561655595080) (lf 7305793449980110340134) (lf 5570256915)) (node (lf 101717107859607) (lf 15033253940) (lf 101717107859607) (lf 101717107859607)) (node (lf 6913024035) (lf 134699301470216) (lf 6913024035) (lf 6913024035)) (node (lf 3260753) (lf 138002265931850) (lf 3260753) (lf 3260753))) (node (node (lf 103364630364308) (lf 116560446799912) (lf 999907975236288582) (lf 103364630364308)) (node (lf 106115691389105) (lf 116561117970490) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114718439) (lf 1130500273425743892) (lf 17114718439) (lf 17114718439)) (node (lf 10469457931) (lf 7969741112153366380552) (lf 10469457931) (lf 10469457931)))) (node (node (node (lf 1597575) (lf 900825483422728203) (lf 7305658332095684329492) (lf 1597575)) (node (lf 22542605918217) (lf 9371765739143089799212) (lf 22542605918217) (lf 22542605918217)) (node (lf 7181262915) (lf 9371972915721065496640) (lf 7181262915) (lf 7181262915)) (node (lf 3195139) (lf 1103473179177041956) (lf 3195139) (lf 3195139))) (node (node (lf 6346382602072256233604) (lf 14631010344) (lf 999917870841004064) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 105557411708980) (lf 16040583343) (lf 16040583343)) (node (lf 1777753) (lf 136354072559702) (lf 1777753) (lf 1777753)) (node (lf 3309867) (lf 1130514568956166192) (lf 3309867) (lf 3309867))) (node (node (lf 10537312389) (lf 15033663574) (lf 855785096081817648) (lf 10537312389)) (node (lf 34638576115755) (lf 1035927976698921014) (lf 34638576115755) (lf 34638576115755)) (node (lf 9003074083391570215076) (lf 1103490769484300296) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359079) (lf 5534653800828964536328) (lf 3359079) (lf 3359079))) (node (node (lf 12819095707) (lf 116561117970472) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 1144024264971190330) (lf 14161584323) (lf 14161584323)) (node (lf 2007267) (lf 137998775877654) (lf 2007267) (lf 2007267)) (node (lf 10470121578) (lf 999900281473581064) (lf 10470121578) (lf 10470121578)))) (node (node (node (lf 4630683653) (lf 1117002667811340360) (lf 6125057705276382412822) (lf 4630683653)) (node (lf 95669055742090) (lf 9150449846254446313516) (lf 95669055742090) (lf 95669055742090)) (node (lf 5436465223) (lf 1035937872303800392) (lf 5436465223) (lf 5436465223)) (node (lf 3178765) (lf 137999715794980) (lf 3178765) (lf 3178765))) (node (node (lf 1302667) (lf 125354795368500) (lf 792723699739787300) (lf 1302667)) (node (lf 12953460911) (lf 105560230330420) (lf 12953460911) (lf 12953460911)) (node (lf 1126021967331868874) (lf 136354476015736) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3359031) (lf 16845832272) (lf 3359031) (lf 3359031))) (node (node (lf 12416376981) (lf 1144039660147687524) (lf 999903583229689918) (lf 12416376981)) (node (lf 35738356211743) (lf 8412616117599299239990) (lf 35738356211743) (lf 35738356211743)) (node (lf 131407143297191) (lf 134699569905676) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359091) (lf 666607517010395144) (lf 3359091) (lf 3359091))) (node (node (lf 11208532131) (lf 15034122280) (lf 11208532131) (lf 11208532131)) (node (lf 954873085387358340) (lf 136354072559674) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2007253) (lf 1130514567211335702) (lf 2007253) (lf 2007253)) (node (lf 126450682626055) (lf 8191246156226359771144) (lf 126450682626055) (lf 126450682626055)))) (node (node (node (lf 319495) (lf 136348502523990) (lf 882787995705966614) (lf 319495)) (node (lf 97318390243469) (lf 123156845740076) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465225) (lf 9150620998433449492552) (lf 5436465225) (lf 5436465225)) (node (lf 3162391) (lf 1130512369261789222) (lf 3162391) (lf 3162391))) (node (node (lf 5435957257) (lf 109961632350266) (lf 828759099599880230) (lf 5435957257)) (node (lf 169328347856932) (lf 136353669906484) (lf 169328347856932) (lf 169328347856932)) (node (lf 1144037465621479630) (lf 1144040764222718054) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3440961) (lf 1103490773510832196) (lf 3440961) (lf 3440961))) (node (node (lf 10404224882845061103626) (lf 1144008871808172072) (lf 7969876249829001691198) (lf 10404224882845061103626)) (node (lf 140200686117023) (lf 1035947773277290550) (lf 140200686117023) (lf 140200686117023)) (node (lf 1630361895557480490) (lf 1103500665357533196) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3383707) (lf 855758700152094728) (lf 3383707) (lf 3383707))) (node (node (lf 55528894308389) (lf 136354072559656) (lf 55528894308389) (lf 55528894308389)) (node (lf 127007486189767) (lf 1008916280579260480) (lf 127007486189767) (lf 127007486189767)) (node (lf 17114783927) (lf 138001058578458) (lf 17114783927) (lf 17114783927)) (node (lf 1144008872412823596) (lf 7305649320498383061004) (lf 1144008872412823596) (lf 1144008872412823596))))) (node (node (node (node (lf 548875) (lf 105562176487482) (lf 8191327223218675843084) (lf 548875)) (node (lf 88858040197222780681601030) (lf 116559775694892) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512069) (lf 1026940574693621824) (lf 13490512069) (lf 13490512069)) (node (lf 1720444884563640382) (lf 138001460477984) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 614411) (lf 1117018059967332363) (lf 101166210138144) (lf 614411)) (node (lf 4228243495) (lf 9371981911925203976236) (lf 4228243495) (lf 4228243495)) (node (lf 1098997070629994644) (lf 139653010849918) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3162407) (lf 1103500667370799146) (lf 3162407) (lf 3162407))) (node (node (lf 14161191059) (lf 1035937875927810120) (lf 7969885243834116915238) (lf 14161191059)) (node (lf 135802505322647) (lf 1117018059967332404) (lf 135802505322647) (lf 135802505322647)) (node (lf 15504007331) (lf 1103473177297993736) (lf 15504007331) (lf 15504007331)) (node (lf 3490135) (lf 1130534361910591562) (lf 3490135) (lf 3490135))) (node (node (lf 1302559) (lf 100062672109608) (lf 999917870841004112) (lf 1302559)) (node (lf 106115624304816) (lf 1026926274868150330) (lf 106115624304816) (lf 106115624304816)) (node (lf 1144045712428351662) (lf 1103489670777962516) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 14228357127) (lf 765686708812726280) (lf 14228357127) (lf 14228357127)))) (node (node (node (lf 1335443) (lf 1026926277217255488) (lf 7305793440084505690132) (lf 1335443)) (node (lf 1333088032240467976) (lf 123156845510700) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 119860392116362) (lf 1144019866924957760) (lf 119860392116362) (lf 119860392116362)) (node (lf 3285391) (lf 1103478676735262756) (lf 3285391) (lf 3285391))) (node (node (lf 774704907278172292) (lf 139648446742568) (lf 7231871364596804927524) (lf 774704907278172292)) (node (lf 35737416622121) (lf 15032860724) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709622493385) (lf 15033253974) (lf 123709622493385) (lf 123709622493385)) (node (lf 3457325) (lf 1130522265537675312) (lf 3457325) (lf 3457325))) (node (node (lf 954848892909928580) (lf 15034171548) (lf 8191210149419573297200) (lf 954848892909928580)) (node (lf 1414164371814629402) (lf 7379562420672666271798) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 61029808136231) (lf 134699301863432) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539303) (lf 7010393326728413020168) (lf 3539303) (lf 3539303))) (node (node (lf 14966841503) (lf 1035933474257109032) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 125358553464890) (lf 15235342531) (lf 15235342531)) (node (lf 2023651) (lf 1130494776001740822) (lf 2023651) (lf 2023651)) (node (lf 100064618266664) (lf 855758701360300040) (lf 100064618266664) (lf 100064618266664)))) (node (node (node (lf 11074084997) (lf 14631469195) (lf 7305658333195195957270) (lf 11074084997)) (node (lf 26941055131685) (lf 1008916279237083180) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 123159933681736) (lf 6375989323) (lf 6375989323)) (node (lf 3293453) (lf 1130534359360454692) (lf 3293453) (lf 3293453))) (node (node (lf 1433735) (lf 139648446742580) (lf 7969849213937586257956) (lf 1433735)) (node (lf 12953460881) (lf 109956934729780) (lf 12953460881) (lf 12953460881)) (node (lf 1826911) (lf 1144039664308437092) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 134706147819630) (lf 3522871) (lf 3522871))) (node (node (lf 14564139159) (lf 819749693805658152) (lf 107764488208452) (lf 14564139159)) (node (lf 34638576148527) (lf 123159530881078) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504023753) (lf 1130494775330652172) (lf 15504023753) (lf 15504023753)) (node (lf 3252619) (lf 675614713043927048) (lf 3252619) (lf 3252619))) (node (node (lf 11476983971) (lf 136353669906472) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276696404100) (lf 15033253946) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 8121147479) (lf 1103503964563554326) (lf 8121147479) (lf 8121147479)) (node (lf 136348770959400) (lf 8191327221019652587528) (lf 136348770959400) (lf 136348770959400)))) (node (node (node (lf 1368199) (lf 15034171531) (lf 909809593470238742) (lf 1368199)) (node (lf 103915460010125) (lf 123159933452332) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839151123) (lf 9372062992111659581512) (lf 5839151123) (lf 5839151123)) (node (lf 3293463) (lf 137999850012710) (lf 3293463) (lf 3293463))) (node (node (lf 9731940489) (lf 125354795368506) (lf 7969786164642314584102) (lf 9731940489)) (node (lf 1499191) (lf 125351037157428) (lf 1499191) (lf 1499191)) (node (lf 1144036915530023070) (lf 1144039658134257764) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3211591) (lf 1103500669115629636) (lf 3211591) (lf 3211591))) (node (node (lf 120407194837147) (lf 109955995041832) (lf 972881979022901310) (lf 120407194837147)) (node (lf 1144019871287656622) (lf 1026943872557416502) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15906676909) (lf 1130534357749841932) (lf 15906676909) (lf 15906676909)) (node (lf 3539327) (lf 6272631650169745866760) (lf 3539327) (lf 3539327))) (node (node (lf 88255274378863047984037892) (lf 15033253928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035941177416278150) (lf 9371846814931498893376) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 25233924214) (lf 1130514567479771162) (lf 25233924214) (lf 25233924214)) (node (lf 9060401204) (lf 7305658327697637818380) (lf 9060401204) (lf 9060401204))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630871098) (lf 891794094777696276) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 1026915279751774252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512009) (lf 1144034165005467712) (lf 13490512009) (lf 13490512009)) (node (lf 140204310257855) (lf 16442327072) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1663115) (lf 1144040757645852683) (lf 891809487940616224) (lf 1663115)) (node (lf 11879702695) (lf 100059450884148) (lf 11879702695) (lf 11879702695)) (node (lf 52232641470487) (lf 1117019165653139558) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326247) (lf 1130534359763107882) (lf 3326247) (lf 3326247))) (node (node (lf 12013756563) (lf 14631469212) (lf 8781623047872106397734) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 136347495776308) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 195719848542276) (lf 1103478674856214536) (lf 195719848542276) (lf 195719848542276)) (node (lf 3277151) (lf 138003608223824) (lf 3277151) (lf 3277151))) (node (node (lf 6375612447) (lf 14227554344) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 1144019866924613690) (lf 4765294659) (lf 4765294659)) (node (lf 15973843120) (lf 134700107169812) (lf 15973843120) (lf 15973843120)) (node (lf 14631010315) (lf 7305703361494888349704) (lf 14631010315) (lf 14631010315)))) (node (node (node (lf 1089541) (lf 1116998268757737483) (lf 8781541973183208931348) (lf 1089541)) (node (lf 58827831877675) (lf 1116987273641410604) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436432397) (lf 123159531028552) (lf 5436432397) (lf 5436432397)) (node (lf 3547567) (lf 1103486373316771876) (lf 3547567) (lf 3547567))) (node (node (lf 385055) (lf 123156846313516) (lf 6494019616045590200356) (lf 385055)) (node (lf 35737416572945) (lf 139646432919604) (lf 35737416572945) (lf 35737416572945)) (node (lf 16711885013) (lf 1117018059967332438) (lf 16711885013) (lf 16711885013)) (node (lf 3244337) (lf 134702926594110) (lf 3244337) (lf 3244337))) (node (node (lf 10256777031044682629126) (lf 136354072854648) (lf 7969885249331675054128) (lf 10256777031044682629126)) (node (lf 12953559197) (lf 1008911881861595190) (lf 12953559197) (lf 12953559197)) (node (lf 13208400242012120989734) (lf 1103503963624030216) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3457387) (lf 666607513789169672) (lf 3457387) (lf 3457387))) (node (node (lf 1297071879269629968) (lf 109956934729768) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1613893) (lf 139652204838970) (lf 1613893) (lf 1613893)) (node (lf 2056403) (lf 134702523662358) (lf 2056403) (lf 2056403)) (node (lf 14227406859) (lf 7305793433487435923464) (lf 14227406859) (lf 14227406859)))) (node (node (node (lf 13221601413) (lf 14227947531) (lf 828759098526138390) (lf 13221601413)) (node (lf 1351106279510458404) (lf 9371846803936382615596) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449862223) (lf 1144034165542338632) (lf 7449862223) (lf 7449862223)) (node (lf 3260687) (lf 1130500274633703462) (lf 3260687) (lf 3260687))) (node (node (lf 1695919) (lf 119858982518838) (lf 891802891542118436) (lf 1695919)) (node (lf 3959857203) (lf 1117002666804314164) (lf 3959857203) (lf 3959857203)) (node (lf 12913288357382309134366) (lf 136354072559722) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3473723) (lf 1130514569895690302) (lf 3473723) (lf 3473723))) (node (node (lf 14564139145) (lf 116559775629352) (lf 999907981276201030) (lf 14564139145)) (node (lf 96111964126363120197550110) (lf 1144030865799495734) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876169) (lf 138001058463756) (lf 1876169) (lf 1876169)) (node (lf 3449251) (lf 7231799291609604079624) (lf 3449251) (lf 3449251))) (node (node (lf 15235113123) (lf 125351037157416) (lf 15235113123) (lf 15235113123)) (node (lf 47834058006599) (lf 1144039658134208570) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523800631) (lf 137999044313114) (lf 8523800631) (lf 8523800631)) (node (lf 123156846141484) (lf 7453160222693544607756) (lf 123156846141484) (lf 123156846141484)))) (node (node (node (lf 9740061023700435124228) (lf 136354072559627) (lf 6493992588950267789338) (lf 9740061023700435124228)) (node (lf 8707655931444491223180) (lf 1117012565899018284) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916691) (lf 136353669906518) (lf 14295916691) (lf 14295916691)) (node (lf 3244315) (lf 1103512761730449446) (lf 3244315) (lf 3244315))) (node (node (lf 1204243) (lf 116561118724160) (lf 909828290939273254) (lf 1204243)) (node (lf 11437512784544503578662) (lf 15034171444) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101313240) (lf 1103458883646619656) (lf 15101313240) (lf 15101313240)) (node (lf 3342663) (lf 1130514570432561222) (lf 3342663) (lf 3342663))) (node (node (lf 981871590655615114) (lf 15032811560) (lf 891820483728162884) (lf 981871590655615114)) (node (lf 1144019320927797406) (lf 1144037462869262390) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 61030076833839) (lf 134700106776596) (lf 61030076833839) (lf 61030076833839)) (node (lf 14228185099) (lf 7305649318299359805448) (lf 14228185099) (lf 14228185099))) (node (node (lf 125355869642914) (lf 125351439925288) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166964805) (lf 1026937276158738496) (lf 48933166964805) (lf 48933166964805)) (node (lf 1121531563521802424) (lf 1130525562596212762) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 125351036878859) (lf 7305703363693911605260) (lf 125351036878859) (lf 125351036878859))))) (node (node (node (node (lf 1335429) (lf 7114014727) (lf 7305649324896429572116) (lf 1335429)) (node (lf 1035927981061849222) (lf 819749695953223724) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564270217) (lf 1117015865776078912) (lf 14564270217) (lf 14564270217)) (node (lf 1148555360443547838) (lf 134705073340448) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 9887652990688889487364) (lf 94568469332008) (lf 891820483057057824) (lf 9887652990688889487364)) (node (lf 12819226795) (lf 119858981683252) (lf 12819226795) (lf 12819226795)) (node (lf 65426780905495) (lf 15034171478) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162411) (lf 1103489672657010736) (lf 3162411) (lf 3162411))) (node (node (lf 151734014066692) (lf 14228357226) (lf 855785095679164458) (lf 151734014066692)) (node (lf 136902151184567) (lf 100061329965110) (lf 136902151184567) (lf 136902151184567)) (node (lf 195719848296484) (lf 1103486371437723656) (lf 195719848296484) (lf 195719848296484)) (node (lf 3391845) (lf 1103512765085892696) (lf 3391845) (lf 3391845))) (node (node (lf 4228112407) (lf 126450682773544) (lf 4228112407) (lf 4228112407)) (node (lf 5570650179) (lf 123158724673594) (lf 5570650179) (lf 5570650179)) (node (lf 679987) (lf 1103512760522489876) (lf 679987) (lf 679987)) (node (lf 125354795368459) (lf 882806691161735176) (lf 125354795368459) (lf 125354795368459)))) (node (node (node (lf 4630585349) (lf 123158725189704) (lf 7305604289999667413014) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 1008911881190506540) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 663565) (lf 1117009269243183176) (lf 663565) (lf 663565)) (node (lf 3227913) (lf 1130512369127571492) (lf 3227913) (lf 3227913))) (node (node (lf 1187975) (lf 105563585773620) (lf 828759099465662500) (lf 1187975)) (node (lf 11215908654132681310224) (lf 119859652853812) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1117015867454554312) (lf 1144050653250650198) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3391797) (lf 138001998348358) (lf 3391797) (lf 3391797))) (node (node (lf 12282159251) (lf 15033663594) (lf 8781623053369664536624) (lf 12282159251)) (node (lf 35738356244535) (lf 9150449851752004452406) (lf 35738356244535) (lf 35738356244535)) (node (lf 16040911015) (lf 1103463281961631756) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 828743704423596040) (lf 3285391) (lf 3285391))) (node (node (lf 2885984291) (lf 109958276907048) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 15034171450) (lf 125908377182403) (lf 125908377182403)) (node (lf 1728691) (lf 1103489670912180246) (lf 1728691) (lf 1728691)) (node (lf 15032713227) (lf 8191237149027105013768) (lf 15032713227) (lf 15032713227)))) (node (node (node (lf 7231862348606289805445) (lf 15033090059) (lf 999900282413105174) (lf 7231862348606289805445)) (node (lf 97318390292621) (lf 1026937274816561196) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 1117015866312949832) (lf 14966972615) (lf 14966972615)) (node (lf 3195157) (lf 1130507971215212582) (lf 3195157) (lf 3195157))) (node (node (lf 2214731789) (lf 100066027978806) (lf 8191327236412815376420) (lf 2214731789)) (node (lf 3691405347) (lf 15034122292) (lf 3691405347) (lf 3691405347)) (node (lf 140202833862863) (lf 125359358820452) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309887) (lf 1130522266477199422) (lf 3309887) (lf 3309887))) (node (node (lf 972878684649324680) (lf 1026915279751708712) (lf 122058139484240) (lf 972878684649324680)) (node (lf 106115691372719) (lf 1035927976699150390) (lf 106115691372719) (lf 106115691372719)) (node (lf 61030076604459) (lf 1130512367516958732) (lf 61030076604459) (lf 61030076604459)) (node (lf 3187075) (lf 8191029983444245594120) (lf 3187075) (lf 3187075))) (node (node (lf 55528894275619) (lf 15034171432) (lf 55528894275619) (lf 55528894275619)) (node (lf 98530627489893313900199942) (lf 139646433312826) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17114800375) (lf 1130494776270176282) (lf 17114800375) (lf 17114800375)) (node (lf 1035922479140667403) (lf 891789696731185164) (lf 1035922479140667403) (lf 1035922479140667403)))) (node (node (node (lf 9731907717) (lf 126458870415371) (lf 828755800259641370) (lf 9731907717)) (node (lf 1433647) (lf 123156845903916) (lf 1433647) (lf 1433647)) (node (lf 119311307530437) (lf 126458468663398) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211553) (lf 138001058709546) (lf 3211553) (lf 3211553))) (node (node (lf 5570207763) (lf 1035933477881299008) (lf 1071957877524906022) (lf 5570207763)) (node (lf 105015777091763) (lf 136354072559668) (lf 105015777091763) (lf 105015777091763)) (node (lf 7181475939) (lf 1103464381204840456) (lf 7181475939) (lf 7181475939)) (node (lf 3293515) (lf 1130525565549002822) (lf 3293515) (lf 3293515))) (node (node (lf 103914386186389) (lf 136347495333928) (lf 999906875724660804) (lf 103914386186389)) (node (lf 175926223028256) (lf 9371981917422762115126) (lf 175926223028256) (lf 175926223028256)) (node (lf 69826438291503) (lf 1103473178103300116) (lf 69826438291503) (lf 69826438291503)) (node (lf 10470121512) (lf 7010510420318724866056) (lf 10470121512) (lf 10470121512))) (node (node (lf 125355869642884) (lf 1144040757645852712) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166964745) (lf 1144030866470584384) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056381) (lf 134701314785312) (lf 2056381) (lf 2056381)) (node (lf 136347495333899) (lf 101164465651724) (lf 136347495333899) (lf 136347495333899)))))))
set_option maxRecDepth 524288 in
private def p36154 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31c931525b9ade0dc492c8e2501be0a64044925b1d2e498493180cd035e06ac0d38f251baa37e40808065242a48ac92480bb051239e410d82ef24cb04d4923d2470ccd498e1b89259053217e4931526186e2496414c85f924c2498e91a8372a4c335bc1b88e25005e490c6fc925b1d2e17fc2fe827b038e39e4144806701be48ac04481af03563c946ea92150202494a92fc7610ce9496e6b7837124b2389406f922b0532022412685f904ba092c727802f0086490c6fc809f0c8e1894339925b06e606ac6ea925d820205a292dc371246a49662ff85fd04f209f404a829f24ad487e1b885ff0bfa17e405e80c101860dcc164921f04f209f492bc1c90495487e1b880c10bf2030c1b982c91d6a0de453680c5017a09342ff85fb01de10b478d8e25072634f4787922b0602018c0478e79050608a490f52558ebe1bb2929c169017619d4928c7610ca50dc61b88ed0a49f17e41b980d906f2110c926c1b30176488433e52458bf648e604981768c7316e42d6806d00de0c5c31c43718bf248e41b88eb5070e0dcc920c0c105a10dc69168e9706e2093c72782511ade48e47129245248234f291fc1c1247d490603180e924560a040469241035e3c9490a924b8176492632892478c4a19f40da5241850217e41bb837306020de49208e78a48b015404885ff01de07d4053802f02a2061c921c1a7241148e61b8922d1d2e17fc2fc80c30192034c13f82a3053239e475a824f04a2393c6b78055014e48e41b783791c4a490469e81f502a200bc9048186a48308a4074922b03661a0c31786b9057d48e606180c9245a3a5c1b882991d6a093c72782511ade015405382a31cf2070413f80d305de0c0c6ea805503ea00bc9048df90332040491c923f02a234f291fc067045204d4107923d8cda48ee39f8692a47317fc0c35237826a01dc333921d8ebe18ea32fc7610cbd0dc691c8ed1070e3ad490e921b06e217e40fb8e4f044a39e491b830106ed48e690e85f906e648de90d837105460a6473c8eb5044a07dc727521d8bf61f5406081a7243948d61c38ed0a45b0254916523381d63c6a901c0f70202480a918c6310d291cce3b18732a45f1a5405d86310cb1489e2fd9226a45b0a7c12341f783ee007c0ff522b831e17ec0c881931bf237540499226a4530704107454f89de3c921b8c54f0c720dc2913c11102f5489615c922381761acc910c75f0ca1487e2fd80ed05721acc31286510176111422387e6a43b17fc2fd88b50312061c02980aaa42b17ec229844f0fcf3c0c8e38f0e8c7317e406680cf06ed0dc61b8854f14da17e419e863905460a6473c8eb50fce25948d089668fcf08a469e87e70aae021231cc54f0bf20dbc1bb81af034e485469e921b1da20e1c75a8229045639e431c8e4ea43717ec4ad52159da217fc0ab815109e6061c45b4a6d8bf21f8606080c306ed18e60e3821a86e3153c1b8463580d629b22a7c6350a9e17d476846358aae18e42fc8a951522153c19e8a550fc234f42a58a8d0a0a174c90a872b0c6a1dac3075215a42a14c290cc4cf09e91f863f087e714db17fc2fc92188c73153c25385f9067a484c31c85cf14d9486604281570182030c079921787260dca3f3c5fd0b6a169402780510a4d18e619e854f094e484c2fc855714ae2a4c3f385fd0bda1d4431c87270a962a3c2828531242a34f478d83f50b2e3bd40798051010948561fe8f1aa427172c307920ba33e17b22a7c54f0aaa482c548521180e20e8c1f6520f8042483601981f4a417153c2ab8f210bf2295454a854b151a174c282920b0ed618d4395853107f63c6a905c5f9152a0cf43075203a41237e22a7d2030a9d48262fd9207812605ea2a7c33d0a9d481622f84ee8a9f375479085f923422a4c9028a570a9e2a3c28285cd0bde1d4431c87270a62125453652058bf23c842548a6ca343172c8d0520386063b421b8c5f906de0c8c768436f86e2034c1b752018bf20a9c2c780d506e51b3e2c3861c8c6f18dc36751dd865e1b4431c87510bdd074e8ee86d083a307440e985c0a3ff177c8fec4b723f7170c19185f6a3f3172c30851d5a3aa1b428fbc75323eb1d8c35f51f38c6a1d542f651f18eaa18d4373837c894317641ed84a0a3df178c2e183210bed47b62f185c3063e17da8f5c1cd006947a631c86e2a3cf175c30851e58dc61b1e3b386c6a3c704a40c351e18d820dfc31a86e6a3bf1d948eec7670d79476e16a820905ed1d2e3a585a0a3b317e42ef861ca3af17d427c51d58ece1d42386c7670e19473e8e785c0a3a71d5c36051d1859e0b1c06c51cf805e00c428851cd866e181a121c29f0485472e2eb834905ed472600e8031078d471e04b8459075610c28e2c2bb23871a3c3af86b2a383030406284e8a37f117c0d684e8a37b17e48ddc3350c0d46e603883e8800300240028001088e0fec24a83df026e1bcc8dbc73f0cd914e629c85410b8146d606580d1006907360e581cd0b8146ce038845907d146c623180d88e2b1d7c38a51af8b86177c2fb51ad80d603cc04251ab80d6107404251a98dda13ae3af870089cf13ac06a84e6a34f0a8412351a58bde14648d1c7530e3f1d8c38f51a18bde183c8cfc751233b1d9c3b2519b8ba217c28ccc47508ee00d28cbc2dd067e0cb28cac1cf053a088a8c9cc0309522f9a5a2cb5b09522d12204c3db0811) (ReplayFast.packedGroup 6 0x4ccc8e5822504120b9c2a88b12a6a317ec66b534f8ba217ba9a6c5fb16d14d2e94886a2a6930c7418a53478eae1d529a2c65901754d0e6f492271b794d0618e838ca67f489c6f349e58bf6279299ec2d705d14cee1258e80952717e451a8a93068629125c0cb8117254ce66ef8de90b7216b46d1831b05e62e045945337870e379a5c0c5f917020cfc1a88c2e970317e45c0834316794cd6998832ea6674c74998c37d23d347a4368532fa4520d2415f532d85ae0b9a995ced708a23b92993c093264d4ca60d38376a64f0924123802f01a64822913c1a5244d4c8604985fb26414c9604985fb007200ec6ac8d8d2643042c0be8178a63b0b741a8832ea5631d9c3b291f8a42f37842af8dee83ff4c740ff82ab0bfe17e41539217054e07fc91682ab0bfe17ec2fc80d5031e069c0d581af0b1e49f41c992b10a8e0dbc17793211d7e3b344ad8453055e0adc6dc8de70936040497c53218bf628f294ec2810506394a92dc0651d263a1c94e81a124b54bee229844f25f5486e1158e28917b042c92141ff8556486c76882a7067a17fc990931f034e22f40c38129024e255c0a882ab1da20a9c2fc931f01aa163c0ff822b0a7e34420ffc2a70bf24c7c06a858f264a38a42a581fea64b0a9c2fc931f01aa4c8e29f858e917b15c445e521b867a17fc98e8571054e486c0a89321263e069c0c388bca63f17e498f48bd8bf222f48d088baa64317e4191832106dd486e98e82a70bf24c7c15385f901aa06ac0d7858f243608a46808d390a7a34a427a849b14cd4a562fc92950b1d4c7e1bb831d06e54c761558ed0a63738540c98dc6a5e70b5c97952dfa5be368c0c88da6a633063c7028191032637849138db28c5f18bc98a5317826a040407c8d74a62b019c32b8693017615f410b531381d23862988c23d260302ec92886a08d3f1d7c34f462b8bf63a248e38e868c4b019c14380bb0caa18ac34886510c4a1acc980526b812a0a7c123824b049a06ec93553018bf24c04914530f838214bc10b528ba51648a2986c74f0d214c2e09a8db2a61308941148d0ca60f1a04982c74f0c7d4b76033822925b94c0e2af8e6aa6030bbc1b78379057d4bfe315929ea5fb17ec228845525f739ac8e38e66a5f3019405d928d02754bbe07b810125dd4bde2fd85f9093613bc73a52f581da02ea979c2e703a60cba978c7670da14bbe9218ddea5db03541bb52eb8bf64ba604b842ca5cf03a40728d08a5cb0b9c971d1f70bdd4b8604880aaa5bf064c0cc8dd6a5bb00ec03b52db8d7e0b9a96cce6b0a5e3bda96bc7610c91488e91182baa5ab0bbc91452d38bf6377c6f7852f238e37b2968cefb25923c5a967c055014d4b363b086a0a5174a2c34852cb80ce4ad2964c45f255d47167358d2d256a03948e252c78bfe4b160a281868317012c026818aa58700e4318807b042218ec00a86250dda0f82940c45108aa3bda37ac6f70c6702ec319865a8c631a3c34a86250c6218ec37a9280a583195405d52bf8176194432a86250c5618ec3789281a50201ea95ec74f0de14aee34a87190de94ae603380691ccd4ade0dd824aa56b070410852b38bf610b2958c5ff0bf216e42d6831707260dba1f2c39d09360f92957c5fb0bf213ba956c02f04954aae033820f245206ec73d92a9853e092a953c5fb08a21154952cea7238e3a8a951c55f073a10a2913c093244d4a868e38efea53f19ac09a529d81ee04049218de0a53737b48e38deea5330404944529780ee001409a529588864a1a949d28d01754a2694480baa5231d3c335528f893636e2946c66b25171d3c32a52898c5e195a943c0bb0cb20af435dc6310d754a169418df70342368a941c199033a3742940c00907c149fe2af8dc6a4fb022c0468de0a4f715cc50c52798ebe199a93bc04b24eb154c0425273809602aa938c065007a038c937c07701764886910863aa4b7126c09d5235854601bc180821aa40717fc2fc80c1242d3b462fe859686e317fc2fe837124b602449018f2105463b4413a81cf04953b46790921f1da148ae1bc81b2a43f17e41c3830106dd3c869018e4f24b6487c2db85a51cf248ac1138d3d1da201ac0258085083a105c20f814b1e063c842438dd509f21254638522ba46a48ac712526d85de0de49345235a406393c73c81bd00ce496c048921f06e217e49368eb50532097c74b808d051248cc91a837706e60bbc1c3820f0d221d3c31c865501b2110c05d523586e2496c12f8e970512023403385f9035e3c9490a80bb0caa18ac348922905de48d2919d2331c4948d691a836e8c5f18bc3368134a4db480c7278e79037a496c0488371049a17fc2fe82ab04ea0a7c125802f248637e4045926d24d603a4712526d853e496c048824b004a487c221921501b206bc792526b8506019c2fc80bb244a19541bc862b06de1a44177820ea407496c1b8826304ce3a5c75a808d0502480c0c781af03563c946ea8e25242a019407480bb01d24922932c0910151487690e868ea4c7066409a52039c4a496c1b882671d6a48ac0749263054639e4033926b05de3b441818dd524064992935d263054639e403380d724b60dc41338eb501d248ac1318e97050202342fd85f906de0de40d9867d0c4a194405d92150a9d49a615c91c3041d499e3af868ea4c7496c1b882670bfe17e41bb837324c30c741c9525ba4b6)) (q (ReplayFast.packedGroup 6 0x35406380632642356404480bb089e4acc76b522b9d3a0bcc6da4e9ba44e063c6d58da724563a6a9bfc18f0182034c2ff85fd04f637f491582d0a6fb0a240e0808d0bf2195c34980bb042e14a42ba858f242a3c929bdc5f905324ca292bc1010332023419482f302ce0c9c9488676a4a3005c05d92510c4d38c67188e7b012a495a9b8c30326a14d969b28df88eab07243aa536f8c16164c727536586523a5a9b1c4311d4d4d5e0e482788def1b8437b46df84fe4d34729828d0dbd4d36048825f048d4d2e97e86df8b2639e233cc6df0e3219e298bc05504c607240fa52db8ca602ea275c0bb08d213ac328523581c63802678c0fb01f2377c9138dae985f17ec98b8135012603dc0bc4a939cf60ca474e49e5812a4daa1c0d36d07011d9607882d08eab025412e82488da34c1c0d946bf838e48d234dc32902cd17c603180dd013e01e41a0d3050c950c9e080813483cb0ca411d41dd8bf2069c14c837282ef23c42f8853716261b440fd92270b7216b40bb80cd01a6069c18d854b043905de47885f1162601cc99a92270b7216b498e817706364c7c1538ed082ef0c9c2f889e5162623c40f281dd0bfe024c2fd81772412042c0c6826301ee01cc99a831d06824ccc3a987630d7e1d543ac87450d36093491382ef00c60804180822d01ca0abc3b28da71c0a383c046819f068604d49a5823e8ecb4ccc3a887670eca0dec9a18e81234247e40c98135011a115c949475597264cb456345f183ca23c4913832703ba024c58989e500e617fc2dc85ad0bfa0d0499a85cb0eaa0c6c100936b04f609d499082ab02b6129c2f893630eb11d562ff85fd034e4c7c14f829904e90c9e0ee81e511e22c4c4f280730eaa0d0499a831d064e0c040d3931f1c520a641148e30864f4c9c71692270b7216b418d8e391526227471882b126662e4c5638753064e2c663b192da913b024c2ff85fb052e0b4406080f102ee226e904810b03191d564788b130a6e07d4368d2270b7216b401781c724860c6a360c2b1070114de04985ff0bf6007402c8055269907960f2834087b30d0c1be434191e22c4c0398341266a0c8458b434183ba2c4c4788073266a0c8418e89e5185a2f741a1936e83cb279458988f100e64cd40ee93330eaa1d5c373822b063a17ec0f2837d06862f120f2c5fb1825077658988f100e64cd4190831d244e27942fc8bdf185e2c6467a82d703ba079417482e7023a08ac0ad8381094e1ba42f986eb0eb907960ee89e5162623c403993350bf22f7c18e8c2f16320c8467a936f05ae489c2ff85fd0d8a1af436086eb0ece1d5c3ae86d10dce0ccc1c0823305560ac42f98a93094e09e4990815a83bb279458988f100e64cd42fc8bdf063a30bc58c936f244e16e42d693570636080416b837b26ca279458988f100e64cd42fc8bdf063a30bc58c832119ea4dbc0ca80e30682489c2dc85ad26ae0c6c10082d71136227403180930bfe17ec2fe81db03ca07740f081e7152633bc9b887670da21c9c1998233047a09d435186a1052e1d3c3b0863f0ca6152c2ab807901760874678844300660f642e683eb08624a0429b53718d7a1d4417485f3023a129c0ad536f85ae4bcc197822b26614d5e19e8301034e4bcc98f822b044e0a6472b5335a44e16e42d68159117a0c52369c7630da537d603180e3032606cc09a8d75a5221a02478c8f11aea37d499a8d049beb279458988f11aea37d46eb8de30452379c6ef831d02aa051c1808da31bd24dc41bd8c06a66b05446f34df591e235d499a8153028a37d46d191dd1bee4ce62fd85f926dd4cd66829335266e4ce29a4c6f107c14ce699a8b130b7216b49a4933511e24d5c6ba5335a66a23c46ba81551bcd4cd66fa9339266a101c6f8535d87460fa299ccdf50bf20a641b981ab035e368c6fb84f326b94cd64788d75162616e42d693350626051c99c53778d4e1c64327533580c60a5c9bb933500f218fc3a787050b2637c46fc9379889611a29bbc039007a35149bacddb26e703c413382d0a6e337d42fd85f9092637dc9b7c4f909cd4cd60738df091e34dbc2ff811d030e379c589831d0bf2232c480894b11e20b5c1a19334a6df17fc08e81871bae2c4c6f3831d13ca232c48088f106f64bcc6f482250602377a967c09101e2099c967536da68e1b9a319c6330e114dae0e7829d04954da613380aaa6cf0a5c10d536585ce1b0c9b1c7450d3608b29b0c6c326bf1d1434d52218176488403c5353803a012c9a6c18d02f12c4e58993530bf617e49a6835119b14d762498caea6ab0b5c9aa82e8a6b74b8c17453598bfe05441c653578bfe051c1c653558d8a1bac3ae933296272c4c9a9c5fb17893a6e2ff80d301823a6c16853518bf20e1c1b74b1396264d32999c5cb0bdd4c7604985fb02f605dc2ff802f003a042c74d81f4a3bb124c26784f3195d3a6e133818c96272c4c2eb82dd13ca3a6c8ee832f0da21b543b387570d7a1b2c17382f703ce08249a8931d0a9a17ec668531d8bf633328eec5fb15f93a6e2eb85ef0ea61d8c369931c96270b742fc8b1319ea17448ee4b1385ba2c4c2fc8c2f13ca0cbc36887670d7a0c8c75c8de7034e0ddc15182991632396c74d822505cd2c4e4f285f9269a0b7419786d10ece1af43a8934f26a22c4c58c82e703ce15546774b1385ba0cbc36a87570d961b443b386bd13ca) (q (ReplayFast.packedGroup 6 0x4e549cd9235036637d43418cf10e7e3604326932110bf027c6a74537968206a406a80d3018e17ec2fc89e51b3a19249c885368c930234047862b093613d442f45379b3a27941a28b410352069c0c780630a6e3a0470280e326fe02ec32a86490e9e001494f537f93ca035406985f905263a5c2c7854709ea3a1c24d8cb306a62eea324c9e51c0a038c0d38e810182034c328875f0c8e19f49cb837906f639ec168937f049a027a29bd39f068a2d040d3818f00c614dc0029325026a0a2c949453780e614dc9d381a70a6e4ec40c78063017619449bf875f0c9219f412881b51c0d4ec614582811d3914de6ce8b4102ca05dc0d481a7031e035406980630bf214dc9cf937f01760a2c14682391dca163c2a384f51daa4eb624d8bbaa6ff0d145a0818f00c6194432a875f0e9e19f4335813501f206d46a493211af114de4f2816502ee063c031809901ba1924126823504a602ec328875f0cfa4dfc0e3853703e9192606e8d9d068a2d040d3818f01aa0334031809f0be2192c32483f30e9e1d843358653027202ec24d828b051a3b54772854707dd36764f28345168206a40d3818f0182034c0318ee11c423a4c071808d05164eb405d86510caa1d7c3a786470cfa19ac9cb813506f20dec00280f91d6636741689321049a027c6b553ad835217ec9c08f0b238e3bfc2238f16a703035406985f9089a114477f8f251cc7151c2c74345868a06a417780b51cea2794749816502ee035406980cd018e17ec10d8033100210c4792855f1e150d1605a81a7031e035406980c700c617ec9c092351cbe380497d939b07ca394c993824b049a00cc0e484311c5239ac04783450ec2192404f8d4f269a395c1bd8285045648921a2c6530cfe02ec1a281b287cb02d497d8b41034e397c91a816502ee063c06a80d300c617e4046828b017619543a786f11cc639ac2af8e790b1e14a41f2853d1ccd4e6e01c803b1a9e4c846c04e63816a4bec5a080d5018e018c2fd91c70862399c1ca83a509360f7c1fc8e62a5f717ec97d538181aa034c06385fb0bf24e049c8c44f08ae114c90a858f0a8e10b477b538193ca2d040d393910de21bcc3a7873f0caa19b49cd8e8127020a344008ee4a7374e44378874f0caa27940c78063275a3814071939b011e200405d93af85263a5a9d6d3910de21d3c32a818f00c6023414593aba73e02ea9d4c37b057d4e469c8939b93ca0bbc5a081a7031e035406980cd018e018c2fd85f90436088401984311c2a3b5c74480e3011a0a2c05d86510ebe19f42a281b31dee0d2419f849b17794e464f282ef168205940bb80d3019a018c9c8855f044214a42a283e51d0d4e461778b4101a6033403182210a520f9440085451e054e161fc83e09d3714a410e4b41a44e02d46d789e51b6605940bb80d5018e17ec4008dd50abe10b46e3480181aa034c2fc9322816b05940bb81a9034e489c0c780d501a6018c2dc85ad0bf2080418d80b51682369c6de8dd101c60a3c9c18801270a3a6c05d8d430ca2195401c875f0e9e191c34892b7044e36ac3aa8db30382085c294858f013e375411b860b16594ade06980c72452083c95b8db29003489c0d38b411b7a0a3c6d380e3016a16e42d682010636018c2ff838f1b6a08a41bd880127212d060398b4127364e9e07192e71c0d4e6e5a080b5244e069c2dc85ad04020c6c0b281770352063c06a80d300c64e6c11482271d3a381c718937d0e7e1a0c9ca9396a73702d40c7939b051e48da9d2c0d3018e48a410793a3a56e381291bc063252e1c6434a820f0022001c91b529780c6190c3379296a743115c90a4b41968202d491381a70b7216b4100831b0bf6262a9cdc1a7031e018c9928e0f01c601dc9c9c63f0e9e1a040da4b4182ca05dc0d3822727262d0405a9227034e16e42d6820106364e562fd85f916da0d0c590536f9c2a471c7094b41a746089c9cf80b5244e069c2dc85ad04020c6c0d485f916824e549cd93a126de39329d1c227273e02d491381a70b7216b4100831b06f24e549cd93a11c5a0b2c99353a1835217e43aa8e930b263a5c27a860b16ed37f670287551bf94e7e071939d81ce38629cdc28f016a05940bb81a9031e0354069806326fa1cfc34186dd06b64e5c710860b2733164c7125397831e06ca9cac0b502ca05dc0d481a7031e035406980631c1e38e407187551d0220469be873f0d0606ca05ac16502ee069c40882f3016a08a41138e9d272738e49c5c7551d02035406385fb0b263b942af842d1dad20460d3922700c617fc2fc8da71b7a038c147938b071e48ac114837b272220441a88838a723489c6d381a71b7a0dec0d48dd12706063c9c7c0bb271b19443af86b3057d4e2e9138e9b1a8600e40d48dd12706069c6de828f1b4e038c0c7806301a64e1405d86510ebe19f432380c10366027c9c4c379270f09341684e9ba44e06a46e89383034e36f41478da701c6063c03180d3270a02ec328875f0cfa18ec9908d73007601dc1138dab1d364b3a9c2c08d011236cc9a68d42a70717ec22784531b8e471c6e240b5834e034c03182f3264a383c07180770c7618f43af87610ca2199c3249381016a0a0c1448e9d1d024c9c9a6824d013e35629c0c1a71c1e038c0d48ee1031e018c2fd93811b1a03e409b849b1daa471c76b808f089e02ea9c0c1a71c1e038c0d48ee1031e) (ReplayFast.packedGroup 6 0x4e7c144939908ae4a6291dc18f0182034c0318d9d1d3a38e4168875526e6164c9c5824d1d023564772828901ba115c9884e3581a604c415c8b411c420de440880d5018e17ec09d8e3524a60a0c144923b2455494e080808b031e018c76d80e70892494a990c3eb07e601ea977c763259f1d242d04e359b3a063c03192cf1c6a083a967c0d501a6031c2fd828305123a7491dce8104964d340198d5908623b6c21b8ed68277040440882b901a6018c2fc836f05de04ec70a923b05060a247038e05269a4ace6a484371c3148ee031818f274a38d634a87190cde0c9a09dc18f01aa034c06385fb238e10c470980330936092c09d8e050cda0a2491d92289683204409885b90b5a0cf418d8b4093070d0c4c1469381160bcc147818f0182034c03183270cda1cfc34986a5274a08a41138e071bfa0b44621c1c10652093411d4b4185e64e52408c2b91c011b462fd85f9272a0cfc35cc34917910d162fd85f9166a305c1a88b8a85730d1415c86b90da2204417793511cb520461a282b90d724bbc6fa46d1857206bc1a286b901aa034c2fc8ed10b1e39d429e85531cde13d4733849b07fa310a35cc1af01c602d40c780d5018e018c2fd881116821b4495986810d061d3c39f86290c7e19ac34886570d7238d403b8229040a080c6f18eb30116040405d8017089e0e549b14e3581c6063c06a80630006001409b8e350452081475980bb089e4bac7534e3581c6035406980cd00c601f41f98e351c623acc14492b5093614a41f78ea29c6b038c71a52b381c64e5a71ac283057d1b46071818f0da12d0640882ef035e038c0c793511d9a2d0471a86d18da20f925a0c0b51bce022c071818f01aa031c03187551cfe492414480bb089e4acc7614811835e038c05a818f01aa034c0319257259e05dc5a08de31bb61d544088de087cb018c113803d00ed0ae61a280b505720f949678de887cb063c15c932124ae0d14071828f07ca4b3c05a80d3018e091c93e818f00c605dc6f18de10382164c6f88df90896157c05d92d30caa4c3410b43e5a642063c15c9257068a02d49678de305960f9299dc2cb071d4c8615c80b5068a377c967c1011be91b7e194835685730d1436f82b91cbd354e98286b68573354c6a780b51bbe0d14071818f01a6031c0d988f50d060d3c194873f1ca61ae41258247269a07241268e571c5208ac15c4d53816a377c045834501c6063c06980c7036623d434183290e7e394c3269321048d23d6080808b10be059a36fc0b501c6063c06a80d3019a018c2ff82f31bd2367404581010dbe061c0c488f50366014c1c786810d064d343a7873f1d0218a431f866b0cae0a2409b80bb1aa601e400b83f307ae0e541f48ed49aa70304063803d26d238e236fc2f31aa50d162fc8379068a0bbc1b786df05e623d46a9cd53259e03040638037007202a46ac52cf81c6063c031939300f1367606980c70376070499d48f58bf20bbc1b782f301c6063c0da86810e9e18fc47a8d539db60fcc06a80cd07fa100c76a935d1da523d62ff80b5031217e4177836f05e637a409881b1099e038c031807900fa00f41148d9d2455217e33a87610cfe06d236fc3790bf20d14177836f016a17fc72f833f06921b7c0c38129176d1b7e2fc88f4868b0de407180b5031e03040698063068a0f946ef808b064e199c336875f0e7e191c31d86571aa602ec9678e29007a01dc1158e5705a21b7c126885ea59f038c06080c700c64d2c03b80370072353c96780a71cae098c94e534b816a377c045837901c6030406982af1cae4b3c1688d4f264309346c0c039013d354e97d8e75035e397c1bd934b1cad0f9605a818f01aa031c2fd925707ca378c0bb8b411bb61d542c98df9085a485a5a0c0e3016a063c06a80d300c617e411381bd246e4a5c14887191bf21a5499043e5831e495c5a080e300c6022c19386670cda1d7c39f863b0cae1a4c6c08d5307ca00e41138076a4af038c1148283246d3606031818f064e19b439f86930cce1d7c31d86471682038c06a80d30bf2360492b923700ee0a44003803d246a4c86109929f8a52163a92bc0e30182034c031822705a2093494f92570522164c91a529f8116034c06381bb000e092c04f8d50a4af195c045818f01761a4c06a80d30bf617e410b85290b1e48d42ba931519b148d674b87551c9d3606031818f064e19b439f86a50d26195c04580e301aa030406985f903820a2405d82170a520b442c7824d047a08ec9be8575065206bc7724b4181c6063c06080d300c62d0404583270cce19b43af873f0c76195c34986a51b0208a411383e5269a0b449b9824d1c5a07041448593047a02ec10b85751c9d0f960c780d501a617e471881c1051202ec10b92a70a52163c75a434586f202d42ff818907ca2d0404585ff016a0624031818f068a2d026cec0d3269a4dcc7268e2d035e495c71c4d8181c6063c06a80d300c617e491b807705060a241488007007a38c4109934d0a52163c74b4b4181c602d40c780d3168248dc14182891bc64d346f04b41816a034c1148227168133c639f868303692d069ba8de28a6f035406392b287cb02d40c780631bbe022c1a2c101064e19ac3a7867702d102d60c780d501a6031c2fd85b90b5a489c0d381a9016a2d041a285370636397c73a8e0107ca394c993824b049a00cc2188e6b011e)))) (q (q (ReplayFast.packedGroup 6 0x114c91d837b238606ec0e0824b0c5548ee29e8ea2a42b193c2b882292476164c071863308923aaa319c0b50c9e4a840458dab031e018c3199214a543164c6f1523ba732381a90ac0d50bf2034c327858f0b2614f47518eab1de30ff42344dfd86522efa09dcdab01aa034c2fc864f0b1e14a429b81ab057204ec0c780632686383c6ce8ee10116038c778868f045237f2778c5fb089e114c76b91c71da936ae3278537035636ac14782831bfb164c74e4dab8c9e14dc0d58e5f050a164c72b464f8a6e06ac3278c17982e0a441498e5e982f39e41478ee48c9f4e7c29b81ab057202d40c780d3018e018c3278e791bf23b947929215011602ec328875f0c76305c74b824b03920f947274c17816a37e4045818f00c6485405d86530ec219d441cc32902d5193e9cf853703560ae405a85fb0c9e39d47708df710723a4c1948c1708a211546c0d2a11e15305e41c8e93038202d46fb808b031e035406380630bf602ec32986550ec21d3c35086f10482157c78591c708623bfc1ca83a50a5e4e147784839816a37dc045818f01aa034c06680c700c617ec1258033037607242188e4d1e16089c01e84510d1e02ec294852f0ca23bfc3af8daa8c9f4e7c29b81ab0bfe17ec2fc8d81071e193c41c8dfd1c02397c72b860b182d37f6069923b1bfa08a41138e30a47717fc0d5838f01a6031c2fd85f9037606f46ce824b1c62182c7028c1786f6305a6fec457031e018c04580bb0caa1d3c34885ff03560e3c347820f0a5e0bbc6fe852901aa034c06680c71daa3a04125803307e137f630586d10bf617e460b48398bfe14dc0d5838f08ae02d40c785f91bbe37a46eb8de30c1608a41bd88392475193e29b81ab1b02115c05a818f011a193c6ef8de91bae378c114837b2475360622b939f016a063c06a80c700c617ec6c081771bbe37f493e8de1242e02ec2af91c7086219549698ded072a0e943a78deb0de24e126fec0b5031e035406980cd018e018c125934d0eaa00cc0dd8d451bb6022401c822701761a3c32885290a5e1d7c6f68dab8c764c826c0c457273e063c031808b0176193c32b873f0e2e19443af86470a6e06ac6c0860b1b55360604580d3018e3a04123934d049a36046ac4dab831e1352327c457273e063c031808b0176194c3b086fd0cea14dc0d580d5018e17ec216808b08ae063c5c08ed70abe193a5c0c5fb0bf2182c1948bc896830ca4408c55f178914de09d82b9018e17ec06985371b66092c6d781c91b56089c27a89de8d1f48bc108453782760ae46e893831b5e0d6405a8da30116063c06a80d300c617e414485371baa163c294868f04221a5438c86590176039c6e5468f8452164c6da4537827636bc14482b91ba24e0c05a8da30116063c03185371b8e157c6d380e30176194c3b086750dfa193e214801302d10ae609d80b50b7216b42fc81af035a0c6c6de8da31b5e0ae411482271b6a36ac3aa8db30652164c6ea864f04122cb42b98b288c9f04ec0d68daf057208a46da8593016a368c0d78dbd044e36ac3aa8db306520d64045828f1b4e038c0c780630bf21a4c327868f17b51a4e6ea85fb0b6a16b41208bd90d4215243b091c70ca6371c22880ba8d1f06b409d8daf057208a46da85931baa02d46d181af1b7a089c6d587551b66022c1478da701c6063c06a80c700c617ec2af85791b8e02ec8e384310caa372c6e283950e9e0ff49a4464f8bf616d42d68dd50a92157c8e38dc6857304ec0d681af1b7a16e42d6831b0da204ec0d68daf06b202d46d1808b035e36f41478da701c616e42d6831b031e035406980630bf617e415c82110a52193c2c78db51baa14bc6e291c71b8e114405d86510ca61d7c3b086470d421a4c6d983290abe0902327c359016a368c0458da701c636f40c780630bfe0aac1c78b81238637542ba923a86b3034c06381bb0382092c6d942b980c604ec0d681af1b7a02d46d18daf1b4e038c15c828f0d1e1d7c3598359057e48aa1acc1ad0276369c07180b51b46022c6d781af1b7a0a3c0c780630d2a1c6432c80bb0d221d3c36d86a30c9e1a4c6d981c106520d6412085790b263752349c0b5035a368c0458da701c6034c0638247269a09346c08d428573022c147818f01aa034c06385fb256e1a5434887190e9e196436d80bb06ae0ca46d9824b006610c46e384451b9504ee0c780d300c616e42d68131057220445a0813b067a0a3c179831b1bfa4c549b480dd0d264e946a48691269a1d3c70286db0dbd4da60c782f3051e37f491b4693a62a0cf42ff838f0d254d8e71a8214a62b02d46eb4dfd816a375c113822905e60a3c0c780d501a6018c2fc808b1c0e4e7c6fe81c106522cb41ab86db0dba1d3c39f8691262a085c94f8e24a4a717ec590413b857204ec707523b8522018c072938ea3870a0c06a80d30bf2163c29482111c6b470c15f413b857248ec7108b41102202d46eb8e350276494c14182891c0e38149aec2cb2459494e05a8dd70116063c06a80d3018e018c2fc8e0b070e381c07292531c4a163c29482bf0d6e1d3c3488211256a4e8a9a5c24b1c09494e703845724d618947024e35816a375c045818f00c608a41138e0b1c0e37f4929935096830ae405a8b41247638d46eb523b835e383a71ac08b16820de440882b9031e018c2fc8e211c6a08a4113923b06de381c6fe925385de) (ReplayFast.packedGroup 6 0x3a1c75180950542092c11481bb04214f162fd85f9016a4c8623184ee9c9b3c94990828d08aa022c03181c11c9a14bc9e3868ea77b4f14045819b06524ef29e2c0e71e2d4ef676885fb238e4f147928eff08aa0a3403180bb0ca21d7c31d86550e9e1bc49e4806f0cae1cfc36e86530ec21a8414b8f17277a4ecc294821d044206ec17782410ae60d729dec0970bf64ef29e4cf251dfe11540318e750a5e384c1f053c784523aca9e2c5fb238e3bfc1fe8f1697b314bc5ec534d852a4d32990ce7526423b42726c0b50bf20a647268372a787064471053c1812e17ec9de93b2a77f0e9421753bd872a10ba772c3711dc94eee4f293a10116067403193690176196438c87411d2e182c2c2852900de025c2fd821d006610ba312c2290c494ee62fc84f517a54ede22e92eaa76b08a471a53af888a018c1ce93aea57f17e42c78529088a039c0458063051602ec32986550ec21d3c33a86f1257e4ecc29e8efea767018c9d7c3fd07c138d671a92289c9b0e1c766463380c64dac1258e7503920a3c3198e4c8a6f14dc05d53a783824e16114868ea47f02d42fc837705de3a9c29f8281247e39aa9bad1d1070e18e298ac00500f13a6e12781fe9ad710dc6b548f5812a0a8412580330bf61174218469b80c63a24783809526d60a84073824b07fa39ac0e4828f1c8618ce05d8227007a14de32a930500f506c67318efa82773c9424d8dd4816b4e7c09d80b501aa034c2fd81b10a6e37b48e38e63270914de0d880b50276279493e818f01aa034c03185fb0bf218cc0d781ad274614dc34d91c71d364c5433a87610ca602ec42f932b06522f245e288f50af2389298ac16902d604041948dbc9d37034c06a813b036206bc9d180b513ca49f40c78063262a4dd405d4e13801201e2319c13b13ca384c29b80d301aa06c49d18371051a18cc90f8e7e9c2714dc09d863303623a6c05a89e524fa063c03180bb1c26487c1b893af274e17ec8e380b50276279493e818f00c602ec32987610dfa19443af863b27664df476153b381aa0334031839500120fa41f98078a75f06c475f53a782764e964f28e7e9c27194c3b086fd0cea49f40c785fb02d605a40098e1306523b5477291c726fa3b5a709c6570e7e1c5c7408e9327223a5a32dc65b0175217e6ea84511b8d1a6e0d681af036202d409d89e524fa063c709885f0d354e8e9d1828b051a3b547318ee4a74727947408e871cc64da29bac6550e9e19ac328875f0cfa06bc09d89e51d024dd4702469b9b8a3a1c76a81010d354d261f983e8a62b18ac2288e969e274da49d34e9b81aa034c2fd8e9b27423bfc9c08e009d37398c77f84491df51f9e2fd87e6836302d409d89e524fa063c0318537269206c46fc8de127460a3405d41b19d363c4c9a48537016a04ec4f2927d031e018c98a80bb275e17ec2fc81b1274a0dc298ace9b1e2618cc05a813b13ca49f40c786530ec219d40b48101262a36f29d7c1af274f3a041468ee49d373c4c9a48537016a04ec4f2927d031e018c0d58e811dca0a3405d86530ec21bf474d92a31dad3a6e05a813b13ca49f49a4818f00c63c4c29b8ee51d020a3405d80d501a6033406385fb08623a6c1d28ed2a74b0a346d98e93093632942bd8ca89e274d2429b80b50276279493e818f00c64da405d8f1327474d2429b813b016a035406980cd018e17ec9c284311d360e946f54f13816a04ec4f2927d2692063c031853726d202ec32b873f0e2e19543a7866b0ca21d7c33e8f131d2e38149ba939d9d264e4630584d49e2702d409d89e524fa4d240c780630a6e4da405d86530ec21a8433a832902ce004c0088101047609349c883ff07fa3c4c6e5814901f636629cbc3fd00f14e560318136a72302d409d89e524fa4d240c780630a6e4da405d86570e7e1b7432a874f0de218cc06080d3019a0f84294938d84420b44177837906ad4e2603180bb0cae1cfc36e86550e9e1bc432987610d420fe41cb83e10a52087411081bb05de08ec9c48356a717007c10e53858276279405a938382ee4dfe90b8df8a6fb157c2145375816a04ec4f28de1031e018c0d68db3064e23d419f81b2a6df17ec2fc860b12714da614593ae9d3719543a786f1072a00cc03183f91d360f829a5c2ef04354d2629b813b13ca02d40c7845508a637e474b83711e4a3b940d683291c4a23d46ea5321a43e3b3298ad21f1b714bee98287049cc717e473152bf8652004c0b65281a5d63bda90ac063257d38068e38f0a9b57126c97c4801a5023c0c2268f0e8c9f194405d46339da214de400813a85734ec41428e80827702d40c780d3018e018c2ff82b90a6e06ac6d5813b1bbe380472f8e7525f6022c0718633071e395c1bd9287049a091c72984f506522e32319c5930c9d04ee069864f0572031c031813b0c66388407193150b263acc1bd91c30376070490a53158c66193c15c82290b263aca90ac24b1d2518ce6d580d501a617e4327858f0a5202d40c780c700c617ec90a86331bae038c94d92b7049600cc0dd84310d1e023c6f752b7a4fa37840e0868ea53717ec2278453253518ce90a8dab01aa034c2fc864f0b1e14a40c780630bf6022c31992b7273a1a3c227845326dd4ade06980c7037607049a5463381c6022c90a813b1b56193c0c780630b264adc31980bb06f64e3295bc0d501a617e42c780c7089e)) (q (ReplayFast.packedGroup 6 0x17ec2fc8dbd09360f8e65283e30ae632a277ac08b07a2133c23280c50196002414b806f0bf617e4957832917924e2430593bf1de94abe0048297277548d6037830726ce00bc0a1416b86520a2c05d86530ec219d40b5487983360674770435389ea17ec2fc8bbf1992331411c83531d011a6e32a874f0de2194c3b08675275e4ecc34d8ed6801302d40048879246a164c1b893a108aa4b4291ac443088e4abc26b487990f2002414c80b50bf20dcc2fd92af09ea21bc9ba4e0b816a17e414c8373070e382a43cc009016a17e414c8373070e21e40c88e0a90f321e40048371053202d42fc8373070e48d472d4cc3998a15cc6615235816a17e4004829906e60e1c1bc808b00c60a4405d86510ebe382c33e81b290f302d42fc800905320dcc1c38ec70012118c7618461053202d42fc8373070e21e475f4ec3833a4f0a43cc009053202d42fc8373070e21e472d4d57851248a243cc00908ba0a6405a85f906e60e1c045801505123b0c14c80b50bf20dcc1c384371cfe4d346ab401587fa018c275400980123b6c05a85fb0bf2005422184ef10f138062fd844325d2200243cc4430bf6164c9d08f2508aa11447008878802b005400493d30bf616d42d685f90196035c22f846308b64f549f08e6f1e0e15242978cd1178633542af8343279e304490ac2cb048d391e0c4936e802b066c004808b00c617ec2fc8593182e02ec328875f0c763c5c7378f1b0c162f241948e8d0eaa0f9472340098012005422193d2802b005472f8009016a17ec2fc84ef0116117c231845b1daa3b9476b852f073a4ebc6b586ef0ec21bf200ac015088e112c22285930fcd005600480b50bf617e400a84ee9887025414a80d887cf018c1fe9400802b066c004808b00c6117c231845b182e02ec32987610dfa00547338e6b1cf20e749fb40158116066c03180bb0ca61d84350845b08be00541fe83e6802b022c0cd80630176194c3b086a108c6117c22d801507cf310c77b40158116066c03180bb0ca61d8433a86510ebe18ec9be808b0336018c05d86550e9e1bc491a93cf0a5e1d5490a93af044e390a004c08b00c617eca05801509ae0f9c7708e5f1daa067403891c71dae164c60b8ee501761944329875f0ec218ec37e8d6b072a4d2400444d78bf611242228d8087cf0054a0580b50b26305c43c85fb238e022c0cd80630176194c3b086fd0bf2504ca0a83e706522f2426b9402a82b0fcc038839507d1504e32987610cea19443af863b0336022c031941326fb0ca498ad31502d9135e9be84d6a82717ec8e383e78cae1cfc38b819b07ce48d243cc5fb0bf23bfc781860b179221e41948e87281f0a5404a8247281b0b3406c4015a81617ec00a8ee99daa471c21a8ed69c7f10dc6ac4d6ba6fa3a0421b934d1ab100262fd91c71dae018c1ca8009073201ec76982271c72103c292805d07910056221940b0116018c2fd85f903363ba460b80bb0ca6195c3b0873f0dfa1c5c71f91c7282200541f3832926fa2f2426bc60b1e150f9e9c88f0b1d264d346b54015a816018c77484430116066c60b80bb282238fc32987610cea195c39f871709ae0f9c1f986590e321d0432a874f0d2203441ca8013002a05b41f68529042e0d442c244d78336110c73a93911cf10f9e2fd91c70ca61d8437e85f9281a135ca08940f0c16336462b83e719aa176428285570ab227a46678cdb044e4692a07c19b0886035c065808b281d504632987610cea066c04588392469135e2fd91c70cae1cfc38b86530ec21bf426b923506522ee226bc19b0886035c065808b09ae503e3198f0b26fa3a4a26bc60b09ad5036328875f0c76384a71fc5fb0bf23bfc7338f030c162f241948e870eaa38fc11389e89dd3066c221808b08ba118477b8e67051e02ec32987610d42310e14780c50196022c21984371dd2357c9a680571d0e310c055540b8116018c22383fd0b26305ca058ee1033a13aaa05c593182e111c04580630336501ea0380baa7ef4df49fb54099ca64d346a754078ca21d7c38083fd280b111c234540389ea17ec6fe9234a8030f441ef83e3072a0e749f592d91e1d4ffe3af93fd8e0211a29fdcd59269a3a029fcc0630ca619543b0874f0cea1bc434d83dea7ef394c9a693f5886e353a9f9c0d10b7216b49f98143029e0c4a9f9c19b011603dc0b4469b8336022c009839d02da0ca434d531f9dca17e415380b506e617fc98f8392a7e302ec9468136a6c702d403185f9054e0dcc1bb858f06f20bbc294853d2476399c1149362a3530a948d453ef82ca17e40c892df1c1e4fb61868376a353111c2fc858f0a5246a29f5c5fb27d3025c21851a987c646a423453e7850e0a4472b53e585e64f8e2af8b28a7c3117c77d53df9aca4d3474653dd9d2e4d346b74e63854a398a991c5f926454f6e03185290d1e08a491d53d988be118c78153d787fa3c1a709c0631c254c8e1529322a7ab118c78d4ef193ca3bc29e9c0b5255d3bc67788e8ca7a3025403180bb0caa1d3c37880b50bf617e429793af09de035c1258eab03764e129e7c2930116066c03180bb0caa1d3c37880b50bf617e47448e53279e481474353cf8a5e4ebc74652358ca21d7c31d8e97012a4dac73c83e5246948de1799236a79b4f3477b84451df54f3622684471e0d4f2e142828f1cad4f262fc82a10a7a163a9e3c0631cce) (q (ReplayFast.packedGroup 6 0x4142b08bc30a0a174c298869ba5de1ca22b0c53d27b6399a003c0090116018c00a816b050a02ec32a874f0d2206c42b08e87000e01c429e83f308060fac1d18e828ac317e415093c90b1e14a49e341b18116018c06580d708c6118443c8e671daa0a3c11480bb0ca219543af874f0d661a4491182bf049a1b4412382ef24523a1a0b5c5710012022c03185fb0bf23a74751819b238e11849e48ea71cc639ec5498e57279607045e28bc927b602ec2b08bc30ca6174c3b085310cea1ca40b68763020e04149674015801217f400a859680fb182c2978cd4802b00541fe85fb0bf215c403e833d054e163c2a9855118ae468462a407d802a4c8c05a85fb0bf20f8c1fe80090116018c0b593b101761944329875f0ec218ec33a81b10d360ca472f822900f91a6e0458063262906c6045806300124ec405d86530ec219d4328875f0c7608cc549931482d700240b581b127960a0c72f41b182d600541fe808b00c617e405d800711ea0a8494f869a800f022c03180bb0caa1d3c34886530ec219d4328875f0d6618ec7298e81045201ec002800702da083c19f82be82d700247008e9c802b00242fe859702d6035c05a85f908c6005443c93ed2505005622e846302d6279406b83fd001202d403185fb0bf206c41bb82ef061a1bdc00a82811c52329411c8bb89c533acc24d8db48def0f447498e891b660e7492d849b0ce21bdc1ef41b187fa00240458063036205ac4f283fd0012022c0318e811cf60a14275416b801217f40b585968dfb305c9f38f2082d7035c00480b500c617e4231816b016e067443c8e751d660dcc1bb822906f20bbc1608e351d250b0606b80cb0496091c0dd824d24d105ae23180d70012022c05a80630bf205ac1bb82ef058239d47598229050602ec94586fc858300241608233002a1bb694e86338512395a00ac08b00290b0606b80b50bf205ac1b9837908ba032c1fe80090116018c319824b048e06ec0e4824d0dfa1bb41418e29007a08ac03d863f0e9e1adc16046ed81ae002404580631cae3a9c718839d007a089c03d863b0ebe1bb431183df002e126c24880fb1b6a3abc0a48d868dfb035c06580b50bf20dcc1bc8633048e093422e8063017619543a786f10d221bf494a92250a5208a49d78e6a8dfb02d42fc80d706ee0bbc0658e571c62089c955463380c639ec729828304524e3a0b5c46301ae032c1fe8009011617ec0b58e751d663b8411486331d2614de194899882d7035c06583fd0012022c03186fd02d6092c0e48e011cbe3a7471c8283045200f429b4e0187fa00240458063279613aa37ec3fd0012022c03181b1a76213aa0b5c45d0012022c05a80631cf63a0414280bb0ca64fe43b0849b092219d46d993f31d21002600489e5052e05ac221842d1d7e06c437e8ee508a236e237ed3a1016a1bf49648e009d7f10b4726c443089a36e69758f06885b110c223844b088a1f9c731928082d7002414b80b5085a05aa40bcf1b0477118477d416b847600240b5921f1d8d1f562318f1682d708ec00489e500c6022c76d816b1d1908ee0048297016a08ec216c19b27dd0f8e277887884770f8c004823b085a487c9e98ecc885b0f8c7268009016a17e414b8373047617ec26784f5246a4dd41658875046e1f521f1c23b001202d41f1842d2646205c77092c91da9205e4f280b50bf617e427786fd8bf63bfc7498f25238e0ca44088f0a885b022c031823b00120a5c1f193a3017617ec2c988171dd10f8e11d800913ca022c031842d07c63c4c05d86530ec21bf46dc8e811dca4a8c9758ed69b73194c3b086fd0012279405a85fb0bf213bc0458f251d264ef49518f0a87c7002414b89e527a63b842fd8e93257e0ca41f18f0a902f195c39f8717099e4e44a01442d87fa00244f2808b00c6133c1a984ea87c7205c216423b80120a5c4f280b50bf208ec19e8377243e4fbc177830d07c6327c1b8808b00c639fc14680bb0caa1d3c33583271b71327e2308ebe87c708ec00480b50bf20a5c1bb830d06e60de419e93ef243e279404580631dea0dc41f18c9f08b6393414680bb0ca2194c3af87610cfa1bf495181b91c293936004921f2749327e7268e9287c70ff40458063099e327c14680bb0caa1d3c378928f0bf617e41f14ef58476002490f84631d9a08ec00480b50bf20a5c1bb830d08c613d419e93ef13ca022c03185fb193e3bd405d92350472331291ac5fb177d3bd622e823b001202d42fc829706ee0c3419e93ef00c619543a7866b1dea371c080849b026d3bd632a874f0de20ff411d8009016a17e414b8377061a0dcc06280cb00de018c1ce93af07be14a424d84372716350c778c2cb0155327e27a85fb1b66126c64f423b84763bc40cd887908be3b52778c23b0bf63ba400489e50b263c4c04580630176195c39f8717047617ec2fc9411272235ac1948bc51792157c2b98bc30a8a3bfc22d8ef69ad73a4c22f8e868477002405a823b0336066491a8dbc847700244f285931e26022c03180bb1dea194c3b086fd04763b84772845b1dae0e746b5423b801227942c98f130116018c05d86570e7e1b7432a874f0de2194c3b086a10cea031414b806f1de20ca40b6801300224ecc11d8529049a4e32778c6510ebe1c047784ef587fa164c004808b016a018c05d86550e9e1bc477a8ee5255e48d691a8eb8a55f) (ReplayFast.packedGroup 6 0x48246f58df91bee4b4c1fc84550c160f8444b86f10e9e19549d5413b8b5a164c2da83d10a92305c26a800702ee02d42dc85f910020f9c71a922717720c6c14a8839011a04ec2af92d91e16371c3058ca4827717ec04980b502f603dc91380070dea375409d8e7905e64be46c0c0e31c490f9e2c983d11002001c37a8c1709aa05dc05a80630bf616e42d680e71b56024c913817b17720c6c07b82951072360404680bb0caa1d3c378866b07ce382c24d927e9b57039c1e88801000e37e46ef8def0a5e1b425dcc5ff0bf62ee240bc007270513562c9800702ee17ec26a8e310dea36ac4f293691d7e205c746855f1c9a3c1a75fc0d113ca38d491385fb019602d40bd802f01ee38c4221936705de4e7c78b8dcb1d1a126c04692f89ceb36cc6fa8e049c6b001c6f84dab800e135471886f501ae032c2c980b50bf6305c6d58df1244e05ec01780f7049638d4726d1c71df538d69cf88149c63035c065800702ee02d42fd93d508b637c4783817b0abe00bc1258e8c9b5716b42c985b507a2152426a80070bf23c6c6f88e6f1e2e14bc913860b1b96329624d8cba907316b42da83d10a923a4c6ac8ca489ab110c06b80d10196164c00380b500c617ec07384d510721bd471889e526d236ac913817b005e03dc10e8e350846471c3158dc5011a02ec9b3865505de4bfa71ac54508c938c600384d510721bd42c98c171c6120e606b80cb000e05dc05a93d92592116c41c855f1ded38c6073844301ae032c05a80630bf636ac913817b005e03dc12588150846471c3158e671b8a02341799288902b110c003817700c6205404680bb0caa1d3c3358e0b0abe39ac6dc8dc69c17018c6ea8db91cf1205622180d70196018c40a8e531b66023c17980bb251a4c2a6d5c00702ee17ec6f68df9238e485c6f7934d086e351226ac0d701a2032c2c9800702ee02d42fd84d5244e05ec017810b04964da41f1821d0a5236ac22d8e0107fa039c22180d70196018c36888151b2a023401d92209b57164c6d584d487c7035c06585fb016a05ec017824b01ee489c00381770b7216b418d8dab08b60f8c700c19f1baa371c317c55f1b650f8e9b480e70886001c0bb80630c5e356404680bb0caa1d3c33583e300c614bc6ea8db985e604d2317c3d10b5a16d42a480e70886035c06580630bf21b447878e6b102a371c0e0808d0c5d36ae1e880cb0bf602d40bd8031085e11926c0c0070dea0f442d685b50a924da403185f91e4a3a4c73a8dd1011a14bc0e0862f85e618bc5bf4d599d2e14bc7294ca58bf23a5c7298db30c160bcc5bf44d581ce110c003817700c637e41498ca513ca49f490b845b0dea37dc05d860b0cae1cfc38b84d4994b001c6fc829307fa039c22181771bbe14bc6ac921708b632926acc00700c61d549a68ddb1a8a089c9614ca5800e37e46ef852f07a216b42da85490526039c22180630bf21bd42328df70c16225c05d86550e9e1bc49e04c9f851e394a5dcc093248a05ec011810b01b203c40c64a93a4aa18ea3f3c007016a17ec6f48e8101261f9a41cc007016a17ec6f687e71d0d205600380b50bf637bc74487e7a55a05ea37ac19f034637449138df68da3018c04786f5275d001e00380e301ca381c368800701c6382a3eace5f1dca17ec2da85ad0a923b542978cd08da3001c07280dd01ce1b442fd8eab1db63c6c9ef832917022f1478b855f1e0e116c6dc46f781ca038c70346d1800e039c06e80e501b602d42fd8eab1db635949ef829b0652024440a80d908c6266400385fb00ea2e7491a8675897213c2319cea7089e3aca2b0c37b171500262778ee0800f002400380b50bf6158477d91c71e0e113c96845618012001c72643458da20d1226bc5fb1b010b062ff85fb1dca3a5c04a936b1cf20e3c712822906f626aa11dd2a71d69005622188f527924f32004c009002a3b420cec06304520b0200ac015033a001c05a85f9054e0ddc26b82810ac20bbc0458e6f061a4c8c6e5823b0faa04040cc8daa8ac3067426b8281016a17e400a8537854e0ddc177837306f2018c9da44d7802a0a9c0ce8007016a17e41bb82ef06e60de40318e8d012a4dac916824b1cde09340dd8229050649a2083c6d1071e0d1200ac007020e022c031819d001200544f282b90176194c3b0867509ae3b6c045883889af279474643e3a60639e200ac009002a3b420d8c063017619543a786910ca21d7c3598229265d041e0cd81911c1d005600a819d000e17ec73781071db500560ce80071cde3a3476d828f012a0a841258247033606ec1268014833b001c0048eaa800f001c223844b088a135c9e287e682d70bcc5904107845214da082c5fb2549001e00485fd000e165a00ac08b00c602ec32a874f0d2208a4912820f05de1b42003c015016a17e400382a706ee04149918301193d04160048105020e4d8c94e82832792399a083c0b50bf20a9c1bb82ef0116018c23184611cce3bfc1148283033a49ac05d928b1d0d041675184612792398c9b186331cf5001e00a80072646117423084351ded001e00a816b016a17ec2fc81b107c600540b581b10012022c03185f9000e3b5472f93c904520a0c74081c127b6163c06480c324460934128824f1ab238e402a80aa800f00540b585710012022c03185fb0bf20a1405d86530ec219d40038329178a2f240b68011020e))))) (q (q (q (ReplayFast.packedGroup 6 0x5ec0858d8d0dee4b7431d875f0ca20a0c04780630bf202ec221844f001100de09d803703634edc76841058bf6471c00380b500c6117447a93eb00620e949048deb1bc637b46ef927d007e0fe4072822900f618ec3af86510176111c6f84037800e05dc0d8803713ca205c9138e01036200dc4f288170bf6024c05a817b021603dc018802f02761bdc913936907c6018c2fc81051dee371c6ca8e890076023411d80bb08864e842778f0a847701bc03186510caa1d7c3a7863b0cd601e409a83f305de08ea082c1b1006e279440b85fb012602d40bd810b01ee00c4017813b0dee489c9b483e300c617e404781050176110c22784510a9d0416003817713ca01bc03186510caa1d7c3a7863b0cd604142af8e871b0a4c2c01d82ef00f20fcc11dc21b01ae0fa2082c6510ebe18ec03780631b423c0c01d807907e615141f6403787c606c409d8007016a17ec2fc8c17006e489c082819f0dea48146e24105827606c41f18c17006e1bdc913823b1c6a041211dc1b1182e04ec1f180370126489c37b85fb016a05ec01780f709ae1ae411987e70476114416047e7a64e093404785fb012602d40bd80f70dee489c03180bb0ca219543af874f0c8e18ec33587e7102a4e6c04f8d4f00ee098c90d4815811e20523f3c0631b6a36e472b46b99b564f4c6c04037800e02d46fc88171bc637bc6f68ddf011e114401b92c90de900de0728063017619443af863b0d6608a40728095006e00bc124824d057500de0388095000e018c1f280771bb600dc01f81c9006a0e8c6f543e3836204ec003817707c6279440b92270dee135470088170bf6024c05a817b02164da41e8880100c61ae47448d95011a00ec05d86510ebe18ec9eb80788d734da4031808f017619443af867d0c76001c0bb85fb012602d40bd810b0fce157c712863386f606ca317c62f1ba913567538e7b0abe3ad21f1c1b10276001c60b84d50c661bd46c383e31c6118ce09d81b1182e13542fd8093016a05ec07b802f244e1bdc2fc84d709de06c460b813b09aa024c91386f70bf602d40bd802f01ee135c1e8880100c620e405d86550e9e19ac6b981b10276305c26a9227107217ec04980b502f603dc2dc85ad06361bdc1e888010c661ae49938815849a205241cc5ad07a216d42a4808f1e1e371c78592d90936219240ac22900c6488a35ccea7245636d4714808f25f118ce26a8093244e1bdc2fd80b502f600bc07b84d707a220040318ca510723604753808d03824b649c244d781ae092c40a44d587a216b42da85491002001c6fc88171bde377c26a81951bad1356297808f000e378c11480e50bf24f446fb860b13fd06c626a932309aa361c26a80b50bf617e4277813b09aa135c0d88093016a17ec0bd8023006218cc733853d07e118ce09d84d509ae06c40499227016a1bdc2fd817b0046382c1508031279618cc11486b91d7e0fc472692371b8d3afe91b8dc49c9b070404680630a524f6c95a844f0d2a374438c82f3252d18ce09d8ea71d46023c31983f09c174f2c2fc858f0a7a48ec7338d871c16371235cd2371b6518ce73d863303824f6a0d8d3cb000e02d42fd85f91bde377c27780071bda4f246f08177011e378c11480e500c617ec2fc86f51bee4a6c0d89223046e2f2226bc4d52646135426b92271b0e04ec37b85b90b5a4f2c18d86b9054232947538e359cd6371c705c229246d361e00380b50bf617e427786f4994b0e74226808f279617ec04980b502f603dc91380630176194432986550ebe1d843a7863b0c4e19ac34886d1194a35ce6d792f7026d32962fd8093016a05ec08580f7244e018c0e080170076361c6b9822905e648a2368c5fb012602d40bd810b1cf6361496e8e528d7317ec04980b502f6008c01792270bf2163c06c824b0a52036c27793cb000e1bd435c8ea71cd6371c785822909360bcc4c446b980c6023c22686d11d1a39bc9d38eaa89af13540038def264604ec0038de3016a17ec2fc84ef000e377c11484d7054237840e0844d011e0a14072817700c617ec2fc86f50176194432a875f0e9e1acc34882bb057e083c11b86b889af001c2fd85f90b1e154c6f883fd1371135609d80d7019617ec05a84d502f600bc06884d7144f14fc10e42b9a7620ae473d47e7a73e018c6c28e8d00764e5a26bc13b09aa041e91385b90b5a0c6c2ff810689ab001c23186f5273e118422180631bc637bc6f88ded050a023ca03413b800e05dc05a80630bf6164c09d8de926863b94049817b264a00c426a808d051a157c76b91c708623b54221845b273e3b6c77083fd0342488226ac13b0fce0a54740413b8b2602d42fd84d50276279414b8bb925d2205a09dc4d5000e02d42fd813b09ae025c8e384311bda00c40bd44d78276164c60b84d5016a17ec2dc85ad0bf232949138bb9063613bc14a9227000e05dc2fc86f51b0236ac31584d71cd6371c30582f3165a08dc1628a269b5717ec04980b502f603dc913800702ee018c04784510abe394c6d982f3026a19b439f86570176038c7024d81800e1bd42fd8093016a05ec07b922700c63a5c7928e0b011a4e84336873f0cae360405d4ca5800e02d46f6881700e2503a09dc4d5016a17ec2fc84ef02750f9e2af8e8c827716b42c985b507a2152460b84d5000e02d403185fb0bf21bd409d8423012e10c40188395074a) (ReplayFast.packedGroup 6 0x4f7211ac5ad0012025414a824b005e00949a685b9046a00da03ec5ad0b6a152400385fb0bf2344469e8d2900fa34e21f1cdcb086e350a01bc007006e34b211dc02f004a16e42d6823582960c4c0a14037800e34c421b8cf8801300242c983e9033621e476b8e811dca4b2411d40098bf617e401b859307d2153c00483e31dae3b942af823509de14da11ac45f04690f8e2dc85ad063617ec2fc832907c639ac6e38f0f05e62cb430592051e150f8e19485b90b5a0c6c2fd83e3178a18bc2af82f31cf10f8e19492528013153c2c9800907c63b5a004c5ad0b2616d42a4854f07d216e401b831b065200247358dc71e1e4b641798b268013153c2c983e90b7216b401b831b001249f4315463185e637146ea862f17b118ae19485fb178a2c842af8e79257207041798dc51b4e372c6ea862f0a5e03ac3494625800e344468093e51a79153e2c985b90b5a00dc18d85fb0bf23a047298db31d2e0bcc21892050bf617e4749860b16d910c62fd85b50b5a3a1c2a48d5916cd067676b8e3f1db500de01b859307d206742fd84311dae3b942af92c7126914de2fd84f5198910c61f483290bf64b1c47541b189ea06c21f4d37f11e10f8e772823b8abe1f5211ac2351dae3c2c78783290c164ee211ac4f50bf606c4772855f198906c62fd8dfc833b001c2fd8d211a5a2d0469e41779e0e03ac70a413b9db603ac70740b9800e34240758d30806f3a242c98e9708a2394c03380071a2a03cc004927d0bfe381401b80b90176037c6a880910096041696280a8817317ec2fc84ef0cae1cfc38b8e9708a24e7474040379c0a3a2474b84511ca6019c0048037017602d60758e8c806f3a5c2288e5300ce001c68a86550e9e1bc401b8d6b073a356474683e107f6053474840378cae1cfc38b845127223a02004c00905160a2472f4009993e3a02003c5f9016a0024082800705460dcc1bb837905de0c3401b80b925be08d422d8bb8817306c401bc009000e02d42fc82a306ee0c041b985ff072600dc0048007016a17e41518377061a0bbc1b9837913ca2ee40bb823508c60dc201bc009000e02d42fc82a306ee0c344f28105250a0fa440b4007801202d42fd85f90276025c003817b006210c406b845b06e60ddc1bc82ef0469001e09d8097006e041405880b70012001c05a85fb0bf2377c6f180b91bc20a7c1b9837704960de41778033033a10c205cc037000e378c6ef82290bf604ec8e38ded0846041405c80b1016e0024031823b06e24b4c95a863107fa37c211dc105016202dc00480b50bf214da09dc009016a17ec09d809302f600bc954813b244e002411d817706e10b0639f866282ef041400381772632157c98d423b801202d42fd85f9054e0dcc1bb837905de4c8411ac5fb012602d40bd80f7244e041411a8df50342388211acda7032e374209dc037020a02c405b8009000e02d403185f91bbe378c114813b012a48b414f824b049a0dcc1bb81bb24d904ee0038105016202dc00480b50bf2205c29b8de0820b04ec0d8800902764e7c08280b50bf20a8c1bb830d05de0dcc1bc89e5012e17ec11a817b04762ee407b845d1cea0a341b84235816a00249cf83e3020b04ec04b80b50bf600dc082817b006210c406b844308ba1bf41604105827600dc2fd91c70012001c03185b50b5a377c6f68de304520a0c08283710a92115429792b70f9649aa09dd39f001204ec05a85f905460ddc186830113ca153c11a80b5001217e41bb8073266908d600480b50bf20dcc0038177102e37841408239046a378c312937505961f42312cda308c611846fb84f5275a37b22a7c009027602d42fc82a306ee0c041b985ff0a9e0e4c11dc5fb012602d40bd80f7005e00242fc82a306ee0c34177837306f227940378063177239d40628443011a493c05d823b1b4d153e004813b016a0f8e2fc82a306ee0c040038de6827700242dc85ad02760f8c91386f709af07749bd8387062d0f8e07180071bad04ee00480b50bf616e42d685f9027609fc1b9837706f20bbc1f18093244e05ec18b802f01ee0e1c12586ed1ce90f8e00480b50bf209fc1b980071bbe0a0c99b8de28277002405a85fb0276024c0bd802f25520f8c01b8009000e05dc03180730bf2135c1b884d508aa114497e85750af218ac11489a5046e471226bc3e3088617ec09d8093016a05ec07b8009244e00dc2fc82a70b1e0dcc1bb837905de39d49b1844d247e371a1f1c13b00120b0414f83e3011a023c74443e3800e05dc01b800902760b0414f82a709aa0dc403180bb0ca21d7c31d86d10abe189473542c18bf6024c05a817b01ee00bc913800900c617e41b9837704960de41778e75011a02ec32886550ebe1d3c33e866b036604d46d3413b806e002419e80071bc637bc6ef813b08a24c7a09dc229000e37bc0478009016a018c2fc80bb24d6195440b8de10e9e0a9c34892d506ed00de0048007016a16e42d685f905320dcc1bb8387267e0c5a004c007016a17ec01b8de9012605ec0188009085e3b5a004c007006e4d0c6f485fb012602d40bd80f7004600bc09d86f702ee023c0048e5f13ca3a0415c855f1dca0a9416083e303423b841f4c46326450f8e031823b01750b06221844d1cc63b5211dc0630caa1d3c335934b026900260038037268600240c98e0e801304ec01b8e9d000e37a42fd8093016a)) (q (ReplayFast.packedGroup 6 0x39ac7878dc71e160bcc30588e28cab0fa4047862f016a02ec32a874f0cd604d41798e530abe39e232cc6590cde02ec09a80f91af203ac6cc4693849600bc0bc818d26b20d12331c1e7234919466e584331b8118ae2ac832487d301940338dae802b059458992270126001c2fd85f91a2234b468082f30b2634f42af8d15052a092c017920903522db43058d38801300244f280151bde0fa41ab8ded089a18ac4f2927d1bd2375c0ca83571bda01a46f0828b1bc618ce07480bb0ca21d7c33e86328c57005400489e50b260fa2312c1c7054a01bc513453780660f3200ac01502d508fe0e381fa816b11142288f1a802b005405a8ed0833b030406284ee816b002400a85ff071e4c8c2318624802b005476b8009000e3484079806f1db606740258085083a10cc7694015802a02d431580071a5a03cc00485931e1e2794744819b1e260a5c93e8f0702ee112c05d823f0a6d18ae03280691b8e1acc77b453781e60a5c32986570ec21cfc35086dd03ca198c9c3423f93ca3a240038d2d00de06ec0df821d1c86013c93a40b58b26002411f80b5065217ec4089232816b279405a8e04847f00244f2927d002a164c29b80f303363c4c037862b065208fc349845f0a9e105c2a2802107d51a4e40080bb00d2207c2af8f02847f0ca4079829700de194c32b87610e7e1a8436e866305a2093411f81e5037606fc10e9275009e157c7274663865203cc0cd829700de0de416586df271a0bbc93a801f26cd18ae4f28f13052e01bc74b8e8d08a218ac74386930a8a0872315c0f300d202ec328875f0e0211a44f2806f07e60fd404280511d0514de4f280070bf634f45a08d1486a71d8432980b9017506c60d88e1901c235220d8c0eb01be359200ac00913ca49f443c80151dae3a040d88ee50abe14da0d8cee1089e001c69089e506ae04ec76a835300d202ec32b873f0e2e134c24d84911b7a053476f40158012279400a81b11d11005643c8009052e279493e85930cc603cc4f2806f002a013c0e392750439005635c862b1c4203ac22280148d7306c4746401589ea4da400a862b1e4a3a4c194855f037e207c98082408c5713d42fd85f9036218ac74b435788c2398a00ac5fb1bfa38b2004c0151bde00246f493cb1bc617fc1c78dd706ae3b42359c1ad25910d5e6f48ddf06ae11146f84357811e03a40ca80670176195c39f86dd0ca21d7c359837b27524a1c12683571bc21a5604a91a686af001c682806b11e208dc12883571a8a082407792771721005600a816b82d63b5a318c2a10b1d10d6035804f010905ae21a8eda802b0024768800902d60254150824b039206ec012801f0bf2005406080d50b1e18c493a80071a223424973930900ce0dec8e14631804a007c00392751a3100562fe85ff012a0a84123824b039209f4012824d2796066c0458007002a1a5423180d901de18c468c46958bfe0e3c3124631800e344468492e72612019c1bd92248c4b17ec2fc84f5181a2efc1a18cc88ac3195c05d416b8bfe00241c785610b7216b40b5834502960c6a2b0c0070bf6345468c8d090652158211dc44525e905ae2ff85b90b5a0c4c1c5834482cf111405d80ed01d6381a03ec0fb02cd00260048def00fa0fa49a6823480fb0aac95040098012034c063800700fa05ac690823b0c623a0211dc00902d6397c76b85931dca157c9958c171b3a019c0038d210116063c06080c7027602ec32987610d4208f41269273033905ae03e800901a6031c00385b90b5a164c60b816b1a5a39ac11d831b1b8e0bcc31286311d11189673580671e1e022c0c785f9065207045968b290af215cc10b86950e3205dc9a2416b80fa002406980c70bfe16e42d6823b063605ac9a6824b03121a4c00385fb1a221894680416b801216e42d6823b0636164c0b5807c8c4b0bcc46b416b8c4a0304066816b0096153a331c0070bfe34f469c8b811a2a4d34723423b801206b40a0823a8c631a4c125462b8c163322218c4b909f105ae0b5832924a60f8c1798662847713d42fd85f916c633241a88bbe82d73a3421b8d5080fb01f476b8e5f0b263b9476a852f0b5a16d42a485ff0bf61f542af8e81269a0624499407d8b5a00242c985b50a92034c06385b90bf201f47358f0f25b205ac18d8dc705e62c9c5bf832906863a2490a8b3a82d717e40d684f51e16182c673407d8b2616b42da85490bf616e403e831b047602649a6816b086218ac5a094088c570bcc31883291b6510c6218832927c518960038d15065218920b5c5fb1cf237549b2816a847716b42da8549047618ac331d3f51cdd18ae368862b0cc508ee78d84371add01f600485930bfe16e42d681ad00fa052c1898037871a0d12004c009269a00dc6f782359a8a10dc6f840378012025414a824b000e00dc6908693001208cc01b93fb0eaa38e40218e5f00ce164c9958ed70116305c04a8295049606ec76a839d046a36f40808199002e189c3b086530176037c7074235800e08ec69040378012025414a824b269a08d401b869381e6009400f854f882e021211dc009012a0a5411d824a846b164c00485fb0b7216d42d68549046a0c6c2a78e6b1b8e3c3c96c82f316cd153e9a685ad0b6a1524119854f0d721a4c368c2f307c51ae69a682330cc618ac349d409086e39ba331c5fb16cd18ae2978efb086e357a2a7cf1b086e) (q (ReplayFast.packedGroup 6 0x13c8d6458380de465226bc0071a7113560038d34885b001c6964429800e34a21f8c0071a490fa60038d1887cf001c68a43e3800e34421d0c0071a190e7e0038d0886e3001c6804359800e33f21abc00719f10d4e0038d04868b001c69043278a120ed215cc24d03e901f6045807c8477096411ac6c303631d14357417b8452039414292dd0c7e1d3c35b93a882ef039496e4167866a09d209dc6a30e9e19ac082c19b00ce0bcc19340ab8122093405540bb80e20fc205ad2910db502a600485b90b5a02a491384d6815300242fc80a906de4d7405480b500124d4405d8036816b04ec00480a926a200dc05a80bb8096002414c85f906ee031c1b78a6d1de102d605485ff001206249a885f906de17ec73f82cb11d608dc45a40a980120a642dc85ad0bf202a418b81ab06e64d7405a80a9020a02ec09d41058b5a16e418b80f30122012c2ff8104817700242d685b901520c5c0d585ff0bf616d40c480bb2592164c2a483710abe394c743852f126502ee11a85ff031217ec3cc92b31d8600242d685b901520c5c0d582990c7202d407980d90bfe062404785fb1cfe157c790846103624ae44758239249d02d601b80a985de17fc2fd80b501524d3405d40a985de02d400482990bf20e1c1b980c1018e17fc0b38177009605440c380a882ef17fc2d285b70312055c0a88489123d059e17780b500120a642fc838706e606bc060937125be0fa404780071a2234e468a844f05120704168824d047a0d4c350413b8bfe17ec05dc189126902d605a800926e24b7c1f4808f0bfe02ec3aa934d245a0624126813b02a230bc335874f0cee08d4047925c8277001c6828d091a1a33e4080804301be027c0b48647020f1d7c33940bb80120a642fc838706e602ec0d785ff0bf6055c0a884f3030e24ba05dc00702ed02d600482990bf20e1c1b981af01aa03049b892df07d20aac047833d0bf636bc6d18da706b2374422782d1049a02ec6d980b50512304c11e8cd9178a1a8c353832b06fa1d3c38c86e50d221bfc3b1821708521d242e9839f0742168205dc00926e24d341f140b5811e17e46d9862f0512163c6e5852901d6005691782168013002400a80b50b7216b491383150bfe0e2c1a28eb8816b041c05a800902ca4d0c70780151d3a3b5c0c9806513ca0ae411d40b5802a002400380b51a5a3a9c70a815101d20dec0ab8f09244e371c6ca80f900ca385498d81b30d021d3c335813709264ce478540b5802a041c4f282b90bfe0e3c00480bb02a2055c09d8065033e02d40d483e702f635e470e8e2101f2124c0b3417b89e6067c0bd80e906f60d5a1f3c44f27010d5e032808f249905ee2fc8eaf1d66124c6018bbb068632ca05ac009002a17fc4f282b9017604ec0cf8065012617ec922817b031a03dc07780b506ae0f9c0b3c1370cda1cfc32b816687cf387424993391c4102d6037844301b20a9405a4357801200544f282b9017604ec0cf8065011e18cc00485ff248a063407785fb012605ec07b802f011e00544f282b9244e3abc1ab84d523ba4ce4759435780de0a941ab80d904363a8c23182ef1c523aac07592f88277023c00a89e5057217fc1c78009244e369c6da837b07ce04ec226885f06ae37121f3c9e500d220cc6e283570c5d02ee0479227000e34649738d011a1201940cf837b017606a469c844f249902ee00392271a02019404785fb0bf206cc341873f0cae02ec221844f09de34e2083c0150012489c0b2810726863b5c74e8e0f1cbe0a0c0c983e904773b6c074808f249208ea083c009002a041a0b3c08f02ce02ec9898eaa8277489c6d38db5032a18ca05cc0f90269005600a800901723b5c75c81652686001c69086b300de03cc0a88d8d01f202141f98e0f032601944f28e811db604ec22283e716264d9c2af802f1dca48241ab80d503523b54770849b23510f9e03282ef026a4ffc33340b98012489c2ff85b90b5a02e41c68315068902e6004801500de02e49b3802f241206a49138165162610b40ab818f0bf213d41f38dc71e123c2c2498b5b17760d4465943e793ca489c2c98f130c5e01941f3442d802a27940038d2d02ef34542c9855f1a7902e600a89e50012489c17780b902a2160c98d8e891b8e3654145806501f204d4336873f0cae489c6e3806513ca3a24046931b02ee3c1c21680ba8b07023c00a8297017203cc00486b300de0c7444e824d02a2055c04282ef13ca489c2fd85f909f2164c78980b524ea107410e86510376139c032819f0cb21c64353874107ce08f474b8e930c16160a1f3c3e71c0a157c9cc43e7816a023c925923301d60f9a0b5c031079902e600a8009000e34b42c98d3d000e279468a855f08a20a2c9138d0100ca34240ca808f052e34c405c80bb0ca61d84350816b113a093411e81bf1a1a10dc9b98cf882d7195c39f86dd0ca61d84313828b000e489c68080651a12065404782ef012617ec1bc835b0c1634e40d492c902f64c7469480f7021634341ce8cfd037e011400b4037800e347200ac16b0012489c2dc85ad0636005404985ff0bf600dc9a682950d2500de00492270b7216b418d8593182e17fc32a80368d67013404985ff0bf64d4a32ac01502a203cc03586550096021431580f30096024c77846558bfe063492281a9031e05945899227012617fc2fd85f9036206340bc80f70caa) (ReplayFast.packedGroup 6 0x372a6e8c6d30d91372e17c85ed053b18dc3ae41cf853a073c10e4dc7852e37124dac9c9077626d20ebc1d503ae17026e2c1c70439370603381bd0c4536f6047844f0c9d36e607280e7218d36d6078825f25c136be2e9860e9b5711841f7432b86564bba6d3d2b10ea1368e8d185ee952713fc28e42fd95260f7a17ac2f50b360bf26d0c29905a10d0612881770682027a6cec047023d3666151821a9b2b045c9034d8d8c4e18f26c3c06527e1361629281fa9b0314342f485c09af3069408881429aeb11646ba4d5783264a4c09c4893834e0a7c1b6489181e24b8243fd1d30dcd21c627e8518903b1a2438e47a1821605ca1e7c7a1079e21c23fec4d908551f7e2398486879f1f7c2fd83ce8fbf21fc449808b0112023419c87df0ffa207416b83330dae06c412c81eb1aad22362588d50879f21fc44985c30c0e15b42b588910fbe223439c86b1079d35d61d583ea9ae71b3c39a4d6f8bf6181a6b5c56b0c0d35962e187cb867215b430343cf811202343e543c5878a00841e74d5f8b6a181a6acc057074a0f1a6abc5551119354623984889a2311cc246489786860cc243fc87f0ea61b4c688487f90fe4ccc44b4d4f85aa0d2417c4d498daa474c99e4d45a68e17ba688c81d011602346884d438b9617b269ec29f06e534e63a985ec9a6b142c28480349a6311cc2634d2d858a5032694c58b01b134769b6837e90ff21fc68e84f49a4b12cc2784d218252122268ec4db10e134660aa81869a2b0b2c2cb4d118ffa343616b83329a1307241224d05811e023468247cb84b2078c3e54891811e02342b5888d1122341627f85669a030a7c994400da58200341084cfd803a07d267cc3a3081a46e234dc69b0a6533c602b926486bb0ca41ae4ce780b207ea652cca51f260a4c7ce46478082019406f809f017249e43234cd98b8a07ea652c287050a3ed264fc03f07f20f84549ca9300f130be0d2811102e5305e0798c1380a246aa5ecc19f05e604d237dc28903821bea5e2c173247204642634bb9883e02125c0c05725c116462c8860696cf2d9c224845323012d9e8c5844723052d061358606875f179c30d43ad875e0eb42e0410585e6041491e820e96270e9c1e34a6d8b12186a513c1bd07ca487410748f1846a095a471c4490c9d22d603681ab01b122761c4860690f3101c03c88658c8a19cc234485f8b2a181a41cc05325c10a6e14d82d090670a34960481f835e0db240bc05324c920460788055102105b6194819b02d9205619c856d04f5204613392e0900306bc3b347e7872e0f7a3eac10902851f4622f80ba8ecf0a9c8d8476388be0fba3b0c3a308be46e237fc6ff00f11d7e38780768eaf4e4c03b475585ae0cb2352ccf10d491d3e17391f50dca0df23a6c40f23711d2e29e80ba84e304dc8db801684df09c413786068e9318642c74747874646e23a2c2ef06491d0e1d183c68e83170c303473f892606d46ba81368cbb047c09b92790cb91c4e38981b48e371c6c1b6473b823e1cde16080168e630e8c05d472d804a07d2395c05524c907f60e681fc8e4f04040b4472382ee1c8601d870e8e370a9c30d47198096499213bc041013d09ce13b860504e51c5e30c82a706e91c4e1d486808d5f14941e545a18d5e1682387c63d0e17197c08f470987460f2a37fc63b020e05a237ec09f19e2193237dc09f26ee08f21d4c661023d0e9e1d483a70b811be636386bc86230c442d983188def4aec1f0468f80ce1a3a37ac19324e1079604681e48de311242344649899e1922376c069261d17c604485f08dd7464c60f40b9832602e2374c06b24ed153e038854e8dc3064c9ca46df8326495a36ec05903e91b6e061920280f7018c03d407780c601da03cc06300f1083e033820e847b023411e4169811605a20b6c08b02d90f8603483e0813f022404f43df80d20f7a109c0670425085e03382168423019c108421580ce085209bc065026d04e60328138826b019409a4241811a090236cc7570e951b463ab872a8d971d5c36546cf8eae1c82356c7630d5918a63a786288cc31d3c330464f8ebe193a311c75f0c451b163af873a8d731bac37446b78dd61b62359c6eb0d891ac637586b08d3b1bac34e46af8e361c3a353c71b0df51a8e3a287368d431d1439646938e8a1be2348c7450e4518b63b3862c8d1b1d9c39846898ece1c9a341c6e10e8519ce37087088cdb1c643a0466b8e321a32238c73f08e1199e39f87168cb31cfc38946578e7e1a0a313c7610c4d19563b086888b431d342d0462d8e8e1682238c70b08e1005e31680168c5318a400b46278c4e005a311c623002d194e14f824a8ca3019c6ab463f82020194931407d832201f231cc06f26cd18ce2fc86ce8487025412140af812202ba10dc06f043510ae04b842a885f025c217422380de088a10fc06f043d0876037821c844301bc110424b812a092a122c0950489091e04a82468493025412446218bf2188230ec5f90c39186e2fc861a8c3f17e430f44898b8e1222264c5fb0991132e2fd84ca899b17ec26644c78bf6131a1f5c07107d5050e0368142814f024405340ad812202b2293c5c50a4d123e2e3848e8917171c24544878b8e121a246c5c70919021603580848bef170c2fb4175812605d20b9c09302e505e6049817887db01c41f643ef80e20fba054c423015118be1d591b28b4b)))) (q (q (ReplayFast.packedGroup 6 0x3bc686e822722213ba68fa82ec9dcb454c770c3f9229d1abe01380190d5d3b7e24284be9daf14947554d6b8b8a35aa766c5cb0c1909ae13582d09aaf0bcc1478d5690130d0c8fc4383819e03341c1471780de01ac7c3806d1eba179c30985e50c2e202438b8fb087070e0c1ba4c9f96321d4a3c0c7810be5148e0f5851e8633148c1e442f185e20c642fa8ed7096e0fcc038806b004e006464f8ecd1f41327e1f9806b004e00641fe83f5193d3b6e4028fa09daf0c642ac84b710753b562ac883e9da70cd416583929d9b0ff420185550796452a64fcc9f1f3d3abe0388eaf1d8f0ff4201902e9d5f01c4035880d9e8a0fd47a1480587fa100c8a547fb804e006429183ca8e2f0bcc40644bd8ade181a18cc4bd05e21fec76683210f7a01c40378019004a1c5c18c83fd221e155411381fb21b10c66037806b003200947c3855503f63dec2a883188e2f15540378019004a07ec38b90b50ab21fb40f388408ff712f4178807100de01ac00c80251f9e44548c483fd100a089c75390de897b1ef48f7855909791d3e16a874e897b1fec178807100d6009c00c8555097a0fec203840107923eda64fc5550795222e1cb8c9e905f1fac0f3882e8ff715643fd482b80e201bc0358f83101742c411590ea8ff70bc441f87e980e201bc03583fb080e3e0a178ced306420bc43de87e90ab201c4037806d00d63e148288ed522191fbe037806b1f0a42cc11590ec8fd315443f747178aa2156475743198632079c405820911150c663f482090ff50bc6769832105e20c6476387168f9308941138f9a8f5f1dfc173471780de444400c80250aaa07ec2a8806b0e2e43741138fc88e2f1ebc38b87c8901301c40358fd10a5e3f1215dcd5305751c5e066807100da41c48c282f30a5e45bc38b91908fdf2024104887c85e30c648c7831905e21fbc769807100de01b4415905320da0ffc19085590f6612f6401855109793b1e1918ed290c7202443e82090f7920ae03882f1092a461a402c5590f651fbe038806d00d63f3c7af84951f8d0bc676980cf019a3b5c76d82f106460c841ba8ec710090bc67698ed71db60bc418f87b9100a08242a8886285e301b476b886b1da6033c066882b05e20c841ba880506924182178c82b1da63b5c76d83210f7220143f78229044e0bcc178874e9db721ac06780cd00de0c8c190882b06ea20141a491049daf01bc88987b90bbe3b5c30d82290b2644ea76bc06b1f953b4e18c806b1d9a3e9c18c8ecd1da53b561ff849510793b4e036807122c2455c82f83ff092a156441e4ecd81a203342fb85df09d93b1e036806b1ebe0bcc7d943198632033406884ed0bea457a761c34923ce3afe1be8eb98d721dba75ac33d23b13ace1148227217d3abe40184bd8412210a18cc4bd096e17d48af8eaf0bbe15442aa87b51d563acc42a802700320f2c104831910753ace038806b1f42089c86543198a5e01c4037806d00d638841ed861906322012757c06f21f13aae00c802503f53a9e2aa81fa9bcf180c6f34e138c821bcc1fe8e1307bd1a3e141868e9d4716ec2df81d89d3b0e5c1fb83de9d2f06f4748c29104213a3623083ea8e93031406187489d0f0e949f44e838bce1872740c4c3240d39fe0e8821a9cf701940d093449cf30ecc2e04e75817e02f41d2805b006939be26291c6822b04540a1469782fa1e82212c0ef01090ace034852f011e157c0e082b30422109434b42b385661aa611e86a9084b1a0c2c042b3856610942c04e6b82fe1e82733c3390312063408592069cc711741d9842a9cbf1a3435e4e578ea61c7c28b4e538b0e179430d4e4f891e11d41e44e4d8efe0ba2723c4ff0a2d390e2f383630c3d38fe1dd85169c7318140c488399072061a0b5c01d02d538d60f18e318562096a716c34906fd38a62598d509c4b015c0574e21a2a23ea41fc91589c3b1c9434e822c9c3312dc2fb4e15a0ae439c17991269c1f10cc87946338bca18ca702c1e30a3d380604b8093099537f66fe8fd908663f4a6fec4370872419a6f4c2ab04b5378e25d85f690df37d44374cd989d218823c0c75323ea4cf204dc09b0f011f163a985ee8f5b0ba43d3c6b30eba17b23c0c7711be21e023c4c0910036025401581fb04f51e1625784868f0714643bfc6910d851dc619a8091012a0b2c6f1442785aa0ba204dc09b1be21e22212c66d2689027611382251f11026e6f48df1049a381400d802b03ea37f43c187c51c020324015821b012e0244043809519b215ac3d387ad216e42ec7f190ab2112412414187850ee21dfc2128427013602740c98101040649426fec7831c020324015821b012a0e1c66c856b0f5a37f43c24df78ea647d499647c59c02025c048809501263f74840843721051e0e1c18389049a006c01581f50192086c04880950f0a1dfc3c181e11bee37f41948fe504a243023d6c7ad03c207ac3e247ad8f5a078c3fc4e0b89fe1462703cdf10f3237d43ca4cd98c0e006c0158cd9012a1e0c3bf87a703c208dc7154e058192031c04b85f906ee0022700c2370f4d37f685c904905e642aa6fac097012637d26fbc091012a024c7ed907504a241da6fac473099937c619b8091012606226f5c01b005607d26f4c0c70052050a6f3ccd904f5378e2b682789bb708dc19985650d461b5a6ebc27b1bab006c01581fa853b0a742f74dcb8ba2) (q (ReplayFast.packedGroup 6 0x1c44158863844e43123c8c4b30f211cb600c872c90a7033c05f889d05a11ed607181b4838b01c40358015038a3dac3da8fc28fd3064c0da47b580d601c40368f59032603e409b92910d021dee07581b488cf02340e0862686eb18241ba41c5838a119c27c47779aa20f1a233c015038a12cc035807108ce3daa24ec019004a09bc0fa446780d601c47e180eb00da3d640c980f900de3e0c1f9802700320f1c7db88530a960184233877710aa1ed4103820925110bc6035806d02b5071603580711f4201b47ac81c51f8a17d403580711f8600540368f59038a3dac1788449093a03ac0c980f900de3e0c44186a70ef601841dd887b0a9621f443187bd05de081c94442f180e201ac0368f59038a3f1400a811d07e603440668fc705e213a425f888308e6173c24683b70d4f17b4353840a838b124c25482f1110500560e2801500e201ac7578015038a1fa2792c07100d63bd67b48f6d07ea3daa3f4cef50fd13c3e1fa8f849e0f3ccc1fa8f309dcb3e541fa8f989d5f3c3c7d04b4180da01ac7ab885b87ea3d6a3f4c06b1d5e3d1a38bc06d00d617ec1b8849b10b51abe17986de838b071420187170d5e3bd403890328d5f071420186ae838b1c5c00a81c500e2452c0aa902e8e2f071400a83f907fa40c40aa83fd0d5f00540388ee4802b07141f9802700320f1c24283c90d5e0054036806b0a4a12cc38b8f411e691c5e037806d07fa4054814902109361c5a37ac0cf017e22745a082d08d5f005403887e9206601c40358f451e0e1124036901300de409c1f980270032405c1e486af0a4a1dec80f82270de93c1e0378071204e0a0c148902b0b2640da3f4c7e91deb05540e24ef1846e465a6abc0cd0046481a3f4c3f3004e00641e381c5090a1ee6036806b02b11c5e11387b8838b00542678717038a1fa47788d5709e23d0a6abcef1099e12446ab4ef180e201ac267806d1f8a3d642498d5789e221723f4c07100da3c1c3f48d57080e41a489a84931de1355e03887e9099e01b40129185226e41ac201844904520a0c8bc8ef51aae13c4852877b0de93c1e037806d07fe0ff488890712272126c778c2290f7121ae26784f28e2f1c5c0e2c071038a21ac81a8407206521ae1ff83fd20710716038806b038a3d1238bc015099e009478384f11e4a21ac38b8f4309222172435c06f00da21ac1ff83fd20e23bc424d87b890d701c443587e89ebb0ff48ae4f49880e454a783c3f300e23d243ad8f071e9a0ff41fc83ff22f93d3677c8f4b88063b9a7a4cf0b10bd3d0e036806b1eba3d0624d885c8e2f01c4036806b1f8a3d64249885c802b1c5c00a84f89e7f1dfc28f43198632181a79bc28925953c9613286dc944f089c5134f21855608a44154f1b9b4e4cca783c07100d634cc69383f71a451a3e112868e9df74b8c213475b804e00642e385c50795005600a87170eb63c1c77d815509660fd40358f9f1e2f0fcc76f4e9b9d360f9a785c0d100de01ac01393eb015302a42164efb802a1d6c0358efa90a70eec4294f078eb63c2c00a475b802a3c1c20183b70eb53c1e38b801507e601c40aa84b31dbe20148a747a78f4e4cf2781c0e300de01b4833910921a6064c4334effa13e0ff48504edf804e00641e347179dfe1c5c78d887c8e2f1c5c178801507e63b7c00a8eff0e2e3c0c0358f071e1f3e7c1fa8fa29e0f1c5c0aa80149e070fcc01380191e0612142a583ca9e070ff43adc07102aa3b9238bceff002a1c5c1fe83ff1e0e3c3a38bceff05e2220c06880cd00da01ac7818fcf1eba3c5c78d887d10ba13b424f87170bda01c403787530e3e1d6c2c385489e370f6c42e4f1780d63ef41fa8fc89e1f0fe4784c3fd22f93bfe78780151e123bfc0388155100a3b92789c3390fad3c3e00a8f091e1701c403581551f413c26038806b1e123c0c7e24f099dfe01c478191790806461277fc2f111063bfc00a4f0780de009477a8ef10f793c0e1788f0311053bfe77f8f038952217277fc3f3004e00641e384850fd201c403580251f8a3bd4435c86b1aad1fa6038806f221e1fa48864d57a1b2101c86b401587e601c4037806b004e006400a90271e8a40cc7578d5707921494435901e9aaf005403890330d5f01c40358f45080e40d475783f30ff5005600a86af1aad3a1e11487bc9aaf0fe41fe90311aae3b5c8104d5780de40a4435c2270f791abe1f9801507f20ffc1fe806f00da4054814903120724064071819309661abc8108867a7260f923fdc02700321de625983c68eeb131474343838bda18b43a841c59e920fec7a3401580d63cdc035806f1e763d2c0368f3519f63cfc1ac83f300e2018401380190326056c0e284b31e8e3abc22380eb07961abc3fd85211e72181c0de87791e9a14bc14888550a9217942f483831e820bcc3ba80148ef301ac036815b1e8e3abc25983f3004e00641e580eb088e12ec3bc83db0a9621523bcc57100d601bc79d806d1e6a01843bc88671aae3d048d0861910d50716253806d00d63cd40c9806f1e763d2c67d835907e60344066807100c20bc43bd885d09da13a444184bf07b6126424f83d708e621f424685e51e8e03ac2f687530e3e1d6c2e0854905a618649778f41038a0a3c17980148eb70edc27d85210a2e21ea005c6f3257a46dc960800b026d1a9e353875a9df705547d14ef789fa145a77ac52519cd) (ReplayFast.packedGroup 6 0x29e14b821c813f015c05340158b9a13f472b85ee802314bc748400785e201b403580070022027c00a8f4f00da01ac1b883f3004e00641fc837506320ae200ac09f000e004400a821107e60fe41ba80e307fa00ec036806b06e202fc037802700320ae482883c90a26149442f904b20b6089c0de83e50c7a4b5c32a81c503de02ac7ec421180d6001c0368cff013e0d041b880110572217c7aa806b00da01bc7a983f3004e00641e485251ea208943de409f800e004404f83b707f22d0204fc7b9068201b403580070022005404f8f5700d6001c03687b91dae3d441c48f5507a63c9c108872087a70954789879a8713180c302806d00d60dc4429821186721e6a04fc6030c0a01b4035837100de00ec1fe82b920a23b5c8258227208a038c1f2863b0c7a4b5c108905b0dea214c7ec824d013d0846933806d00de41440de828304220f540e28fd91e42410404580fb1b810dd6036875b1b7d0d061f98011000e1fec15cc06d16820fe41fe906684d70fd47e54243a41618320bbc1bd0d1d001e178800707e6009c00c877902ed06e68f885f282ef004400383f3004e006442e83db10fa152c1e4400d83ea149a003c011000e01ac0bb8ee51e4a00540dc800c80c3194c1c7400d801a0a0c07480cf00d60094030808d04963e3a030c06b1f76011c0c980f900c21c2c334826b25b506e60088007001a01ac0bb8ee505063c940748193002a03e41fa81b906f20dec7d58341036906e614180e9032601ac030802503721a0434282b925221aec0468bd9057a3e347d5824d04850d060c980f900d6018434082b92522023404580b91f1a3d94177889285731a0433e92910c9e09ae1eb813682ef001c17887b90022005479285f502ee1654785806b0c060e2413588530e8a3c1a0bbc01100d6001c00a87b90b2605dc22a800d0a5e3c940c980f900320ae47dd80eb068202340448f8d1b6a3cc21a0c291019e033403580612512196c17782f30d063eac2c2838706e90ae6008806b000e3c2c1fa8d2f10bd05de7e683f51f810036037806b1e1e3e02003c01107fa0fe400a803b000e0bc43dc83f300de19ac391834101c60ae40069109093a01dc3878ed70fdd003607183f307f20ff43358061001a0f4c24e800707ca1c3c863400d8326038c07c817704520a0c31d930524f2499c37083db07ae00321e9c19301c60fcc1fc83fd0cd6001c07c80611dae1c3c899817704520a0c31d93050ee64b0493c83d70dc10ae61fc83fd0e5a0ae476b900685730ff41fc806f05723b5c88442b98112038c01d80610032009424e807707a619a496b82b9013d0f4e0c980e3007603e405c86e1040a080c1e983d724a11cb607c872d01c60ff406880cd00de3fc47f4822707ca18ec93c926704da1b845ec900b07b640042768e970c324032396c5f501c60fcc1fc83fd0cd600ec00380f90e5a1d7c3c887ee8e5b17d407183f307f20ff4335803b000e03e4030872d093a05dc863879190be16541c488530e8b09343a2472d81121cb21a0c3f307f20ff401d80f900e201bc0308eff212a0d047f0808901ba3b5c846872d837a1cb41f283d31b190d061a08ed721190d0603790950076089c0de83408e5b06f4113808901ba0f9431d927924ce370409b83d5016e0842391c4b307f20ff478b90a10e463aac78147238a9621341ed88548cd71d6c776466588fa1702178c015023a0bc21d4c5b10b7e0c6a1a0c0bf004e00641e492e1023e144c12686650cd607ba136c1a1093604da0e2c255013d00460e2801500e2004484c8341212e0ea4390826d00e2384403584290de91c8605f801925c11c3e2ca86f4875301c4036904301f201bc849803b1fbe03741d4864b013e0934396908b0e1e0f921d4c07100da410c07c803b07510d0600a8011038a01c4036904301f201bc3919092802300540e2803b07e601c4037806d06821c8405b8193032a4174827906920b2100c20381770452418c835863b0c7a17d4933865f1dbe047c00880fd041e372c25988828e43071400a80e3007601c4037806d036a1a0498286610f2205dc390904e8f2301c403690590e4303e408f4341838a0d0400a80e300761c843abc0f903261c4a390c07100d610a40368dc310bd127607c87208683127427c81c5002a038c01d807100da1e441a090691d5e064c3ab4341838a005424e84f90f220d04071803b07e601c403684030fae3abc03b86410cae06d40c98191207d3abe19b8339019e02fc79947d780e2009c00c8f210ef240121a0c49d09ea13e40e28015023a0fcc06680270046006404c8791030a481c262834108061de43eb4e8786863c6a3ebc071086e45d224ec7b90fae005408e849d030a1e6a24ec6030c0a0714038806b085212743de8eaf113a09aa3ebc1c500e201bc79087d71fde3cd47438ff69e6b01bc0388fef0c0618140358429019e02fc44e87bd05a2089c1328fe68f73005408e87b88faf005479087d7038a00ec79a434180de01c488680cf017e009419c8337048a44941a082d122690d06071803b06813cd60c980e3019e02fc37e879b0eae093419b8f3385a21cb475747d780e201b482e87d71fa93c860668023030205ca3ebc605019e01c403680250f360ce412287d720aa09441298f208e8b1d143234f218c0601c403584290e5a214c862426b819e02fc1354eaf9e42))) (q (ReplayFast.packedGroup 6 0x170289cc3210625074e996834303a544667928b2ca11737dc9995085a11636327f4c209239523d647a8cea9d9b27c41048ce49ccf03640518e66997717bc9998fe89567173465d4a99868646824b5ca9906a22a9a194d11921ce449c8428329156625ac1048a968fdb1fb476651378672028c1648278a24b129c27c40278032009c0358071079a1082889c4790855296652c84a914912fc65f184a917e1419e6bc815aa0c73cfc1734f57a0ce3d5c1fe9062a1db13fc71f501583d640523fec7fd0999436e85e90db0abe43822b1c4ff0ac53d7e0f58f5ea1d70ac486450c182aa13e285dc4bb09f141de83b825aa17312ec8fd50b787763812859c4df0c41404e8e883928ac3112c14685608a1b404c28c43198a1a0c62855c6730d0d3e9e27f8fa69077172c41d50a58f5e2a4a850c6ad0dc9379e6f39082a13342642f943838ba20e0a84fc5ed2133468c705506d8ef241b42744f9b83d63e6a7f7c1e71fdd425e2ca8392a12705940c34f9b9f36287228ec3b70a394236374908ba3be3c92844c129096e1222521c5731485420e27f85649e83079c7a050778d621c9283ac1eb1e691a163428230a0e30824299506da3b2118c3bc506b88b613a2830c3ad0175417e06b82a119b13ad62b88eb48ddf116c974465f8cbe1bba82ec05d241a0f1a81fd03f0999416e017803308f90ab615a82ad0ac1416622d842aa0af078447a5055803e00cc1e3423b84760b9a829c5d10b9a2d4a828c2d50ba20bda827c9c72097078452e504985620df27a7cb0716162c247a78242a08b31c464684a9186d003601980210a120032821d2e92083116c22e8f44953b17442e78a9ca07f116c2765039a13a45c48818fb1032e219a81bc01f25c140d61d2842aa05f019494c502b825212d42475029825206326e5c46b0b3e372a813c56b0e813afe75f860ea04307841734dcb9b96123280fc1cd03e940660f08f24a02f0e942175015a6662c668d287530b3a2c62809c59b0f5d3f2e8bf918707f23f2a806c129091d402e3bf8870a00f07ac0f3895ca00b2dac60a834919b5400607885969fe307ac0f389649fdf07ac4ad4fe98b9a173c65d4fe7a34617b27f2c473090e35441d28fe380b60f2278bc56b1e2d3f8654181e113e53dae2828f6a9fbf07844f54f5b9eb62a4a7edc4a915d93f6625a848882ef03a40bb4fd588e6017402c848c9e0715ac7814d158ad64ba4217845d1a2a3c0a7e9c56d1a293f368f885ee9143172c4508f0e8e9f0d243a74da39b46391a4a9c1eb03ce254a7dac21b0a911b3e36786e69f5315cc2e9860c87070b541c14fa783c646927cec1e113913e6e0f389669f1f007c31c4f6b87b612a42f687590d4214c27b4c4fd0b9a46927b2c2d50bb618b2405c5050ae6202a7afc1e712ad3d6e3bf82ec993f327c8cd4e919d222b2a7a8d27b14393d3e585857316093d162ef861a9e871e0c7924f4185aa3cd679a86c305cd3cd627f86910a313c5e7818f169e6717342f74f3180aa02ba793c1eb1e4b0b541734e79876239e278bcf0708553c4e0f582ec9e0700cc0108f029e0f035c0628f069e1f14142b985629e1716c42644f0785a22172781c3b3074a0032772c5270aae0f1a76fc2ab0b2d3b5e3bf82ea9d5f0aac13a4eab844a0df2496c5cb0b9e24b2748c57315893a3642e842a9d03079c4384e578bce187a709c3ab08b210aa6fcd16f22d60fd48b3497d92f626044be85731b5d327e16a8c9e90c7218c2f64def8daa172c8f94ded866a1d026f3c7350d9e391a657c4a9195d37860038846904b001c41247ef86921fba6efc0071089372e08e82e89b4f0b541754381870217b26c6c5d70692183a6a2c3b71c8d347628285cd25de1f120e9c1d30ea934361a1933323aa1d52679c45d0542092c01993e88fdb1fb43b54b41a3be183a47acc9f0be522866a28734913f1af417348639dd21d4a42fc02103f5217622e859690ab12740b04853859209f2426cd0d03a64cb241dcda70bd9202e1ed85308ad314142b985688ff7033c01a47ef9a3a466a3f6d34726651f5e1a192f28f73001c3f6479b8b9646923c8c00710751de62ef861e8ee72f342b98bd28ecf172c2e88aa48ebf0c9476442b385020aca37ec0df0df91cfe0cb873e875f039c1d747238c02379a38bc0e71c250d76145835c820b0a3c08243d381220f4a233c06708cd079614581e48de303ac37846ed851a1bb22f8c0390be11ba61a491e68db703bc37440b980ca02e22a7c0f30a9d14ee07886da89af022c2fd808f1bde471c6f6808d1bc227946ef88f51bf216d42d68722885317ec0bc8031247203549f481a700110346066806b00e210a42fd80d10bf21c5c27784d687ab06a41ea40ab8a7602aa212c04b08491d6e974842b08e60e94246474581160234686472d88c60a8406c47238a5e15241e7472188be33e238cc4730e1f04a4246470b86c63a0a37ac1e310e11a3e14b82208d0b1c7c34c466b805e00740fd450f838e087a24ec7d502c50f5e2ec85cf0baa33ca1eac1191d010f4e03580ef0ecd0ebe2038468871348f409c437581de1c621a0c47309910c6628780348487172c12142f18a7a3a3215cc80b0452218a111d2470c7d08461b983af06d907160e282111162079c45c421183c2078c46341c5913e22ac0f588a0817f071c11140ab8b5e169c2da85bb03a2) (q (ReplayFast.packedGroup 6 0xf8c0c392e724860af407b84670d6905ee19b8187019b00cc01785fb240e490c06a93eb0011003600681dd0ad604a424680cd0b76149a066c0550b8a033400681dd091a16dc239826f09ea067497040cd801a0774159817b019a16fc387417b8ad617146af8526819b00340ee809100aa05ec0f88719065205f4246847723320334903417b80aa00340ee81f5005e071c38c8329084a05f4903848d091e069c0d285b102f60562194c00d23c60ace00681dd0a9615ac0c081830672123424785b10b7616fc239847508ee149c02a83ed23120ca48e1805503ea071c98b84e7084a05ec0ac83130286034c06a818f26e64fa48029127229243c488f91472282450c22b82b2865301548e184a70be61d4c8fa805503ea071c98b81db07da10940bd81590626050c069937307d6264c194932d22310fae5948c0d0fae330a0bdc17b064902ce8f082e6801b0034892800d085e07742a5856b0b8a02cc29385b50a12181c0c083eb130a3212563ca750ae629ca4c2c3eb2432261464140b3885e01540fa80330165261678d87ed14862eac1a18b93158e1ff60f089a68faf182c1a18e21173919e6999875d0d720df43a8919d2092093c686897c87d716ec3fe84c884770c4c0bdc14f063502ce006842f0a9610942b585c500aa07d401781cb016608ec02a81f5005e11f40bd423b8c0e00dc26a91ef064905ee02a81f503b602642ff81cd09ea1724267817a816701540fa802f03b6109404c85fb0c0e060c27a84f9099e13740598159028608ec0e381cb00aa470c18940b3899e17ec02a81f5038e072c0ed8099064a053c05981cd047717240bdc17b14ca0fac2f68b1b17c23a1c16b823a87d71d4c8fa915882f738c49998a43048615c42cb82ab172d02ce2d891c3063500368228c7b001a10bc2a5817b01650dce153858e86bb41244be416d81f605b433c835c82f701540fa81c7262e076c21292e10182031407891b322c210ac1f584bf11ea13b4265816502fa1f5c450837322e644fc88b90a9207605ec7e848a1930a46523ebcf9906e644cc8b943738c16115c84e912d22d6448c881918122d902ce0ee854b085e31ec006856b0b8a149c285918b0b76109456491e9098e132405084231aea10ac731816f01ae0b441b9821d0fae12fc0598c1d183e228460d40b3a1363ec4059834b2072433a564c5fb20b245c23ebd19502ca1f5c4c2cac91d2230b411b8b948faf10948b38985235a2c5c3eb8bd0930b26144e7518b91ea3f845855171a3161332899c34317a2413e999875323ea413a743ce87152938c67188a629987330c8d04d4f8bae353a5c1cbe1067e2e0a194d133065144f61a1837ea26b412443f932ca26726041588a1c801b10bc0ee856b00193e66853917106f644f27c8cf9922660fe489a442f83ba152c2b585c506723e4430385b50bf6149c217826722fa165a0b8c47b02e247a48d5d059099923d68d588f4a3d3131c264842b02e246d27c8c33903ba152c212856b0b8a14242938f9123d2181c01b8031064a13e48f7c5ad1a32053c92192090636034c6e246f99e4a1be46a751e98b8a15ac19c8d6f18f546ae5e982d715d1452e0b784c89f2315ac2e28f90972717cc1218753158e47d49968b929f230ce42dc860683bb152c0ee4e3197fa2ed464d8ae703a708dc0e945e98bd2460c2e04b3fa2962cfa5cbc7530d5a096a59ec34316392ad601d8078936717b43a986ad23ea38c44c9cacb265a2e5a4c8c991134a0cfc4d94985856226145d291ab156926161a1904923d20cc24c1c99313062612594cb2916793ace7c88f731d6642b28efcb87238a269a8eec1e1045947160f0932ca09f2b7c827932d1759470e8d992e0a35707848d551b3818603041b951b1a2c2165a8d6cb1703c2280411b89a2a357431c86283fd1ee12c5e55a8237162d3a463f691671d213a1e67a823717c122461268fe11e9d077602b81dd11223a1a8d4c4bf02c5468e25984f8a31706043034a439486090a8c1c2e1230545f68be86069d0f15ac8c585969487290c74391a2a34f06b40b051a3946615cc51a5195950646545219167152215cc5464a43948629128cac2431501462e0ee8057231345849705187864a04fc0ad5161818603142c74fb1864a0bbc8b0860b219e3ec489680e520714586870913f1fa2445c8c880ed144d3e468b08f9083bb14940ee518385c600d28c0c1970565264e1a48351132545fe152821ca2fb480400448f591ea2c2a0eec3390ad617140ee83a51ade10ba69ec473099a05f46a84b3f972a0d4459f41dd867215ac2e28d3d04ea45f40948607001207740c3517d867215ac69e8275058a015c21285c5078e00cc10e80a90c0d3a4660e857318352b26748917d0fda2b2416b8b94a2fb2b1c16b8b929a7b097c69e91758ad6165a8b3c2431e360d0c3b94b3d84863c6c59e835117252cf659e857316753a4660f933304861d4c369833317272e4c2b98b90958f3a445634b29a6663c6c3a88343069246745948fa9164d1dce3b98bcea2c308ac1128f7c9a7b0ce42b58d3d0b2609d269ec56b0b8a18c406a845d1a7a457e0048606a2bb466401a8125091145665db932d15d144a62df8312963f0d0c1a48b1ea1374514894837b2135455e1a1832c9f23439c7598f90a2a30b941d3514b86920d0c595513b8d961daa087c10d021e) (ReplayFast.packedGroup 6 0x16c1e3485389b62da23fdc4b309111eb62c48d288ee7137c536471986ce0d9406c471389b613d2360c27d04f60b0c125460f8146214a2dbc05700b60612233c13f062d0fae07792e087af0d0c554435d81921fea1acc33703190d5e2398477240d029e5c18c30801b029c19c800d0ad61714303818d03120d4c2fd8121089e03541a5d2e900110b6e285835884b70f5c55941a586862d04996417f846e095a053c17f224a029a0bfc17f034a029c2538241825235420d2d045014d05fe05384a702fe403463d417f848231ec1e183bf014e00340bf8129030905fe25380931aae05fc017915c82ff129c0bf920701820694042815a848300348148c7a814f152c053824107d60d5c16d8467117a0fac053824106ae0b6c78b835d001a096c1db834a88cf1024532435798622a545028b1b17c23a1c15881e111e2471216dca7916022f2416b905713d1096e23984cd02fe1232120c3eb014e090412d860f08120b6a1a6c237238a397c2b242db982a2f1c1a189e70d4a2bfa12dc3eb014e3c5c120800d06ae10246a1875d0d721d448ce875323ea119c2db8d430eba1ae43a991f50d5a172c4cc82b120921b041a68aad03c2218c173825b05b6037c020871288cf350c3a991f5171626ac8e28abe86af350c3a986d31486133c6988a3d08ce28b2120c3eb0482183c5fe8bb515ce0d0c35289ce83ff0fa40ff83568b6f0d0c824871912f9119e1a192130ee63d4457e435d87d6119a120c3eb001a3c5c2e585ed0eba1ae43a8919d0f5a09045558a0f0b6e0d0c1ae42418b9617b43ae86b90ea61ccc8fa86ad11ea16dc38c89970562078412d824108763c3c5d848f58b9617b43a986d3148628ec26784cb02ca28ac1d0c2d70741119e2b585c508cd1eb656e85cb0bda1d7435c875323ea1eb42db871917551eb62e585ed0ea61b4c51d8a2b0ee74d5416b87730741119e8be84670b2d10260948e28869717cc3ac8693077e0fb42048b1515b20d2c57a440987da1eb42f987590d261d4c8fa8409265a07844ff89c306962772204c5f30eb21a4c5ed8ba7134a17340f089b308122ef23d6ca1d14722a3c16b85cd05b21eb245ecbb70be61d4c8fa8ae9238a2742204c43f08110d2e20483db087e12cc80442d9823a38a2120d3330eba1ae43a991f50d5a4cb4173899705b20ac4360904904b6095c0ca834b04811a960f091348483037c35282408e330d0c9968d0d0d6b093c1be45b79a861d4c8fa91df1575029e0538ceb0be61d4c8fa8bd30d6a2c2a15ec3bf08ea1232053c54b07d60af445e80a707d61c642db48bd87d623d415ec60f183e0af445e48f5814e0fac47a85b71a62133c74845b7981a16dc4c24755a65a093c3aa45b79a861d7435c8751233a1d4c8fa8bbf068616dc824932d12f926165178343158e484a233c46722bd23d61f5856b1e0e40d2307ca37148e286c4b28a8d15220d0c2e985050ae6183c3b4876b0ede47d436886b9265a3aac29948bd97a22c240e98ce8814f029c64648a1868641221acc56b06b1226e1f385968ee7059408e8184873f025c1cf46798cf244747fc8253219119e633c824f04aa3fd233ccfeb04a242f22dbd2130cf21dca1d0c343065d0ace1f4800905660e82053c3eb014e413c6108a83097e22844f985b715d122462b5885d10cd1ad67f0932c8c1705bc35a429b817a03241684295867e2a92053c0a707d60f9c433854b05360a54155800d0ad631ec2f987530eba47d435c837d0c162a0c44d84cf1e9e22449968bb691372a0c26385bb097e226c29388a183b623d244dd05d13e62ba40f090db265a2f7a305d1670c1612fc8089191086e463214ac295048d0d4e303889b0311029e1f583e70a7631ec43380a709da132a053c3eb07ce219c233854b0536308463d8d430ea647d400681651142133c25f84c70b7611e405381db15824cb45c640a78ad6149c7728c17003e029c1a948679e0610aa1f3c0d707cd1f5e11b832c8d6b03d406c45b783c243aa29dc0d32481119e8d98da08537458414d43e7818a0b420ffd22d03fe09441f343eb866e00342b585c507d6181c23382cb24b20e3a26ac1c90491119e19b8189031a033436e444f834e481a217c237109910b60178cfc87d70cdc006856b0b8a181c2da852701a206240c68093019a042c45e805b00120e7e1d2803486e30dcc15392ec86b3007c0198ee486a70dc41a981a3032a429a1a9c3530c16403c7e790df214e44541ac918e86a743847e890a9222e0d4c8084371a006433c8b780e120710d66070886686a7037c433432981f204da0eec2cb04f905ee2278b66801b003419b84250ad617140bd86070b6a17ec0ee852700ae3454004832907420cdc1c383e90566018406691e286533b4c29d92e083bb00342e2856b066e05ec30391e30b6e05f4292848c82f700340bd81dc80c30b2c0308274857b2a044f881e1161107762b5833706f210942e286070b6a00dc2938d5900120e1c1f4839f25ce07740c38353028e06441b88101036e19fc92f8168856748b474d41dd9ab200248e4924282f7003419b84250ad617140ee86070a4a00dc860817a83bb14940068337084a15ac2e281dd0c0e00dc0aa904509a90776006842502f74c5c02a833706f215ac2e286070bf60fc401b83e706b2011c0bd81f5049a0b2c68a83e9001210b414086bf0732)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18f493c9267079a164c2a9821d0022374c6e18dad0a5e3d42008c0111cca398413684331ce6116c73440118caa00f403185c7044e06f40f780111dce0ee43db8626802309b40088ef31e4610cc22d8f0c9b7b048401e80f701620b1401180291a5a057c018801d005e372473f863b24f236f42098ef904da3c5422d85531e0a0874047839d1b8239b26dec44300c617142e185c707963bb42c9855b1e3214a44458ef908b2117c2a28f051e2a39b40d082911b7939fe0908031003a17142e185c7172e0f941f98e6d0796156c2a28eed10f30fe477c415f81ce038c70b40b1842e048403985c50cd603dc1658e49007a1d7c177813f02be37340588135236e190443c807901ce3c4243cc121006200742e285c707e60f2c77784031e2102c617780b70162067c5138edd060239c23afc5c30ebd085e09082cb094e13e410b454f81ce21e210bc073094e171433585c31d3a461c71941218b8a19ac00e8023005200bc16682c50596048404283f30b26153c2a9841f182e087410b8d2d088639fc80ac43120233a747194e7f8b8a19ac07b85c3064a052c17784310dee3c4477e8dcd1e3e39c470d852f052203ac0c983cf0e2d1bde63b8e9d1b52125471e42178b8a19ac2d185ab0b8616a409e866f064a054410b831a8cdf17147198ebb1d9e3b246db8ebd1cb20e5c24a852f0dee2bc40f38cb4842f069c08d41219a5e0b2c00e900f027e33fc17785c50cd6342c07b80310b86171c683812107e60f2c2ad8593032604d469185291a7619bc1fa92311a4e15146878291037a085a090c2cd024239fa807c5c3064a346a090c121006200742e285c7079a4994691843d19ed39fe2e282cd003a00c401180290b8e0b1480783cd1a4610cc21e8d2b19ee116c73f9264a01f341c0758d370de21c1c806c657032e06d2804c1cf1b8e09ea803c3c51dd91c8e01980210e4540161e28d5a8e13015c38450038b8a171c1e24ff99ab63b9c70984371dd53fd60738b970dc238ea7f5cd8700163f8600983de977b045c0b94b3d86922cf25b0cbbd16c20cfc605496d92da254c4d64fdf81e63f7602880849f13466c8ea91969e5b12bc27c48158122025440a4bb197621ba2795c28b0e2d3ca67958f891e52093c7964f8984a2094c7b84f6f8192031c703836c9e573cac7b782551f113f66019803105c93f462b687409f9f3f9c7234fb18bf2181a7ccc3fd1c793db61fe8efc9ea337246e18dbf01ce222a7a7c0e701ca3aa20e1c1bd03860b9a109c1bd044e084a783c5c30b8e4112772c5d125c63c9276bc9771606078c50a4ed5a00e3f7c53d4eaf8b3a0b9a63bced50b8a170c2e38c7718e63abc2864ed58b8e2b6a397c6370e5d3abe2e285c7138a31cc0f38ada8e2349543884eab8c06180420b854f084a09e274ec5c50b8e321c4e381e715bd3a6e02e85378a6e07ea748c40f1a453a1e07386e089e706bc27947098b8a171c3844e7f81b206a41474e5f8b8a171c48d4e31878a348a716c2d71c4308dc1994da183ce422a6bac5db20e1357e9b091dc9ab30cfc8cb837d04663aba6abc0a304f934a62e383390c0d33f60f18e0a99d70a8c73f4ce783d61432661cf7907fe435a642c2a3060239fa618c1e70a19220e1048882984303946104c2b8bfe17f413a82b2984303a40768f6c9837071c6734c158b9640525f0c36307212f7e2e38d6e941312cc24743eb80960faa4a8ca311412079c4a84bd386a20b74196428f8c06061a10ac28f04292f262d89128967730ac5c8835116750a86150824a976f465c19f933097633ae47164b0f93f225fc0f58964944b07840f18b0e940f281c55181e11449281e0f381e3140d2e5e01e80788613088410e830903a12e56080813697270cdc0c4477588b61dd25c5c03900f10456259816309e6056c244831d035a04525a0c01d16810cbe16e832e97070c34183839096cf02340458fdc968300c41e44b29806600c48a845239dae148a58dc66b02852c6646c88a9041224f258bc459075602ea58ac0ab1b8e149a57ac3a520b10bee032806705f5059e2b6816686534a44314846d06512b2626d84c8854b0a94110459989b213c2286cac90b321432564cb190bdd0aee07282bb00f52b1e2e685730c192ace2dd84c9099a0ecc82c4aa586c20e423b6c6a10ed92a56359932c951f07a4996482b89fe1a44351882b0a312a3619a933a8df3175c37c417582fa05d253cc1d1043d1bfe01d80fb01c61bfa523c4531d39290e07d819102d128f60cb87b4947312dc8d74a378ada46f2502c0e500f51e9e2e787a6894703e423784a2841b083429946f788aa06f437b49ff800e20f24eec6d3134926ce0948fd8934b0b5c197488385ba0bda43ec495216921ee6c6913b239520fe2de85af062d18b616b862c8f7b47d416b8dcb0c59198e3de86631106001c76a482b9056420a331c007107e155c331887a9057076c11982748cc720ac43e84fd0b9a198a415c0070aa620fa3fac2ab03b6089441546638cc61fd24c9c54722fd05ee267817a930b17e46b543d3835e0f4a13bc0df04ed25f62f183211bc51c5e03292888017019400546f78a5e1bdc00846e1880600fc03c42fd8e2e0ff48db86e10026001417e42c9809e47aa161c2c905860362153c5df0c360a9c3bc485392fa214c279497d89662d5247ad1d1202623c63028596917b) (ReplayFast.packedGroup 6 0x164c133825f020a168c2d582cb062e403c21286db083e305c10c83f30cdd02de0af825f0b260a241338105016e085e60b8219042d02de05b828a8433012c7554217851217142d385a30b8615242ad8431042e0a2c20f86f704310a2e67f8d131a5e33ec0c9808d01d6112c11ec0f90e2d08660338e8f1dfa3c446e6808d0dda111c0758193245d085e0a881550841057e2c9826704be041469d804b084a3aac20f84310dee3c7a082c0110b860b2c082821704be0ee419282ef02be0c04181821901c6164c11e8a2705130a241488e94847b038c0318e511b5a08f47368e77011a064c8db8560847b171c6d680b90c7e35fc6ee817d025d08661dc82cb0b860c940af830105de085c12f81051c0637fc1448a2701ce385a0afc3b90b860b2c32a814f043236940aa8d7701f238340cf868b064a0bbc2c98e1702be388c225852e84331a2c04683b90caa053c10b8105007a018c07182191b76065414585931b92374c22592c1260a01e437083f307fa36fc3848dc28433038c082868b037e0ee432a8155042e09340c982191b160a2c04680630b26365c6cf844b25b64b049669305047a1b842af8d8f0236364a10cc19301c6041434581bf011a16ac2d182cb0b860ee41928655029e0c6c03782ef042e024401e80630022171407c80b90cd246dc3138641072a01e41f9855b0b2608642a2803500ae1a7c76c8f191df21154297469f8dc20ff4773468b8b56168c16585c307720c9432a814f06360554177821704be041401e85c51b62360c70180b901c646dc320807907e6156c2a28e8b07fa3a1232ac023020914be0468f2a85830b0434543e59eda3c421dcc1051c120ee40718ec51b6e064c0da930707c90ee603683b9042e097c08280631cfa38240df80e31d8a13d40d680b10886118c22f8ecf1d7a14bc1fe863b172d14be146808d049a1a7c327823d031e065c2af80b11d96116c76043e58b8a171c5cb86e107e60f1475d43b99d3a041210bc105007a0b2c1f283b901ce01e431d9279042e35542e18325016e0bbc69f8023029e351c05c8d40842f0f9410b43b987720f9608285c50b86171c1f985930ab614a42978d631e320f9473685450be33be42c2c3f9200d0f9606e83e48a5f170c2e283f30ab6164c08280e707fa14bc1fe840307e617142e38437078a3bac3178ee68a5f14a46b68d5d0a8a35341f2c22707ca487474b445988ba10aa1dcc2171ac50a3e0b984c8842f09342f8413d8892153a097c053025d046e02b85c50b8e04f2082c2c50596041407180dd1bf64dcc6a34105820a046c1f9821704ce38ec72287091f31085e1f990031dda0ff47fc411b820a17142e382c50596046c7228eed26e6097402e87230799046e082824d0236085c14785f11ab50a3e12e87230b8a171c02e83cc8437110c0d480b0842f17c46a5416b80b604ba08dc1050b8a171c1338e3b00ae046c09ec3a50799046e08282671c76015c6fd80110b8a171c720811b00f2001401d8d7b025e05f46ec83c5032204f433d8168827b111433983af0832392208dc4450b8a171c3228673075e392420c83c4820b0b14165803f020a046c1338e45080601e4322813d0866390209ec2671c8a19cc3788e4b08b64ba42628dd9032201e432081218cae1dea08dc2cb058a041401f811b1ac6352c201825d0e4601e432286730de235a482c84331ac1046e12685f108060fe477c8e1308723c12082cdfb1c2e4dcc21e8d4681ef35c413b8d408163171430182cd0ada34b462180911bad00462e285c3059619ac09080b10212042c008832502aa0bbc07b8e491b52376431f91b70c8239142e285c7080e05ac7fa40f7802202c405bc155004713e474e4011824200440718e08802302c408481210b8a19ac71980b7004600a4696844300e600c400e85c702c23b1400883cb1d7604142018864816f02c40848db7021637942e2866b1c66048401785a9058a02dc0d78ecb09923824071811b1d76041407b863b037a49e472c863f05de18e208dc5c50b8e05aa07bc121016204242e2866b1c66042c6f28e0901c636dc045803d00c603dc082863b24f2188c13683991d7a471c76041058dc23b1205bcdb70b4616ac18a8eb70436396411381bd020902c605b85ab0b5204f408d85c3035202c42e384f5097e0b1401780b70b5616a409e811b034e168c16585c3024201cc0ac83250636154c10e40b7816204842e2866b005e171c16280b7027e053c088821b051e38cc72c8227114902de07b85c50cd604840588023005234b40af8031003a171c05b8e451af636a401d821707e6104c03c8e3d0c7649e41368e4b08b60f3472084331c75085e22185c50b8e0f2c71d84030427219437040b78b5616a408d82cb01ee171409080b1058a008c0148d2d02be085c018801d005e171c6de80110796110c2e285c30b26156c1dc80b70c762e5c1f286e107fa39842a28ee6816f170c2e2855b0a52110c93c86c5042614bc05b84590a8a39a42198e60816f14a42d385a31f6a0bbc09a80b70342067c2c2883b0caa0ff47a546558b8a170c63189c103ce2b5a297c5291de639dc44585451e01084e9339279044e2f641098e971e6e0bbc77188931d290ee62948dd31b7e3d4437085450c7636b493382271d2d0046090803d088603dc018801d005e17142e382c5049a0fcc20980790c76)) (q (ReplayFast.packedGroup 6 0x45e2689cedb22a5340e1518220994715b46944ca18bba0f6c27e8c77841214d2441c5db1105318e2c3870a98870c8c7694c1b89c629b25edc56d059607ec0ee438b86c60e2a5ecc4fd1c7d2ee623989b2972f0cdc9a04b8f8baa0d0c1ec8eb90c212dfe38f84fb0a2d2cfe2598d20960f04748494afd89fa35d225ec5c509792b962b691ba9197232c57e8b0708122b9234fc69f230907f67ea81fc8d530cd43544273854209ca59dc08d26212ce616b82ea862b0c5418b82a303a12cce2678340964f479417b422f8d3208ba58dc1eb0e3e47d4575ceaf0a31289e8e8864a83f707dc0fd856d26ad281620d83c485fb111c17e499385ae418a471c53f054916362f284df0b1a186a449c5cd25c905e60b981790352131a43fcdfd20c91f9e1d691b88f6f0a8c40f47118e2212aa38dc71b0c3d1d7e0d582a306d9079619f835117dd07062028a3d260e0e220c4c18900a6061a09dc1c102760792397c8830e5e35d232ac3350ca91d3658f8b3289bb13748a546ed83ce1bb417647238ada38e20fcc02f003a07e238bd0770a311c0e27381af0c651bee57c897514261bd457d46db8b9e173465186db0a96328236dc5cf0db630c457546f78672061a376c77f0a351b860f389e88db7173c4e946c5835241aa354c2cb07151a7e08284031f891a2e19b81728d0b11cc2e58d51091a129c1db8fce8ce303a4911466f86924122334c3390cab15b45ef4651835e13b2326c5c70c0d0c4e2de85af0625068e22481a30c9d05d60858174801f03a4007464b866e0e3a323c0eb11c50e7e02b839e8ac30c942fa815a8a8f0fcc31743738c320dca13bc3fd04ed07460e8821c801f0a1c960400b888e064c1fd84950016003c7f5400b87f6064c24a800a84330e8c10c452f88b613149f4444b818a46e2145c19705150a4e2258293258113ae1148a048713038c03c400b80160f7a10ac2f307120852221c4150c5d0ee632286730de10e561d1874c85e30fd43f342cd83ae092a162c1ab0285004633e801085171124275427b832a0a14327427781ce01ea12fc0ed08d109767c78084847f0a343544223898a4ba210dcd491349086620782f0842f0ce4051818c8367412443f902082bf122469087a0825f1eb42cb4105820a3c247de410587ea0fe47e440bb96762f6c19f8b7e81732df4613833f17ad02c60588b3906a22e3a058c34906862c92053cb3b06920d0c5934081967e029a011ce451c7610f46a5401181c606ca000c1050002341c00085c3059600441928e08802301ac00085a30b56008c0ab814b1c36369410b8c77092a124c18d8e111c3e06bc008402380023822008c45f0161000608285c3059a0b2c00082ef064a403c008804d028a02140a98db707e61d7c0c98ec501d61dec3438673051211a475e84451c263b02008c2cb0b86000417783251b1209340088d5504ee193432b8105201e171476280231b6e053427c90110ef6063c58d40238082064c37e40118596170c00082ef064a04148078267202a1092000c10505960934000806f010202ec8078d2f19fe03ac0c9801102b233ec180864701f202e468f8cf70cd2097c13392cd1a26342c0df852f03ca110c2248d03016206a469b40118b4616ac04082cb020a02ec807802302aa0c5467f8d2f002204bc0008105017615b4301900919ee34bc011806f0aa6057c0d780b108b610dc695412f832603ac2e3812f02fa088c68140bb800202ec0118603059a15b45dc804b13ca09ea0afc5c30b8e03de27a84be8177013c05d4081804604140a68138804713e401180f700023b2478380810176404207bc0f702c1008e00081050b8a170c1658325060e057c0ad8c1b0046342a0afc15100020b2c2e18325060e08640af8d9a843305442e182cb00020c94180830700de093410b8dcd04323b740c980f90172097c13384250cd219c47478e4907e64b3433981bf03ca37cc78880eb0de214bc10d8f1c842f0b2c2e18325060e057e2e185c709f2411404080bb082e1bda05bc461016d02ee2e2823e816f264c2a3803301750006082824d0002343c05b8e711cb205440a58d7f1b5a31dc32384951a9a399420b8424816f055c72c4001820a000405b80f70273053c68d40f780da0b2c082900f028202c422185c30b8e093469984f9208a0fcc69780eb08d2346c381814725ae33ec13b8e9d19ee099c68540b7800205140a58d8900020b2c0a2814d09f2052c08282c50c060aac1268e9d1c664dcc12e818d1aaa39f406f827700821bec72f864b261a19443428e0a8003093405b828b000203dc0ab8db70c8e054c0ab8d8881ef055c6aa40018516057c05b82cb049a0e54000821701ee35746e186471b2103de07582890e0a1c0c94892d701ee064c24a8138800305446aa8db71d7a3b140c980010df90e562d185ab0ebe08640a883168517057c05b81050b4616ac165824d201e33fc6938cf7062e064c06f864719f605546998495027219c43398d2f0513111c1fd846882bf02dc08285c30b8e09340af828919fe33dc3238cfb02aa34cc27c8d2f087a3a448224289816e057c0a881570c0606342e384f9123108666b38dcd0c8e366a10bcd631b2e191c6e4415f820a168c2d582cd0596093418b900f1aaa36dc3238d89009a02142088ec5087a3aea05bc26704be04142c9815f043202dc10b8d0a8433) (q (ReplayFast.packedGroup 6 0x232a3dcc165068107963dc8b2f0f7207945c247b99ae20cfc59e8b4a82571ee469691ff025526e625b84f8825734b43dc8d9f0bf21ee469685df0256306c6aa84730b8e12dc3ef815f165210ac266412b825634d44dc8b9e825704ac3dc8d2d17d22e8452889bd168e0ac45db823718c104ae3dc8d2d1b3e04aa6aac4e50ef2069c1a0412b8bf21ee46968d550bbe171c25b87df1aa22ca409583c89aab17e46e14c5389d21c6a4dcc9b915a235546294b479b3e2d1a6e8c1e31ed1370e651890a865b37441964db18b8e4732696cd2d0f72317c1398c549a5b34b469a8da595a630c44dd4d35a3461ee2696c7b91a4b468c62c4d1f8e3a1a348414b49974a2fb419f8b48986b0b5c83a4439887230d421b84331ff530d68a6843d1ff910e67ff915b0872453a5e2c3631ede1c6255bc4e10c3d224e449896e952b015c0c64a27a40e2e4a4ffc3b711eb372c1c1489f96520f22449c1eb12a921f6417831690974264465484589c221141c7484789c61882422c2cf10061eb4859472d81e202b2003c0070e59210e0038da49083001c68f4123800e048a18cc007063120f60038a26873f001c1cf412f800e04ba2f4c0070bd120d60038d348587001c1614719800e1c62418c00711e91eb600387ac8c17001c305482f800e460a412c0071ccd204e0039012901f001c6964801800e2002401c00723a1036600380d8806b001c01a47f5800e46623f5c519152a1c923e9c4db1592444c26547b9986a1c4c61b47b3a00202b23d8cbc509951e460ed81dc8d6b079c27e82d51eca227a358c363172d198e19e89a48c57092c150829f0c39115622a8e0a89f71bd40f182b108ab1ac4392435b894e0c1619091ae84e7136c692401989b6186a003c019000e0c8c3f5411587f24422036c11d26b5009619b8392800f00940038de080d70cd425e4007800e00943c84007804a27fc01285cf0cc60064035806d022a0c7408e80070f723bec401413b844a343a05ac0b506b503468118f3d044e4072067c3f9214501b6259806c813b1f2c970406d80da01ac0b04071888e0f7a037c56f1a51009e19f86b5232d006600c80258cc63cb40134019800e1ecc3dc807103ce21042a580190fd60c846f080070f6601c43d8806f00d6210c2e680d105fe00947e6822b044a3dfa012c7eb000e0064068881305fe0c846f087b30f62210c79987590d4217343dc807103ce21040f087d30ade076c067806d00d600941a1884b1d0615c42c982731bbe092c28282750a663c841128227013a3d8c09d8f5481a3006400387b100de01b4068833d0636179c4258343102503463f580190642378400387b30f62210c799875d0d721d6435087530da617343dc807103ce21042e280d100de01b40358fcd06fe0adc157822b0fea08947a98f7f03260c1422a85c108d6001c40982d71a3a211222ac2ef000e13ec29984551b62269440940718fd600643dc83211bc2001c3d980710a9630c442040718f72001c6f088431e661d4c8fa932d102500663158007101e211c40187b9000e0064012883d1d4e1fac2fa80070f6601c4037806d0aaa1544420884303ce0824858887d208d1bb627e86ec804f12e42ab80268c5718ac3f5480f956e1fae33187eb00da01ac25c81608703038c07283808fd701b403581610f2212cc33145e18bc217da3d8c8250aa620c46e188350aae1ec43f5882f11260b5c4074dd384563e1a6e1c55910490b3614f82cc9b830b7416b8aa09ae742fc2fa90c8823304640c345639ae6158a6dec04d010936ee76a8ed68d631ac40bf444b874610442254db1811640ba6d6c4af091d369623d8479006921fe6fe887f1fae10f48374d9f8642178c70c472d812a1cb26cbc1a71779364e27e81e70a3536466fb85ec9b17466c8cf8d8c943b3e6c4c081e303ce28726c4c4630b2d360e26c84ca9aff023414092c08e2f0ac40f187169aef06a422d920900624faa481c1db26590b6619c82d912412386259848685b30ce419a8d7711e624dc48188cd12560b6435e88e11afd0b6646682d92679238619f88e1067a0d0c4a685e709b6187a6bfd2f1233a11cc4d2816515920d044a684cf0baa18426bbc33912812c9e593837e9ae32cf45d34d6d868635b259dc0e9167535b61bf936d26650aa628782a8956f17ac192416ba39205aa54bc34906862a5a14ac295156d35a619f832e842b067c10a4d61a33a36ba6aecbbd239e05ca6aac2d71a9b079c79a4d4985ae3cd236fd07d20e641e481e86df1ec1351e3028ab30a4d16e66f783a0847f115c11f40b99cc6131a058c0b101710b362d985ab0b7216fc1664199865e0cb40cc923d1e6d350608982c49a7f05e42664123824604ac01a4b9583222e5237fc1910dfd070601f81c0801703ac005428981d60a220b8c02f02e1183e19b860e8ebf034c69f42f1888e0bc2186c30d0ebd0976079825c83ff49640ff4b6781ba2e2a0b3c2cb02cd291e2488a46954b0c74552425b8bd6096a0eec56d03b91b060448b668c17024c30542c980d60b22030c56d00c1066e19a86c082e300740b8416d833605b269fc36520bd096e2e5825a83bb0cd40ee46c5898a1b1268fc05923d52e5606f81b4833306645ca469f80ae0e941e44405870a181a082c405020a0ffc1fd83f71f75101634f8d1f080a10047e14d1fa2ee101c7db469f8d3e) (ReplayFast.packedGroup 6 0x29747788bac82ef0b542538d210aae11ac68e86d5095232b208fc5eb154d011608f8045002e152c2ab85d10bde1d64350891d114a07bc3e2411f82ee011400b8471023e17ac21887570672145208fc177008a005c21884710a2617ac3ab83390ba217bc3a991f5037e047c80c899683df245448e83db120d06fe08f8a2a82ef05dc0228ade82ef005c02284710a26047c5d64045a34601144628045002e11c42f58ddd001a327c2ba4045a34605dc2e884710bde005c2ab854b121a24f428288f5076e249c2e885ef0eb21a8410685051dca1d4c8fa8427008a0b543a886c70d2604cc1ed83dd0a6a102c10483810efa350a0bbc471002e144c08f8bbf02ee2eea08fcee50ba217bc3a991f5084e011416a87510d8e1b4c3e1833f1ad23e245bc82f9020206fc0f782c1023d05de6ee85eb001a327c2a585d10bde1d4c8fa8427023a0af436984731a22372c1db81651af205bc6b48325173e056425a8073182e030c353822106da0f6c70a899f056228ca00bc177002e0d1c1c1cadb09522b342188ade868f1cdc64384310fde30e200bc177068e230400b891a868f05dc1c18ae107060d1c0bb84310ba217bc3a9871f08dd145650787c3155511be8768acc8707174423885ef0ea63b940ed801702ee1d7435c86d30a2a0ce42b68d59175d0d1e1a38177190d0d1e0bb8adf002f174484f8fcf009217bc3a987331a0a13fc3a886c723ea0b5421381df07060bec00b846d08de1cea052c12908620292099c34702660be20bbc177234617442f7875323ea166453d89eb20322c0a2ccc5d109fe36ec8d245158a2a285c3e18ab08a2b17442f787510d8e1d4c8fa8ee50a2a1f0c19f8b7912bd14564a89019133905de8d185eb064a05dc47d84a70ba204a48d1848f076e058c6d1841d11fd05de8d1847102ee24ec23881770ba217bc3a991f51f9e145446241778ba217bc3a886c70ea647d464f88bf1606338c1a4859916f205da45fc129117d23fe65584a918b123ee49d8737118922fe2e889ff1f9e2bdc1db8d108ffb17ec2f287fb959217023e2c50518ed11c63e287fd11f623dc23885d10bde1d4c2a587fb08d6347447f47fba3ea1fec08e88be91f723ec3e288f691f71ff43e285d1096623ec08e848f076e368c47e48fb8ba217bc3a991f5117f109c45f47fd91f61f163e289530ba210c42f591a30eae2aec5f88339170e28ec3fe8d9092a71f14218895323462fc24a9c5d1188210c451f85ed0ea61c7c8fa8952947f02945f88fe7147d029619c818d014a2cfc2598e4e947f28fc5fb4c418ba204740948efb15751f163e28bf4947f43b45f147c58ba228fc8c98c410f8928fe69c85d10bda04a42f582bd0ea61b4c6068dcb02ca2e3416e8333046e2a9c51f4dcb88e646ac1a04d398ba217b43a9871f1a722f9c8768c189a7334e4620d02b076e1c7c7238ddd1831261e5a88a9b1862261a39bc5d10bde1d4c8fa84271dca1d4436382d505f601142f787530e6613fc6828da303be4bbc07f839b0e6e3672238c2d508e1009e792802716f24064620402792c6009c4d04dc383ce3c925bcc5d11e4a3f341129050824b04b4092883496bb1a3c1528596954f0ce4505c5570ead25b61148b7892a7254c4d68a4120322b0a4a9ce0b12a625b40f18a0a8aef08dc2b990828aeb2abc3e18a1488e30b7455340178092341427f85d105aa109c0ef838305f60e6c07f8471002d0f76282857507ba14c2106c5050aee083250fcb5d19ce287a64fc5f9194523d63a991f50ea2372c7b24515993e0edc28a88f497c30c745f04d7181da4de20dbc0eb036d0bf607182fc959316cc5644171806205c26a0c30b1a8117fe2ff804b009b01340c6432982060ca2397c5db0e5d350e031926e8c1706043054061866a018213dc0e904f5191e0cb864682bf0d5c0af41b7832e06da620c33f146927fe2f9875323ea1c7c27f89ff1c8d2e4e2b6864c8f4335c421580d50f42370a564c5bf1a862b2208ccc41095231e2085c35902162e4a087c5fd0b82043c08c4d8b82521bda41cc0c1107116662b98d8a895f12bc3ef85991b2e0ef421549898ba226226fbc11d1a2137ce2e785d116b92de614182ba90c7218c46541ab835a06ac30f40bb8ba217345bc40a7814e02ea6edc5051bb537be2728d30908b18644224dd9871a1dcc1b38812976f17345db4c658ad617148e64bb78b9e17445af46d58ba21b545d14a8f9bb209d236acc6514a61b545f540b98b5e02e23abc98500191b5611b82d5232e0cfc5db86d50da60ad48e986cb0dca4cf454782f90eae0dfa6cbcd711aa1350e26d8d970c3d1fbe2548c728f8708dc7c441779a861d448ce86e91b16115c1a4875d0d721b1c3a991f512f21f0c7928d4f20a21fbc1be819302ed02e62dd84db017200626f2c339097905b60b6912085870b0c19a838e80b3015402c818c9bc306b418d436986d2162c7414ddf818633c26eec3c1205537663958278956f179c1b58ab69baf0cdc814458f81aa163a6e1c34108b635c241cc33702de20e225ac15902ba123425a8fdc907320e45c94d7188e634d669f810b099934b67f7897497b70cd45ed4c618b8e17ec23985c083ff02a40ff4be980aa06125d0c4ed035213320fec47303f92d1e72184630e15119e1718466967b136427a41fd8b8e17ec0fe4b2f86c203624dec11d084e)))) (q (q (ReplayFast.packedGroup 6 0x288c8e4905502d604fc03082cf058e3f7410e80a9070a2f2427a8af51a7e245a054c56b00c217146b7901701520e342e2856b1ade0564185830f0a4227fa09fc54b0bd6234c030813f062b0c74564413f80c22f8409f889100c22a942b591a3056634c449742b39b1213b20cdc15311e904fe2f58061027e288c19b838b001904fe030813f0ade0cd413a831d05b6194c354413f8bd6018416d82490ad604fc25f8be10f6619e4459413f8bd60acc09f410b8216289a09fc56b0336171429385b523761714030819b0a4e16f42d785b50b76288c18a813f0336149c2da85af0b8a16ec03085bd14460c5428582490a1219945c183630f661e5416081490ef91e560a684f88583017c3ca8034833717ac0cd82b3866e0b020cdc56b20aa0acc19a819b04e90ace0308be10565199618e8390856705ac2b5806123623f7442e8d1505660c748e485c507220564185830f0a42199242ecfdd02d615ac03085c5063a17ec8e48aa5072205640b9835f06160c3c589801b116a21746c14925866e2492564c3350725288e18e806091a70cdc50548b78ade17148de80a58bd628fa030c061014a0cdc45b475f8ebe091a45bc5eb14150f8e2e885ef0ea61b4c50a8a23155d0b062b582c080c322dc469854b116e0b6c10f856b002e171403081dd06ea229448e91bb04120f8a030c0611592152c45b9053114a2c844594ac9916e155c0224061916e0b6c5648061002d2b262a588b720a617b43a991f51592229245bc017116e468c32a892e916f2b6c8d188c5116e2c7c2e888d8963f17bc8fb8b1e96434b8c80c4b1fa032236256dd1a3115107963a681e507b6029a564c8c1116640644694a6d83c23b920cdc19b1bbe092a51fc55700191ece05691610f6523ee0c3818d00aa23ea4acc96112c625640df89548feb164c51f41d98b8207643fa49ff8ad627fc29385572391211e8e084e905a2032c097477d8efa19e44ab45918bf2200c2c88846948b0ae47c182251f2d28fe07a87ac84af095c85090489467347c7054a2385ba38820f7c56d03dd075e2fc81d70c551ff623980b90ff926262e78988943f13fc28289f4900b430c85782291ee917a67c888050bd127fe332852691ab235461f40938c0a351c293809310691a5634a922d0c3909de01e82768ccb0e9c332486189522182299c4fd0a6526f62678d308ce3115c33849879fca365a067cef51dfe100c0674953a34e21524a8cdf912a245941fd916292a30fdc2009168875b0eb48da9060924b061c47dc18d25c2030490343b58b7e0ed247ac3eb03191d365b0874d06a22c7c5c448d58776324a45fd03f09910d2e2fd834a90b714942ad43f987f2435a3d8c85b0f620fe4201916890b745947d583fd22c52036763903107f240ca402c40307fa44c23f7c80d1e8d0c2679c82251e750a8e15183088fa74ba43778a6c8f934c241f147c58ad6142c29347b19f5a0fd47d745998b321ec23c4c7891ef916e67ab85b910b63d623e1d10f22160fd488847b1a2aa3d747d24789a1ea0ff487c426b9f7e09ac7e346398c7236641c7477d8efa1f247bd822921911df68778dd321691cee7bd90dd07fa436239bc05b07951a4e1e2810480ef0a0c03b40e5a1960ff4866407781ca08a415f8d5300ed045608a86928a8315043f346d59eee3de41fa8f748d271a4c7c245638ac6382a349cf8107ea3e0a08ac11508060ff48834115822a44322f4cf9507ea3e5a2afcf8d1f82157c7dc45b988060fe483445159a2614547708fa28b3316647d183fb1f4116661ff8f48876b16f41da45758ec636ac7a24515900a0fd47cf44718d3208c2096c3c3025a3442205c90b0db624e4492880b1265102655b85e709b600643d8845d08561f4c018817287bb11cc6e583a509990c666c083190bd106fe2e78f6a804f04ac56c4017802e009c46f80a5814a009c00b8b6908122d52052c01716e6009e01380a5002e234a013c0a5004e06fc00b85eb169a10c4389800c870717ec6f240a5a34606fa013c027002e2d440138017037e236c2048b64804f06fc00b80a5004e1d4c38f8e47076e261c25987df091e04a446b40a5930e12cc05283830b9e23521c1cda3076e1f7c46b42bda65a2c820dfc017037e2d3c46c8b631bba04a415e8dcb02ca2d145ad85cf0bda1d4c36988d9169e2cdc5508b230b7238b45bb8c9f144506fe00b8b4f11b204a45ad85cf16c6354468884a7076e3f3c5b740278bde173c50f8a9c802f005c0df88cb0ba217bc3a991f50eba1ae43a886c70da6009c5229019136106fe00b81bf123e0e0c2e885ef0ea647d400b88cb084e04740df8e2912690e0e0df8017127d06fe0df8017070617442f7875323ea26f437b91a30ba217bc3a986d302ca35a400b8bb2837f005c1c185d10bde15b43ae86b90ea61b4c19c88cb037e005c5e74383802e0e0c8d18bfa8707005c60e41bf837e3b921c0c1db1dc90d1e28285731ae90cfe2b68788858317147d8820d886200320f7c815101e355c06c411f823e061a0dfc1db1ab1047e1f59066808b2b342548ada802f047c0228017037e468c1c141bf95be3f6c5698ddd118905de5cc84a91751047e0bb8017008a047c2ab8907095224520bbc045023e468c2e885ef0ea647d4213811d1232129c6a8892e823f11c402284a7002e047c27c854b0ba217bc3a986d302ee) (ReplayFast.packedGroup 6 0x4b4165856d151a0cf48d085710b2d05be0b78b0b02de468c5744189866a15b4165816703ba19344f283750f920fa20b7c12d02de4ccc3a9871f0eb20cd42b682cb11960624415857315c6154c23741b9a4323c6a0c4d3330ea61c7c3ac83350ada0b2c32a882b0ae643b4568855315f5060616582c682df018458191a300c22b82096c12d02de06046738c3112cd06060b78b0b02de04b48d181b882e3382c465416f825a05bc0b88181182a257460a93330ea61c7c6d081e71c1628d20c0cc1526661d4c38f8c311e5a2554876896282e305bc096818102e205744bb4171825a05bc99987530e3e0624796817112dd06260ae8181942a4ccc3a9871f1e5a28340b8d0ed119505be096806102e230544ab8c1502dd05c6507821102bb4ccc3a9871f19fa232a0a0c15d114904b6030812d19c604b403091a3192904b6096806126661d4c8fa8141037e05c40c0830d13d5060603091a3030105c60df82db03022c0c3fc85c726661d4c3698af908e620e45588b3d0bf60cdc41e8813119605c419e82ff046e0c64198816503110606999875323ea060216dc2db037f285c45c8a7b26661d4c36991f5066e1f74518933d14e2047441c8187167a0594331883c828301840a08061037e4ccc3a991f5234627ac581830da38a2f2a16dd3330ea647d445588c7238a23ba0dfd3330ea647d4030818193922ebc8e28ae08283297c0a08f2d14f505065428a51150e4ccc3ac86a10b96202c534411f866e129c094811f1bad04b60c08061037e0b6c096814112b90b6e0308181037e0b6c5418ce70ece3e9c46542db80c2060416d830d037e4ccc3a9871f1c0a0edc60a90b715a60c5e81588c4861b01840c081bf1b76143450a41bf93d606fc999875323ea36ec5818f2516dd0b6e0c0806105b604b499989c90ea6255c58d897685b701840528181830201848d189d1042327244ab8c1512e106068d18180837f2c445be8a6d151506060c08061192a06e65328ce715d102be3968375015e201400f86388303468c03093330ea61c7c0c081b9182a10c485b8acc83734ccc3a991f516a24064570418194be05be6188a0e82bb30c44604141982a25da096c96713f6339c4c0412796520e2c1e4412598622bda055c151091d02a685586f0814b321c6188ade81273f6473c40618a9601462ab805080bf0efc1e18df5105e05c441a8c6080a302ac2fc83171bca15ac052831700a2017c293886f0249017e02883c3014a0c5c03080ab0bce17ac505805f06d2091c054856b0b8a049c2538d210b7616fc4378092824f014418b80a500c202ac2f385eb1416017c2f9875323ea2efc57b8a6f238a277a049c12906d2179c2fc81d90b8211fc0a088471cae0c34180815c80bf05c46fa812d106a024c63083bf105d01460528c7b015601841b4856b0bce0c5c2e28171183635bc02880931a8e006c093816f0302036403f805e80a3029405483170bd602ac03085e71836219c8228adf097e17142b58d6f05b60da412381b906d6014430c8c8b138e412c86d4051898e084470084cb1086164c028860a837302ac0308e830ae202942f590450be61d4c3998c8b191230dc28281bf0aca2eec11b8a66815702ac18b40a58862468c2b580a500c21c4c16d83690152102c293821d09ea16f48928bf3109e179c3b98369156e036427c823b067a1d2476f81b888170c5c05285c50ad601842f38ab70e2617e46f280a92392481c2db8b1305a613e425385f30ea6102c2f987530e6647d45f98c7f0a0a119c2b88e830b2e0cf415581b888cf159452d8add204208dc4cc440b919647d4530902113990e2e0938a94814b029418bc31708ce21bc2b5838b0f8a149c284840a87170c5c030838b08ce21bc0ad8467062e04fc4974467a3460c5a0adc3c3077e11fc2f385f90b8a20bc29085c0828303040a08fdd02b510166578c5c87171014253838b062e04fc49c438ba6661d6435083170aae1014253813f07151016202846712851016233825b0bda1d6435085570809119e18b825b0bda1d64350855707161196259813e881724bc091c1231a211016486893f127a202c493438b881624d218bc061062e0c5618a8918862f246412d80a9062e17bc3a8919d094e1014232838b0aae05da232c55717e110162ab8118871721ac404431784b617b43ac86a10aae247c48e8923120e202c48a43158812245a189c3db06170ae45228f76824b16ec092848c8153155c05442c1863a1aa2054c061015205ae38583630b261992054c5eb001a02a209fcd971aa21f7c1d287a08153018405484a7058204fc2a5831d0ad60c4c18a838502d6164c60b83bf242205840b181410f42139c1858d1508ca200a18acbdf125d0c4e2f5800d00c20c5405482c12346129c4488d97125d0c2e430878c858f0cdc93042c18bd602a4822813fa24a02a603080a90d6202a4055c5eb001902a62a58061027e02a48d1831d0b8a15ac16085270b6a02ac202831285830c741678fdd24220b0423f8485096a30bc1ee892e858345547d28f5d121902a609f82cb015224620b5c38d0c0a149c58a83128153288c054813f0e5a01842b582db058e149c0b5821d0b7a16bc284831308ce0c5c19e830b02920534160430b89ee133c41d892282d7164c38540a9944602a40b5813f0bd60b3c7ee91a882b3133457a84c88153)) (q (ReplayFast.packedGroup 6 0x16442cd822918ce2b545d18c47225644bc2488d908b37164410488d08b23018c8749101220a43940468281015e42422c6c58d0855163e90788670b1b416422e8620817f384c7d68069006615ac293854b1f66163472b86210b1602fc15085931efe3ebc3d88f8b1f260a0c04680af1ecd16367d98e131f5a01a42b585550a4e155c2a5800d0b1a3cbc4088f310e563ebc3d8826322c23e2c7b38ca5011a02ba2c6c4411f55102e471840a8a17297c7ce8ae0862b04a48d183150cd2047e8d1811e862b0c542538d51023d0c562848513062a36ec18b86850e26287218ac8cb18620c52284c50d10951406023801686530ca444944f399a62dac10489e6896b030c060836c896714f46d5411982323272237c5550255119e2f384ee88a749e492a849b08a63f841364465807e01e474380e32129117e82d81cc8853260c4c842578562095a205d1d90f6e3d12204c0c301820db483643e99a060a948ec43e38bc617da1c5c3ef1b56226a135cfcb04d60ff4201917a86ef14ec1f384ee86c317547d4876d10150cc623985fb0b8e3f5480f42cf809e053443e41d1843a416c0e841c7838e0b3a194c1e703c6283218cc12b17dd0c5e6968fef03c6284a18ac8cb03d6258a186c80d0fdd0bfe5a384e91c850bee25891ec85f30cdc1b0838c85bb434486983fd0da90b6e23988be859f45fc6e38596814b02944e342c38252085a14fc0d30b1d08168fa86d30171080e8dc845f09e90726019885e81734cf458389a4808f02e42898047003208e46ea82cb0c960d9c0e486151fa507262b682cb025e44dc0e4862a808f02e42898047003208e433582cb0caa192c2278d8a808f02e414682cb0032192c0ed833d053e323c2e5933323423c6c3a9875108ae1c7c8fa86c71c1627bc4658b5505aa41446d38f69234a147c17d82f9040a080c02380f90a02160439e88570c510a7e14682cb0172192c00c8513066e0cfc02c8bdb01463f4c40084f4851b144c11c428b99ce28aa11cc1f70031077e2f5855a83130a7c2f7416f90e2358438e40b9817201b40ed850c817302e446788c1118a171c03681db1ed223243fe88c28173172c03681db266646943a984ff0e3e47d446588df0a3e369c1db811d123e344449a406d80da018449d806d00c205bc145891b126210244a380b9266505be00c806100da23f205cc751233a1d4c36988c711de0e844048165166624c2036c28b058601b42fc85e703be02e40c4892f127e04fc25385f30f021d4c08e871f02dd062620486db126a17bc6d184ff0311077e0368315051501b6161801904720b3c673850d03be0b6c036828d125a368a146c94b0f46172c68683431ada24a478d91a11f9a065c268828d16750b6e475846511d90b3e00c82c30472241448088e50b9601b46d1423991ee30c4673891f124623a43c787930b9634341a18d6d04723c6c8d08fcd032e19c2161c8c1118a119446140b98b8e23ac476847301721fea036c3b7077601b44a1892f1bee4d52036c2d70586242c36d806d1b590b0e23987df1a221e14253811d0f4e2422145c019002d06fe18b8ade83330eec4c9416f9a8a3442096c5f91b61049e16e8198824b10a46ae410f80ca0ca2085c0bd058502be075828a803304b400c86b1025a0064057856d05961dc4307864b06ce04ba057c0af025a0064085810f023e161c70385890ae220e441e8619024a30c44e38ce717722562092c1bf0f722b7a087c12d0216018400c80af1982381c2c48839107a0cf4092410b815e042c08f8061003202bc0858df3021d042e0968061003202bc085833d066e17e40b785e5024a0b3c61889c70b8e11cc5dc81270e1d049619b8df313d62c0c092816523c602920b7c061003202bc0b782db1b76143216dc337059f232c5508adf07c605948f141bf91960f8c550416f825a2edc0308019015e042c19e8b03024a059419b91e3190d05ae785861a824b17bc3a989dd1795042e703864b0c3a168c2e4810b021e047e09289de821f321c57c8bcb023e3b546c8410b866e20e42c840af825a00646f880af06c62d1c55b883c815f018409680191be21c4c19b85eb02d60b3c0df82db02de0cf41b383650bca16344c4810b01b2204c40184f9014210c42cb84a702aa34648d189b50c0217b449281651b2a1d4c0878b7f015d0b3e6f88337108a13d20b7c3371be205ac38985f9037e0d9c08583eb05b617942c68e531bb213e440184311a32165c8d1812b078a36541ea86010fce33ac2f48115044a08a436a40af9be62be42f687530da626945e04019825a02bc2f5806102d622a40b78c31003105be09680af0bd60184462816b8ee20cd47e98587108a19d42ad40af825a05ac057801902de02bc462416f986222a2057d1a3114a04b400c8061015e166c2e88a0710a63cd454e40af9c0e0064096806102de079c17f858d0c66161c5e28367059e165c41885530c0a04ac27c91a302ae0f1407a83bb015d0bfe2f5806105b710c42ad41bf8c42137c270880311e20e3a0b7c01911963e9c458401980c224ec030812d02de17942c38019126105be030891b0bd63cb42ad412d82de01840df812d19c630c44f9429f9b4606263a98751076e1ef2096c189025a0cd416581671da62a341638d01053e0ddc68c84f2831306fc457812d031206fc49142119a663ab41158e48837f) (q (ReplayFast.packedGroup 6 0x111c31480f100ae439c05793051afe438c0ea8011011e022c87b907b022e0e7a008c00300e6423c39090f50c5203c48738063010641340c990f9088e036c02b80af260a35fc8718011059a43c2057c073000643e413b81cb1b090046039908f0e4243d431480f121ce43e42238083209a064c031837b04f60042041c07300c6423c001862b21f2036c0608d410226050c87882e1010640940b1803b0e4201e487a863b088e18a4078839f21ce43dc047827a8107000c060811302860b846a090f1211e43e40a48e7521f643dc0478445032a43e43bd860f0d02439c05780f11fd9002e00180c3049a095412890ad21c6072c12240038cf643cc34290fb08963df43238fed211e43e407890e700c6020c31580db018202f472c8e5b072a43d422383af21fe0a1c6b8800b0a9e1c048268003007600f413d864f093a409485690f103220424187907b074e21042618174875f43e41ca90f5088e191c7f6868521f6112c7be908f01e2439c041862b018a0ebc1c480030c1e43c430c84f90ca1183e031827b0c1d0ebe87c839521ea111c34290fb08963df43228673075d0e5633d90f3018a0e5233dc44b04bf3df43238fed21f203c487380830c56097c23286450ce635c421990ff21ee0eac29e87d08c8f191c041444ba1f203bc7f686a90cf6112c87a467b81de3fb4847868521f6020c87c86cf21e610dc87b83a50a5e41ec0c8867b148605a481281010e0919ee33d867305111c9e24a8705828a4132367c0ef0d7f0a047f646a9887a43ca342c08304c63fb4323d0f9086e43dc21e8af521e518a67f68f7d21f202bc340843d21e616465ca843720f61dd487b426384c643d431590f901b603bc0788f7d04be43cc314827700f200ec81284190b2118a687c826321ea111c31580db10c9150619e837b04f60e44413425f81de3df487a862b01b600fc03c86450ce643e4223862b04bd098e04180c51cb2396c1314281887a43e2131c4130a821d8a10cc4371fd9020e87c80831fda1a4c87c80c5087a40d487940af8c564c145b34083810643d487e821921fa43dc047908f01e2439c03490f90c56098c05790e284c703c407790f901860a0413b82631a1109de7be8eb304ee42b2140c6450ce60a0210cd0f9089218ac06d821908d10a0631590f90892097e06d84688433423c0778f7d21f218ac06d864701e2439c0628287050243fc871842b00660a82041d0fd0106086487b83ab04be3fb4078862884bf43f4041821921ee0eac12f8f7d01e618a6873828708b243fa12fd0f9089218ac06d88650c562d9a10cd0f9089218ac12f8705260a086487380f101e618a47f64219a1f20a1c87f82191c1d097e31590f9086e3fb4078825f21cd020e87c90fd0892020c7f680ef01e2439c3428f7d211e43e431580db0c8f018c3828701260a191c00180788d0b18ac12f90f88107423c04490f921fa1a1432380830d2710dc87b408380c63df4041862e8d0b18ac87c80db0c7610f421b90f321ee18bc2088b8b1ef918ae87c80c507e618ac87d840107f643cc3a390f48c5718ac062868519f243ca342d0f908063df4338c0ef0cd310f47f64665886643da315d0f90f1243d41fa90f301de18ac7f64663829a4132315d0f9018a10dc81a90f68c532d9c7be4591890a164230ac5df1e8a207c30e460f8e020eba2dec6cf0de9029605285bd17ea271c6458bad02fe2b7a2dec5bd15bd173e70e86f48b7b246463d85fb18ca321c05281eb191635245d640a5975a16f42e780a50ea5173e64685ef0b9e31c2052d1f5191a2b7c99681db00c20292305cc31133517262f191388b7b297448c8d650bf631ea2dbcea3108507fe00481ff0d7e00da057c281015d16d667291a3192d095e1a1825683bb0cdc0ee805917b516be071924a8b371a4c09545918a4a0f12256c4910959163e01d854e895b0fdc52386f30cb212b22c6c08d1065117633f925f0e4d0ece1d98b0e87af01640fa43b3876628947f88a1a876727e45128a88869717e404280c50fc20d2a1c1c1db00c10d8e2a591608623175c17b913b23cd0a3e10490190562357a11acacf051e2f941c1831116861c2c2b88363046a311c6248505136e0ecc3548a4b069a2e6a1d9c28f17ca0c4418e8b4286230c44625828f17ca0e0400c43b183b600621a8c35111050a3e1478c45076231342fc83b3149630cc0378908876731245cd89b702ff0ac40bf43b18c120e0e1478c45062200344844311851e1554622428f851e079c4db428f973608d462384fd0fd508d64db8acf0a96311462484ff03ce04ac626879b0aa2312a0bfc1e102fe08d48e2426f8e76330c20383fb1eed09867b890c507fe43220f9c7b10bd20dec06741f187ae2ae20b6c1f303e200d205fc5570ad602fc2938c170b2d02fe2d28596806318cc2fc8609012e15ac2e2858d074a0ecc1d885570a4e00c42aa81db08b61bbc43384c509ca136c1c1898504de46f413080bf06d2179c6e285c105a60a3c0b681511a22411416c85f30ea647d417388c082db0bbc188814d028a04fc8229145205a05b4843428f8fea3a0a05fc01705b100c62b585270b1e07c42ab858d076200c472b86210c3e117415085930b924ba41c180bf086a030414740bf8aaa2a3419280170aae384c05f8515169102fe2b585270a96143c0ed85550aae384c3d880bf1146) (ReplayFast.packedGroup 6 0x1134034808f0006193c13f80d501b2439c23190ff0b1a36d4871409d818201ba039c41900df43cc009c0110025014e00890f70e42014c879404b9742139a008c073211e43e4075801108b602ba008c0db21f2423c0258005204a027400890f50c5e39bc20a907b0dfe3df2008c0db000a00447be837507d6038437b4011a1f201bc8798e870c82195c223806901b6423c07580970006004406c827f01ba088c83d40dd811606442d740dba11e43e407580afa1fa065c0da806f21e6012c34093051d0e3df4057844321e902be03790f30d024c147438f7d257a43f402082f0813b01bc87983f307ea18bc87a408386ea1f2c1f5406f80de01ce0548fec80df012c20c8057000649945c083a51cb60f1c037869e809700140548fed01ba012c039809d21e6104406d407381ce43f487d90f509220374002902501be41ec07d808321e643e4057807281bb039c06e90fc81cf2bd4879809da11e001481280df20f603ec6ce86610139037e06f90fd01c3131437740dfa1f243ec847819701d606d43438673015e1bc206ed0fb000a40947be803b027a43e206dc3a50eee471a057c3fb0a8e43d2054d0f90d5243e434980af0a8e43e484780a91efa104431740af815e43ec87c90f5086e43dc1d2908f086e43dc07082890e0e195c0da8b95032e41ec29790fc815f43e435480af0183000c20d8fdc815f43e40708f7d087a43cc0578b670c8a10dc33990f70182501487a40c1881a18ba057d0f90f12151c349409d800a409407d81910cee05a2041ca470cbe367202dd04d01f209b2020c4910936198c87d4011835a004482640138cca43e2002c013000a43cc02090f880a710cc87c4005a1f2016c0098003000a0e9487b8cf10431001687a80831efa001487d83fb00a603047f64083a1ea001487d83fb0e4e01ce20e823480b743e40298fed086e016a029c0030026205a002c00521f2014c879848500a643cc009800319e222f40398fec800b12e400240538082004e72d8e5900263fb400180530139004e002828121e6004c7be908f21f2020c054c0dd16ce02a4320900d21f9020e27c84f50e421e22009d08f21f2001414090f30106054c87d84f7015e43d41fd84470e0a064c3f48495002619f2057c4110ec1020e06f908e80b7384c87b40118fd2423a002c08321e602bc87d90f900220fcc84780050822051487a904d092a111c0c980130e020a22009d25524f20f7c0098136800b43e4847805b21fa020c879801107e63df4002810d01523fb2002cf7d21f2423c02d90fd010643cc00883f3015200147f640a996ce190432b8590800b3df487c801107e605f483d81910ef61a0433f930524be0e24002816880b743e4008805b209a05147be908f07e602a451e405ba1f2112405790fb0022016c7be80e701b5016e87c808321e600441f9841121ea016c84740db87e6036a073c49303421c5426940db81ce11249fe4083815e43ec87c808321fa423c06d904d028a07047be40db81d6036c83d81010e7d036e020817d0cd1020e84783b7015e43e400880831cb2396c084904d035a05147be84211d0e46fc32087d50cae10cc06d90f710a241ec1d58b1709822e5429c8fed00a620ba084d0f902120102086c003102d04260c990f90ef610f47f6817d08ba41ea057c011015e104c87a40db8d8a1992057c011083202ba06ac003001e0a1487f880121e102be0a4904d211e43e40a98f7d088e03ac00190f3007e3a1c1cb888b0c7618f49829279087a3fb4057907b02fa205a057c2fd0932127c0c9806301d6022c080863f0c4e0b7c28392ef0d361b2414982f680b703ac229867d0fd1010600180408023016c0018011102e1afc879405b80b6004487990f90cd2000c72d818302fa1c8c3a0405b80b6020c25f405ba1f6020c822801121e6000c8d7805b21f236f421990f708b6469c276405ba1fa17ac87d801121e6000c256855121ea0fb41f785f7004203542f1808510a90046001805b015e43d406d90fb021243f424880108213036c04190fb208a02bc87a90f907f608d439383e312a5036e04184bf0aaa0f12008c23507fe0042057c08300b61d0a041d0f9010643ec05780db0006100420390f31efa016c04240db82522432057c08321f643e406d90f30fbe042487a84210e4e02ba084c433238e43da057c08301b643cc1f990fb21f2042487a84171efa02bc743410981b643cc1f9808321f643e438882f081b70fcc04190fb21f2000c24183bd083a103c7be90f501823fb44d9881681832d9c32086570182124487e908f172a41ec21b852f21ed03065b380af8c8219642554083890a43cc87c80030252010640b8668802302147be40038006191c7f64003a1f2002c87e8449000618ac06d80ef01e23df4873908f00c600446a090f107220dec14281b70cfa15040d186751059004687c800b21fa423c07890e701de3df431580db018a41343f486810cfa1a1c98284530ce6119487a8d7121e61cc429e90fe8017002c87990f90ce2002c12f90f2801700447be80ef1fda43e400580730081002e8478003008600447be80ef1fda03cc873800b0df901ce21b83a521ed010e0ca819321e23504826404181de3fb400185b30b7e02f472c8e5b008601048569025021a0b22008c073010605848478083209a064c0398063000643e406d872121ea))))) (q (q (q (ReplayFast.packedGroup 6 0x15440738b048203143c2c1816681cf155407340fd867a220a072c0a501ca2c1406a80fd16120c5446240fd81ca154458240fb8ae6232a072c0fb01ca2c245858ac1119615cc54c805081f71564569855512ee039e5818aed09fa38fc38e8689194202946cf8aa081cb029404e8c9f1189038e0728f7281ab152c581409d81aa2c1404e85511611035604e8b090aaa232c5818051142a08dc2898505013a2c244bb8dbb0dea13ec519871d158215c42b986c70d122c2c06a870b15410276462809d160a038c07385f9013a2c142e68a15119614142f780510ea61d7411b87330d7215942b88c651582005c741833d209225da073c8c50bd602745828a3f01c7038c581409d8a962c0c280854b160628544bb8dbb013a318c56082b100a21154465409d8a9625dc50a8b0302ba2c2a00ac09d18c62c1400a83b7077606fc569409d919613fc584809d1615038e6dd8f68802b005458440d59aea3ad4441405180a203542ab8bca81ab01442ac8bd10c162aba065c1db00d9014605280d501ce2f441c180e717a203ec06a8051019623b464f80e7001a0352065caaf01ce2f445cf899b01c6032c07d8bcd145e10b407e82ab05622e340658aa5058e2f840b982db177d03f62e685ed0ea647d451790210b3e167417687510e1a1d64350935f05de20641168231040e01d45dd83db094214c42528457034208f207dc54b01a9032e0738bd101c6035459185d10bda1d4c8fa80cb00c1039e2aa80d481c70354071855517a1038e5cf84a9177503760f382b1163611c206ac0d517a2037406fcd9f014903765cf8bcb155e2c8c4cd80db8776079c79f8dc281ab2abc3058bca8197076c7928aae819347d46e140c7899605ac23c845881532ca47f1409d87621e6a022cafd103a3bda005c00b0e261554022854b0b6a155c054800b013a2524488894d1256202c39487331e1e248421189bd06c102a605480c18aaa28fa054c713001501160058713008a17ac10640458aae152c06080a900c2076c2f5800b09ea133c26d825b018e05dc022908b0231031e2f68751124624748ce8ac68183002c23988e1015b149403040a98016247c139800b123e11cc03081db0a96149412d8487091a129c08e88628017002c27a405b8ae60d1c3b68d8c805b109421c400b8ad600b405485550aae152c00581af09c20a7c546859701ba037a005c00b264202a47e9854b0ad602b401680dd0aaa16d42ab805a8017152c2ab8555015200b42b584df101e165c2c587ad0c261864085800b130a13e48d185f90ec61bbc2e281d104760b8c060806105b1030629283b502d9002e00b8325054a13cc00540ada642165a054c5550152152c2da80c113ce2bfc66b8505178e0d3453b40a98ad6152c05480ad06ee031c2cb40ad8152005c2a58061005a15ac2e285f909be13847d883690bce13e406c8dc5015a1d2406e8596815b483c216920704760cec2df882f10822fa2054c54b00c200b42b585c509aa02a42fc84df09c203548e68f31015a165c07a84f90c32055c1c840ad8f5a2f1406c870b055102a62ab854b00c217ac0ce8a3f015a10d405480db22ea031e14f9320805b381c2ab85550a96006c01580c7053607d401640c181c603040648e070535032607180c78196031c27785f90b8a1f2c3cc402d819200ac10e802d019646e405e801b010a018444a88690f9e0c4c42440e3818215c406e85552346320a06fc05b0b6903762ab86ef00c2037440885a503fd0376030856b0b8a0374132860681bb018440885c501b60f9c00b853b08ce10b490784ef0c3a113c27c8d6b06760614420848108f9036e37780610a4a17142b58811113a10e206ac4df09c2200a060c57122e902be11b8256815317ec68a81fe80df2e946358a5515ae2704282834c80b70aac267805b00de329c1b08cda813b174c2ec8cbe80df01bc65e405b846a016c6374053915a014c185407d940e25a44a781eb131901e650e89fb151607845884073876638ca038c209000501be67a8c2d171e2f7202dcbed171e2e92029c92b07b62442021c5f900d5010620390c6802725cc0f18a108023259450089a3076610bc4bf40038006423a002c46306e5000e00290250086065c87c80eb036a1a04948800321ea004402d400381523fb400990f3000633c402b92e10672014c72d83a3097a0f22008d0f921ea00443c483fb00dd004600890f7073a4c1495e90f901d60014812807100822ad47be4053a1f2004487b8e0f00e643d41f98043032e0014812841100a63df2039c3f3008643e40cb801121ee0e7400990f3083243ec248807102421bca020c041008501be0a690fa80a700ec1c493070f69010e00890f70086111487c4043808643ec002902521f2014c2c78f7c80a743e400890f71c1e1074054806e808743f40298073008602a43c4806f884a3fb2021c005204a43f404e8f7d0076038c03c863b020e49e4982806f002243dc02990f5089a01a404780a91fda015c021904d01f2064c09a864f015e06a40d7907b21e20d3c03e4043a1fa01bc0548fed00ae0244039823500a643d400890f7089a0e740029025013a3df401d80e300f218ec92a83e10bb24c1403484a7011e000c72c8e5b035a02bc0c88043032a41ec87881111af2200418790ff074e14ac01a81bb0c4603f407f85a1094502be048801121ee) (ReplayFast.packedGroup 6 0x1120a9c5f902d504be621860901fa04bc0be89df036a0c84072810183ce06743bf8100825f054c09787f3100e1eec7a0887482a70c840da412fa0da054c06b80c50b1204bc30a415382a617d40da415382ce054a0dad0431472182407e83f30a260f142a88575005a14520cec3bb152621c466840fd8186033606680fd025615646418f2d198d05f63818e5281fb155c2378c54819b033407e817d008603f42a58c510b9a2b442f58a4d0bde04243a981e123ea4cb45ce417d819a155c07ec17d025624bc358804713c22d949a78af905aa1d4c3a891f50d8e40845388553151a332c07e8bc082fb002c218812a81df002c49840cd82fa0334077819595f2002c57b40ef819a03bc0c4cbc100162efa077c0cd01de002c7968c7c81df033407781db00c23302077c0ef265903360668aad19ce143451681db00da327c5d540cd832a0624673850d03b601b40668c9f014906560c48ce70db617bc3a991f5265a076c0368017019a179c1b48ab7102a1dcc412418995ba0c54461417d8256002c62741019e4a0af2066ca7509fe296c36d81888187033466d80c30ab2315a066c0cd160103be36d92e2819b03bc0668cce81df1b8428640c393d2030c66d80ef199e30c458040ef81860fcc006893881cf082406481e7045d030e4f480c316da03346678ca90aa23354650872901922c02066c00b1991030e4be8cc8805f179c2f2821f018600bc34540c38bce1794347838e811f138c2728802811b040400a408b848e0924061903681132e944508bec80130024044875310ae023c004808b011a1c7c36980cd076e145c2ce83331041033607388e10199039e004847310e503364408009811e00246828735268e021a047c08f011a02243a986d30e66039c1e780cd0a0a159a073c0890ea61b4c2a587f70e8a206a066c8cb0e8a2082044c009010f02b42f94009810e00243cb4087810e00243d587130f39021e0da8009011e02343d280870dae1a8c6828569033a1e7a043c00901ce022c0468787112e1e2a004c009010e0224355868d00160652044c009019a1f8c04380e7106e0224005888f1c6a1f32066c00910b2002443b85fb05b22e4a043c8850013039c85d808d0116021c0048089105a221c02887d9112e1b5c0d885551b760962043c0090b8617e42ef81bb208203340be8779054e1a5404380930855021e1b5808701b20bbc045808d0d8241fc07780f106060c0436f417d819a06ec00485df0b86022c046817d037e0c8483f41bf8bf2024c82c417d8bbe1a52066c5df00121a540dd817d0d8a1de415381a7019a0db20bed04102fa1d6c05241bb837606fc0d380a506ae42220dfc0090bbe022c047808d037d06ee00485df0116023c04681bb037f1a5484041bb8ef20f5484480a4819b022404683211fe500266b284d7019a17ec0dd86530496002406b92e88377135c913808f011a36cc74486491aee3a4a073c0e7036a06de25d8166836b22643ff81b5111e341439c86b70e8a208a0dac00b01cf039c43641a382ce12dc052419d8a9a0f3a0cac88f1a0a2262073c8850f3a039c0ca87d901160234028884d03c21efa0cac5fb1ac906466738014830b0d7c597412f86ce0b2c2b6812e82c3058400a4183a6ae09f20bbc325087105d616e86d508060fe20b9c2e7002905b609e80e480df01bc2da413fa1b243541fa90dc802704fc0098aee827f079c09f41678646059a0b4c5ff0695059e0b390bb01cd059e2fb85b102ce42ec0b64167a3da46bc0b985590aaa059c08385e1242216620b3c5f70b5a05ac2f08559242247b48d7817302ea05a427e8513076e059c0fb807d0a361c943598b3904de2c720bac2d502d213f41db816705d21b0c348851682e7305c60987e1072105a62fb85b1217605a40b6c487014905a685d816902ce17848f683b702da15545b88cdd14fa0b540f5852282db17dc2d6816b8b862b920b4c5e101ce468c571416782ce42ec0524167823a17dc2d8848882c7002c0fb413f83c229a2056c4a709f202b449780ad094e04fc05240ad814a129c12080a5094e058c2028129091e0edc36d8da3015a23fa0b1c0a51bba40ac66286db076e368c6604161a67a01420aec7ad01b2187414c859681a30344184822b0452406a0a9c5df18a505262c991d9053218520a2c5750a29050e16a908d06923b0c1128310827b4cb40284137a08210aa099c4fd1b86079c3c141278562078c2e741218b7a412201bc31f006d046610a812682270ce40f741118bba04ca086c109217626ea085c555020d04264b7810b03b604244e0410b937e2704030812b020e270c27f85cb2666368c3a98751076e26d44b787bd132904262868107001626ea083cd25187103567668b7480d70b2c2a580d500d617e41b88ed081ab155406a82cb0c96250206ac54b01aa173400a8a8d067a22dc46c8b19053a4142080cd9100a1035600a8b710702018200ac0e71612039400a8107008e035200ac10101ce039408580150211042e0738b0901ca011c084c557160504060738b09020e03940238b03021202740808a8c8213039c072809d066a1d5a080c0e501ce2c24083804716060064292809d160a25dc550820902022b4c165856d066a042413c8a8f084a03141f7811482130cf4550823300a237041968882820f0274072831d1da5039e4bb855915a6)) (q (ReplayFast.packedGroup 6 0x3f648d5402f811a01ac046800b00a600bc4974053805e0234030842d066e014c2e285f911f60f5c094845e80a70234005808d00a6029204dc267003102360178609011a0fcc07e408f9b760312046c1df0b0e3f4c11c402f805e02ec047809b0caa023430981fd00d90236056809b005e1c2c0238df30caa1c4c6dd808c81371c4c052408f8176026c703808e813702ec01786b1066e138c389864b0726026c38c82390586029205dc713017605941a080a4817702ec05f85a3146d02fe05f80bb1c86011c01787130c3e186c49d85891c020cf4023802f0e32028c10b811d04362c942e882d50bde1d4c8fa879105d502fe389801481771c4c0178e43008e031c0b28e53017603342b880be819b00bc72180c702ca011c3898621015a0cf42f68bcb0ea61b4c4d2832f1545031e06384c8817f337453d8cdf00a237046ed404388e60292017c713014a010c017404f80d602fc0ed800b009e0334043404f819e034c048804e81a7002c2aa8940819f002c0358555018202fc2a5894103b632ec066c75323ea05b2064c4b30b2d031609e801480bf179c02f40bf8aaa2a9c2aa806100162502035c77100d602fc0628185058103162b782cb0b2e010c1b140bf8ade0b2c2cb804301820cd40628a8f0542007c932818280d7002c0354091993e00c203ac075196a2bc404889d90ab208d4656897d017d02465788075196a02442da8075196a021c3a9871f1c1632e205fc0db16bd02460f389d880eb002c656406f814a269c0058bf700de079c55d406f80de2ff404387530e3e002c5fb809110e22fe2037c06f0ab22f8a037c00b17ee269c04880bf12fa2fe459882091576079c2ed824d09fa20a403780e701922ffc03a86990d921ca411691db1aea0a1c1aa857d020102fe0058bf714762aec05a8bfd01222fe44d386f50e4a1acc80c897d166102d65fb8a3b01222fe46e889a6812b1d4c04340919576152c5fb8b870aa22ff4043875323ea4cb40f389a680df13f42ed80c90d921ca48ed8eb51ae9017e1b58de11cad0156018804f80160292018c55701a61554029802f0ad617e42e2854b07163c5c01881ff00be0cc42cb81c7019a013c0e68055020a02ac08283eb087101566f5848100aa0fac0ab82cf02ed015618685150bd204540a7832518420a0c06785b907520bbc0c981d1000a05ec135404f9bd618240fa86dd00aa013c082830d0a2a17a408a814f064a0a0c3fa85b905de063c1b580f9026a1ec40f980b480bf15ac2a5802f07163c5c01881ff01a6155403085270f8a16ec387805f012201bc62a40919bea048a037c59722fe01bc1f5814d02ae20fc0bb406f82ea17a408a82251159017e2dd8486806300bc78b856b0a960e2c2aa80d300a6002c1e183bf10b60184048803100be389469e8cc680bf152c2b5838b10b60184290800b00be02fc2b8806f0b6a2a044f880e5183e32c40f081a680bf01842da805f039e317c54089f10cf23ca437583ff05623fdc88d82532189017e0308095021a3acc192891100be315204ac09515e629ac4ed8c0903c20ac4130409587b60c2c4f840918b6a216c01580950052024405e88490f9e1f9443480dd18260f6c15c8f28806317e402985c508fe15542a5885b00c200bc0ad8a790a96002c01840d380a600bc2b5800b0b263c5c14d83e70a76187430d84e9053211cc5ef84cd067639ac1b6870f02b61222029c56b0bca00bc2f380170bbe002c5ae8031864a0354001402f81ae0f041e1856b025a002c2fc85c50a961554290885b00c200bc2d885bf08e6034c3af87a903b2088438582ff0b262a92017c54b0aaa035c1e0885b00c215ac096893701ae14841e0854b0aaa216c03092110ad604b41df8bdf1b96045c0188d31005e184c05f40318ad63a341c28030805f37d42da8d311bde023c30b802f00a5045e1df8dcb18c2306c08b903502f1035e2b5812d01ae11cc6888d351e061e820ffc475064d035e2b5812d001624ba069c0d301ae0d942c58cd883df07dc03641d585162aaa004c00904e10746004823c83970024925400f8012003a087c009021d07060049250837f002415641bb801239ea0dac0091b0d0676004865a82a70024911410180124a1a071c4630c32194206ec35d043901c61dd8acc8083144c08081f70aa20c5c020860902a6040414d853b07ce03f42ef807101ba16540ae80f301c503762ef85950bea0574079826e80e3182407e83f30ae901060a981010c1203f4289855100e22afc50981f7062e1bec4ba872505621a74020823080e306740808609062e037407e807110e21c94359851303ee15440a983f30aea3c9c59a898b034e2d620cec35b0339069e15883db2189067630480fd07e61544080831701ba01c42ba851303ee054c6b981a7033a43620d3c1010a2618240fb83171ae603f41f9855101ba01c42ba81530bea432c0cec3db13a60ac460040718bbe01c418285f51bc628e405240718c1204044ad83170a2607dc06e84fd01fa15441f48a21019201c42ed80e704121ca42fa853507fe42d206ec55115f6054c080860901fa144c6088a7303d607dc4f180dd056201060208d7282fb07ac7a141538bbe054c8fe80a482a7177c85c4149834e06a43bc412f8bea1452080c1530c1204bc2e185f90f9615b407e897d0aa205242cb8571114e040454f8afb0776) (q (ReplayFast.packedGroup 6 0x35e06a80d307e6035c20c814f1d763b2c7628e0907723a1a06bc00101aa3d3c06983f300e63c447648f1d0892051c6cd846925f62ad206ac01300e633fc09c8d3281a701cc00086010b2e170c2e384b301a603dc69940d3804e170c2e380f707c9033e7738eed07fa348a066c0011d52027e2198ea4802701cc00086010b2e15c400981db013e03342e185c5196e16a465e85630846131c65340cd8b8a171c63985c7019a172c84f8c74819b171c0468c78813f000430085970b8a004c0e480af03ee093431285710b86171c04f8d371d6239cc11489cf0b8e02343f689d0813f01940d0849b013d02be230874a813f000477c8ea11a4e399404f8449050608a40a9401380e6000430085970ae2171430185c30b8e004c057805d0a7e073c05b8275019a0ecc04680790486126c750822b1a4d0336725849b1c7902be2e185c7139e000430085970ae204c405780cd0b8e023412d85ed0eb21a844e589d109fa090c24d8530819b17142e389c8815f000430085970ae217142e385870a7e27242e185c7139e168c2d585c70a020c6c19e921313a1004e00086010b2e171c009853f00ba2712009c5c7138a00042e185c50ab6019403986010b2e180c02e81cf016e09d405784190026342c7228e4b1c5e38ac71e8e3b1e9e06842248d7f257a0bc2009c5c5002502be0008210813f00047a780ed1a2d01ce253807281331abc6db4081811a3b941078cbb23ee070a039c5c709e2029202ec05d00e6342c1148e2680e708ac09d405d8002345c71782271ca901260578d230092342a011c05d0b8a171c29b40018b2602042e285c30ab6027c04c8081004e17142d385a30b86171c00081f700e615241e8862f004634ec6978d0b1a1e34ac22883b300ce0a440de808d14b201e46998d1b0b96053c0aa86a719fe341c67d8399009203e407581930381008e2e281f70102170c0798fdf084a021401091b900460f9c11c83b280e702042e28001052e151406680f304ba0b4411c831d00e503362e2809f0102009c2e38d2f1a4e0fd4718409f8102033431785c50b86171c00081f7013e0f1401183b300da10e4052860321820632066c081004e17142e380cd078a3d32066c081004e17142e383fd0b0902662e2824d03ee0262057c03f007a38ea04cc099049a020401385c50c06170c2e380af182e10946ad8d6311aa1004036819b1acd02be1268099015e02042e285c30b26156c2d385a319ee342c1d980cd0a920a5c11c8764819b34bc040862f0e1234ac063c4331a4502be04080270b8a171c04f8d630806401204fc0810b8a170c2c9855b0b8e027c72280af0a8a1c247368eed044e26d2057c081004e17142e385f0813f03c404080270b8a169c2d186030b8e0ff42018407015e3d342a4809f00ae0a5c1e5876500663af41c38b970c7102be07880810b86171c3848eef25c212fc01082028133026412680c7015e10fc76240c78b8e02e627c80a4815f02042e185c70b8a180c0aa818d078a01b41d988d51c7502262e380a48103171c21880a4806317142e180311d6d01ce2e285c303ee01ca018c0810a0202c2013c031018e06dc05c80af17d630ec05780d31746022452980af004e34a42fd8c508113033c1a180890199034e057890e819f02bc01880b908de31a2066c0af01722b52063c0310aa202bc62d40bb86921b243728769239604441be86e91b1a0a4407484d1039502be05780bb01fa031c01380310bf61d0419c8912818f11bc01840bb8176015409540bb818e02bc52b8ad905de02ea063c0af0062031c2378b4a818f0434057803108de00c456c8133021502be06380af004e00c450680cd1bda17ec56840cd818e04340188ab90aaa041c0f880fb0ba636bc0b78ebf0ed608943688532818f02bc06380cd11ce00c46b285fb173903360188555020e0b5c0868e8103ce1eba063c0310aaa041c51482d7021a0ca43d78e80815f02bc05d80310aaa041c08686f50e3a1a340188555020e2aa42bb88ca817700c42aa8107021a1bd439286b3238a2c742f180bb170a42e406f40bb8dea1c94359902105a600c40908127067a08042e440af821a00c408586f502661c7436383511551009e05780310aaa009c46580b915aa15cc28280bb157215b45068107021a0ca42b1843b0e2d02e62a88030815f18142fe80310172031c28980af01760c64289812b14ae31b4086817f174d02be08680c7065202ec05780cd137200c2066c0bb149201bc61e81d3173102be5278c5d17ce02bc5cf40bb80620c8c05d40c78c0a00c42fe8fd08177181484b40b9a04e041a018c0310176031c08380870ea61c7c05c88cb1c8e468c03840b98062031c05c8106818f002c05dc0bb020e00c4043875323ea2b4c0308903173d02ee6d28030817330c408440a3868602e2018c03118a90226352810c80632b5c62f80a314aa00c408381eb174a4cb48fa86e50d7a4bc416b812b18de244405d8089021102ee0518a55109230fc23984dd167a31ac41e833d0fad00c648880a30016003401880a4814715b42fd89110672193461f404f809e0152046c0a5018e02340438753019a0da455b80bb0ee6002c2fc833902261f2c19f800101b2016405181fa819b002c3898add18fa2c6c52d40c78e26245a05fc4b9084102ee05287130bbe320c2f3808d805e005a029c5bf177a) (ReplayFast.packedGroup 6 0x20c4d4408b83ce1c7c7058c068107301403a80831812021c3a9871f1d01020e03a8c050026020c03784b10fbe02261db86ec81070474446806e81031c4c00940018002024a03dc001113d01e600080a880ef000404140738002075a031c0010759017e0008d6e80bb0004151405b80024732025c0010f9501260008124808f000459440418002321201ec00106a500ee00085c0805f007c0108510802f00bc00b403781d2054a017c2390047000419a856d1ade004e0098555006e00ec607803b006e26ac037802f007600dc59a80130046422455f855108d61ad46084037806e068c0094037a176004a017c0130aaa011c56e803d004e011c57c802f0026008c020803717b21c9435982fb1946023a023c0130082011c5d582fb177d011e0238c7d0082004c17d8cc0808f004c011803d008200dc01383bb132605ac7f7402f802600bc01e80270aa2332c57d8bc313c6079c0cc4037863e059c19b80370bfe18d41c640418076004c4be8c0c807b1564009403b807a00ec0ca403d807a004c01d8a9f12fa00ec00a403d807a004c02080c3008e016c01d88ca808f011c01d8afa808f1544009403d92ea00ee023803d002600ec02080c3062e00cc842874f211a1be4074819708ae0a1c03281ca808f004c01d8041018600f41a482ef06f2008c6b2836f0ab205a41a2403d802600f401fc97d01bd00f65b191a3169900ee00985550076004c2aa8c7c80670b541a480b2805f1554009c0230066004c061808d012200bc01dd1a3198100be00980fd006600bc2e685ef0ea61c7c5ec402f8046004c0618033011a0c540118013018600cc0468c9f012200bc57c8c0f14e2332c04386330ea61d7419e91f50da61ae41be87551781004e0198023002600ec60a831515b900ee3048023147e004c01d8189046e00cc0178c0f1a1a2be2009c0131756468c5df4013805e004c5f991a31819004e019802300260ce401d80870eba1ae43a8919d0ea61b4c8fa8d6d07b22a6440480a3032e0a1c07485790fe2072a009c03314de002c0098a7080773204019811f0046182451f8ccc80733cb4013402f807200cc01780470302008a01cc033051a00ba009c0870ea61c7c28983171c16004c0b8402f806600bc01c8a3f004500e6019802f0186008c19b803926661d4c5468bc1067a081457c4039847200ce64191a3198d00c635e919d10d61ba2011c92f001624c446188a7004624dc2a88933125e25f409988d68047245c4978023010e1d4c03681db118647d438f8ee905ce04742ce851d1411008e077892e802729d460a8ccc800f059c25d81a2800b1a0c336819d0376019c17a400381d2065c0a9400180c6000c00085c702ae02e2001c089000213e420f80031d7a14f43b184f48007000427c841f004e3b142e285c707ea281475d4001800a004c00086010b52165c00384cd000618640d79320800716a40028007099a004c00086010b2e118c03980330b56180c2e1838f086213a402581ad00be403c1928e991d6e000c04c8e08800f000403980230c02165c0098619012e118c00384e50b16036401980af0b4616ac30185c301ea0e3c08d84210476403c1928ebb1d323adc1318e09007e0dec03b4023800218042cb80730026008c21880e28047008c00980010c0200cc2d185ab0c06170c159838f035a0c6c19280308047001c03980af000a16a40ac80be800f004c03980070862139a003c42300260004300859708c615c401985c50c06170c2e3808d27d20724679805d04ea27e450083b30ac5001600980e1002606a40008601000a165c00380f50046001401c803300760124064824d011500ee002801303524c5c00980010c02165c07a8006807317142e38e9b006601741db8005046601cc2a980130002171c30085970ae2118c01c808d0c61008e0028033046601cc2a98013000217142e3860100460edc2cb857108c618c404680391d36017201cc5c50b8628046f389f8804700ec695400580c615c40028d2b0072008c01dc0c71a5d00e600984cf0002180c3008d0b04ea01e2002c09f0c0601cc2a980130c02018c0028571099e00040118275007201e47174039802606a401c807b016d00e601d8039007a352c34b8d7a80f70a0c00086030c0209d4019805d00e610647a781650aa60fcc00984cf0b8a170c2e3807b0c76499c27c8079002202044bb40b78066017403983f31cba39441428e27007a093c15d409f80e602bc01985530026018c00281a902ca00040668f4f0842027c06780b71cc1033e019807307e617142d185ab0b8608a4141896d09d6093432186bb057e0de4008823b002d027e0008ea9013e3a7a066c03b007e00e46c786971ab5018e00086010b2d00ce057807307e6004c26780010b8a180c2e386010b2e154c312857122fe2d740e78275003e00cc03c8d0b1c8a38bc71e8db91c5638cc0318447060e0c046d48e37033e35fc98283cd1fe901e62e285c30b8e0ecc04687ed00f1032603983f30002032474f896d1cc1032603983f3019a25b405bce69086639b2057c073000217142e386010b2e02bc05b81c900ba10c44e3407380e6032469380272006348c1fa8d2e80e701cc064c0010c020322039c02700e6100c43c4073804e17142e383c5019d004e00980730002034c1f980d51e9e035c6e48dcf1b9a112420c82131b7d)))) (q (q (ReplayFast.packedGroup 6 0x36000800c80570d2437280bb06fd007600e80b88053429401c401d818e17ec06180bf016602dc005801903c601b425780270776264c03540018002007404080de803b007402a803c803b15b400e833901390076000808101be02fa00dc8db115608244a24001809e177c040801b000217e40478555005600742048559004e15d4042808d0bf200a2015c04f1472013c25b804f0bbe0004040802d20da06ac3bc91c1011e15642ba801b0aaa00d42fc8fdd005500b6027802d003612d42ac8555005e11dc23a82c500763f7404c85608077023c2ac8575006b02ac01d402f809e00b404785590aea00bc2458151007500be02785df003612d42ac85550bf23f745a082c5005701e42b0401b809e059c25b801a8053011c1e5401b8002013c2ef807300361f4c2aa81670bea10941e284388037013c2aa8073078a009c04781670bea0512000c04f0ab2013c0008029009e177c0158167081617dc04780010aea014c2aa804923b200d4021801b0b3600bc3d64043a112261a017c1f7004e17e4212807f029601ec4a8808b005e01f4179887e806b013c015804923b2014c2aa81f702ce102c0478575008611ec23c84731d46006c2cd803500fe1eb2024c04f0bbe00ac0b3871b00a615540fb840b011e00042ba80270086306c7b784b502ba1814024847307aa16dc1e2859b0116062c0e24049899a01240af859b084a0134042402d896e013a015c04f096e013c2aa808f00020f142ba80270bea00b409740298292139426540018bbe17e400081368037013c2aa83c50bbe023c2fc802b003600a405e82e500c6009c042808c80e71564027405380e6013c2ef8555011e327c2398d5500922acc264805318c101ce04080a48087013c2ef8081008601ca046c12f0209013e027808d019a0322046c019011e032c8058081002a00640548dc3011902a604080a8811b4cb4046408f8aa2033c2a5803d8192006401e8e0b0e4a1acc040808e819f1544066c0810bf2029465180be8183005410d8050816703045c940af818202ca04fc09f0025006600c80ae8023006400840cb803216d2064c0190765031e00c8936818b006446a40c380322482060c01905b102fe00c89408173006445640b7803222ea05ac01915cd02a600c89f081470064531409b80322a02049c0191939023600c8b2a810f00645da406d803223ca035c0191199018600c89ce8073004c00c80a90071017e00c8c9a807300644658a9100be02bc0f58bdd265a1b0c3488a0100c2006485b80391935018600c8ce880bf017c01e80c080bf00644a4403d8032020467440198bd600f400c805f0126029202fc0b7007b002c00cc03d003207ba01ec56d0032017c036806104ca19ac0e4803d1d1a11cc69f406180d6246a02fc56d00be006401ec06b12610066009806b00c200f400c85fb0096026c19b808d010e468c5d74087810e1d7435c8751233a1d4c8fa806b01460f6454c913d1012228415782b708ae065c3ed81ca811b33bc5458bd7011a309a04dc0192346026a051c06b14824714561409b8bf6012c04387530da647d401e806b01362ebc64a806b016a028c570409b8bf6012c11c4019817200f40358ce300a24ccc3a987510da6467400c8c19014a026c00a40b983b6021c3a991f5018902360bf8b10807b0234043875323ea013c05c8c9f007902e604691a3016f021c3a991f501960312030c0b700c201ac455406180d6018405b8979017226b403580870ea61b4c4fb80bf067226744af82d7046e455c04089fa817f01ac04387530da647d4009871313f6028c4ce40b9816e018400b8238816f002c030c06b13d6021c3a991f500c2076c062406b816e01ac056c473002501ae05b80bf00da04a405680b700d602fc03683390172021c3a986d323ea1c7c24683b71c8e232c0f389b113de004c3898a030146268205fc1db015b02b428440b9816e006404387530e3e076c28f83b70776009c3c285190b3a47d40b940b7810e1d4c38f80b903b6382c05b806b0da647d4046806f02820ce48ac817101462eca05cc01300d601b404fc339013d02de011806a816715b404ec05f002501ae146806a81370e844048165099e02561a0801280d701ac04a831514560c540598095014a01bc04d8a64812b02cc04a819116360272059c09523ea144c01ec5eb00261c4c01e8160813b468c574806f03aa026e1a181b880d7144c0f7403d8e260274028811d00d602340438d110ea60edc38f91f50da64cb404d8a7b19be38b40b2803c813707ac7238a7e80d7014404e8ce9150230d4057403d87ba344200bc3372176468c218806b0166235400b8019063a498417c809b04d200f2059c06b0862468c1e2804b03ba10941f840af99c2468c64940a985b2027e2b6805e8133120c39b40979aa2004a048c3bb004d022e09f808b21a60fdc86b408b87f61004868403b820a1084013402f8f8600bc88483f7221900be1fd8401220d007600f801d004200bc172847d0075020e6018abd0122020c2a8808a81231554045c8f901321d4c03780971816022c0488c0481172af404589a8812f025c04c87530e3e009c04f8c0521da301a04fc609012e003204cc0871811025e6048095012e01bc81583b70aae301438f8e47180d025e6048557180a021c3a991f50e3e2af403681db15d5024e0488a3e8107) (q (ReplayFast.packedGroup 5 0x353c16a86d90206109c15a800f1762068424b81b4801f064c087800e80a715fc2be801900ce0d24373876b06fe0df437482b5009b065c0e5404186920b5436486370d9647d4977876f0dce3c9421380ff0dd20dfc1be81e9032e0ad40df81c10cce11b4269401f86920b540d991cb003e0c4436581970dce0df415a87c10395006616a85730ae2006401583491fd21b2c373837d05560034543856d0b2d00ae006805280330064006804c803300ac00c403786fe00dc1be402b86920b542be857f0ba600343e080032396353c296802d092e4bbc015402d976200dc7614009805a174c1a4803109fa0b542be857f007e019c104820b0006353c020874f1d860df40f681a10dca1c7c8fa92ef05d203fc00440418afa00b42e98349006215fc01f80670412000c6a780371762068416a837f0dca47d417484fd25de03fc019871f03da082c004c0090736145a01bc193006d000e31b86cb0ede1b9c308837f00060df201fc4fd05aa0d242e9801f05ee0c440cb86c90d9a1b2c8fa86a10dce370c29a837d00d200da018c4fd02f9007600e8030805300940144027804e0a54020400b807e002a003c00703c90176003842880b7001c3a64059800e02c202bc007014d0156844800a80a7001c612404f800e30a2026c00713590126003806e808f001c1b74043800e2b12020c007159500f600389b08077001c6114039800e26ba01ac007184d00be0038b90805300a4052402d800e020a014d0bb0015009e0038a9712d5008e00080228043008401284f91285009625b800a804300840054023801622bc4e88021815a422200ec4bb0015006600689d6800f001c005401785ae0b5459640158aa2002a008c559001500362aa800b803a003400580ad002202bc00e870f076e0052008d1a30017029400e8021066e002c011801903ee032400b80251afa0d640c3805b07d60594008859509ea192c06883d50082150c02e4025a182006600c80210046058c0524019814a002c0178021002e008c00c80b501463c4c36181b100723d6c86680c3087a37a4012402180de000400e8087012602d416b8343013e028c0d98060801b155c006401f85aa175c59340158136006400a805103d60b5c0144017836e00740058017066e04741ac818709ea00b41c9864b006a01dc6f891a30076007c010805700b2028432990591002475c02f8431018a080c06490d30abe009c868403b866e04741ac801709ea00b41c9864b25c2000418e87e0806b06a400585fd24124c9c6bb81f918560f4c2cb402d866e061c0d48df1005a200a017c0af0191009e1fe802680271324009402d89b2004a004c0650011) (ReplayFast.packedGroup 4 0xa40078003161a27d4676800f007622245ea857b0286115c1a480130dca0df41bf80e90099004e26785d70da60e845e981650aba004c235832a800700a42eb800f003a093401587c712f600e416a834913fa287c2bd85790006353c8e58037005a267c37286e30c5a1b4c24b811880570074014800f00560d240028609008e232402583450bfe00441a5402b849a003c304804305aa370c0f386c30d7a1a448ce92f11a9a146402b802f0a06479c11f8bd2803b003c014801d0056010c16a800f1a9a013a015c00f000a286433786e50e3e1ab471a88cb03c6110454940058692003c16a8dc303ce050c35e80330e9e115c3638197050e03a40028d4d0b0100764bd803912c23c9c00e89ec8053003c00a801996a602b402a88dc801f00342b98009001600a44c78b5511962dec0568097090e0474044400981f615f42bf85d305aa003c27e801900560d2401f806704120022015c00f00561ad42b9803c805700a400782d50ae611ac0248489090e04741db8e4d1b2600f200fc025012d00260018d4f005a00dc37292ef092e002200cc031001f15cc015800d00320b542be857f0ba6007c033852d041601046a7805323a61b64792842703d2003c76184970342040c32e400f8032174c2bf857d003e014c8e98f2503d2019c296820b0082))) (q (ReplayFast.packedGroup 3 0x2eba008c013001e000c2e980171d02004438e919d2432183200bc0070026000c4528017013e3d7a00bc0070092003c2e981a5132d004e003800300460004099800b16ad004600380a48007001c4b88007000600345704003800e0004574800b0a26000c0038011002a01c457180451535002602480078002002c0088009002a015c006805909fa009c003805b0bb2024428b871d0e4a1a243598531001e005c17381e700b9002600991a300a22d6c659800d002a32ac03a84fd00121cbc4ea4013a346004c01291a3012a025c0b2811d0181004e26780210baa18443b491f502c2047400f400583ce00148424003802a) (q (ReplayFast.packedGroup 2 0x240078007000200440058013000a0062003c0071921004e00389ca8023001c64c400f800e0124006800b0006004429480130036236c16a800f0002251a007c00f10f5004e04f800b0026008c0088003001a00045458035051e2df2009c0110006004c0038011001a142a009c0070092003c2e981a5001a) (ReplayFast.packedGroup 0 0x680150006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36154 : (runProg 6 (evenMask 217) (s36154,get4 s36154 0) p36154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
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
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h64 h76 h80 h84 h90 h93 h102 h104 h107 h116 h117 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u38 Z2356 38) 46) 62)
  have u48 := (R u62 (R u46 (R u38 Z2362 38) 46) 62)
  have u42 := (R u62 (R u46 (R u38 Z2365 38) 46) 62)
  have u14 := (R u62 (R u46 (R u38 Z2368 38) 46) 62)
  have good : Claims4 f s36154 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4319,(R Z7004 u104 104),(R u1 Z3 1)⟩,⟨Z917,(R (R Z5188 u84 84) u117 117),Z917,Z917⟩,⟨Z1829,(R (R Z5617 u45 45) u107 107),Z1829,Z1829⟩,⟨(R u126 Z3204 126),(R Z6300 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4659 u48 48) u117 117),Z7337,(R u76 Z182 76)⟩,⟨(R u7 Z1132 7),(R Z5296 u48 48),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2166,(R (R (R Z5764 u42 42) u45 45) u117 117),Z2166,Z2166⟩,⟨Z3471,Z6460,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4987 u14 14) u117 117),(R Z7600 u104 104),(R u1 Z398 1)⟩,⟨Z1372,(R (R Z5396 u45 45) u90 90),Z1372,Z1372⟩,⟨(R u57 Z2515 57),Z5964,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3689,Z6650,Z3689,Z3689⟩⟩,⟨⟨Z686,(R (R Z5087 u84 84) u90 90),(R Z7818 u104 104),Z686⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5505 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2848 u56 56),Z6120,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R Z4056 u14 14),Z6810,(R Z4056 u14 14),(R Z4056 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4407 u93 93) u117 117),(R Z7090 u104 104),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),(R Z5214 u45 45),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1866 u104 104),(R Z5637 u48 48),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z3261 u128 128),(R Z6340 u80 80),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z284,(R (R (R Z4905 u14 14) u84 84) u90 90),(R (R Z7463 u80 80) u104 104),Z284⟩,⟨(R u71 Z1171 71),(R (R Z5320 u48 48) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2210,(R (R Z5790 u45 45) u107 107),Z2210,Z2210⟩,⟨Z3519,Z6506,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5019 u14 14) u42 42),(R Z7648 u28 28),(R u76 Z467 76)⟩,⟨(R u76 Z1430 76),(R (R Z5423 u45 45) u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u116 Z2589 116),Z5996,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3778,Z6700,Z3778,Z3778⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1678 1),(R Z5526 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6168,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4103 u14 14),(R Z6841 u28 28),(R Z4103 u14 14),(R Z4103 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4490,(R Z7183 u104 104),(R u1 Z40 1)⟩,⟨Z1049,Z5241,Z1049,Z1049⟩,⟨(R u46 (R u38 Z1942 38) 46),(R Z5671 u42 42),(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨Z3355,Z6378,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4942 u14 14) u42 42) u90 90),Z7513,(R u71 Z320 71)⟩,⟨(R Z1208 u56 56),(R (R Z5345 u48 48) u90 90),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2332,(R (R Z5817 u45 45) u48 48),Z2332,Z2332⟩,⟨Z3566,(R Z6546 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5040 u14 14) u48 48),(R Z7734 u28 28),(R u76 Z525 76)⟩,⟨Z1555,Z5442,Z1555,Z1555⟩,⟨(R u116 Z2647 116),Z6034,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3824,Z6739,Z3824,Z3824⟩⟩,⟨⟨(R u1 Z823 1),(R Z5136 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1752,(R (R Z5560 u45 45) u93 93),Z1752,Z1752⟩,⟨(R u121 Z2964 121),Z6204,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4165 u84 84),Z6862,(R Z4165 u84 84),(R Z4165 u84 84)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4596 u48 48) u107 107),Z7262,Z88⟩,⟨Z1107,(R (R Z5273 u42 42) u117 117),Z1107,Z1107⟩,⟨(R u71 Z2022 71),(R Z5694 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3415,Z6418,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z338 7),(R Z4964 u14 14),Z7563,(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R (R Z5376 u42 42) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2437,(R Z5841 u48 48),Z2437,Z2437⟩,⟨Z3613,Z6592,Z3613,Z3613⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5068 u84 84),(R Z7763 u28 28),(R (R u76 Z597 76) u80 80)⟩,⟨Z1585,(R Z5480 u107 107),Z1585,Z1585⟩,⟨Z2738,Z6078,Z2738,Z2738⟩,⟨Z3868,Z6767,Z3868,Z3868⟩⟩,⟨⟨Z875,(R (R Z5166 u45 45) u84 84),Z875,Z875⟩,⟨Z1788,(R Z5586 u93 93),Z1788,Z1788⟩,⟨(R u121 Z3046 121),Z6248,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4246,(R (R Z6941 u80 80) u104 104),Z4246,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4342 u48 48),Z7018,(R u1 Z7 1)⟩,⟨Z926,(R (R Z5194 u90 90) u93 93),Z926,Z926⟩,⟨(R Z1839 u52 52),(R Z5623 u107 107),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z3211,(R (R Z6310 u28 28) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4673,(R Z7399 u80 80),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),Z5301,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2185 u110 110),(R (R Z5769 u42 42) u48 48),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3489,Z6472,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4993 u14 14) u107 107),(R Z7607 u104 104),(R u65 Z415 65)⟩,⟨Z1376,(R (R Z5401 u48 48) u90 90),Z1376,Z1376⟩,⟨(R u121 Z2541 121),(R Z5972 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3696,Z6660,Z3696,Z3696⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z5093 u84 84) u107 107),Z7827,(R (R Z702 u80 80) u110 110)⟩,⟨Z1643,(R (R Z5512 u93 93) u107 107),Z1643,Z1643⟩,⟨(R u120 Z2859 120),(R Z6130 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨(R (R Z4068 u14 14) u93 93),Z6818,(R (R Z4068 u14 14) u93 93),(R (R Z4068 u14 14) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4429 u42 42),(R Z7102 u104 104),(R u65 Z28 65)⟩,⟨Z976,(R Z5223 u93 93),Z976,Z976⟩,⟨(R Z1897 u45 45),(R Z5643 u117 117),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3321,Z6352,Z3321,Z3321⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4914 u14 14) u48 48) u84 84),(R Z7485 u80 80),(R Z295 u102 102)⟩,⟨Z1177,(R (R Z5328 u90 90) u93 93),Z1177,Z1177⟩,⟨Z2250,(R (R Z5795 u45 45) u107 107),Z2250,Z2250⟩,⟨Z3525,(R Z6514 u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5025 u14 14) u107 107) u117 117),(R Z7693 u28 28),(R u76 Z479 76)⟩,⟨Z1461,(R (R Z5427 u93 93) u117 117),Z1461,Z1461⟩,⟨Z2613,Z6004,Z2613,Z2613⟩,⟨Z3786,Z6717,Z3786,Z3786⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5118 u84 84) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R (R (R Z5542 u42 42) u93 93) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2952 121),Z6178,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4116 u14 14),(R Z6847 u28 28),(R Z4116 u14 14),(R Z4116 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4508,Z7203,(R u1 Z45 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5248 u42 42),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1986 7),(R (R Z5676 u107 107) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3373,Z6386,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4947 u14 14) u90 90),Z7518,(R u71 Z325 71)⟩,⟨Z1222,(R Z5350 u90 90),Z1222,Z1222⟩,⟨(R Z2344 u110 110),(R (R Z5822 u45 45) u48 48),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3574,(R Z6554 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5052 u14 14) u117 117),(R Z7740 u28 28),(R u76 Z576 76)⟩,⟨Z1560,Z5452,Z1560,Z1560⟩,⟨Z2665,(R Z6044 u80 80),Z2665,Z2665⟩,⟨Z3835,Z6744,Z3835,Z3835⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5151 u42 42) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1761 u102 102),(R (R Z5565 u45 45) u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z3018,(R Z6214 u104 104),Z3018,Z3018⟩,⟨(R Z4170 u84 84),(R Z6874 u104 104),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4616 u107 107),(R Z7273 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1115,(R Z5279 u107 107),Z1115,Z1115⟩,⟨(R (R Z2055 u48 48) u56 56),Z5701,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3424,Z6426,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4969 u14 14) u42 42) u93 93),Z7579,(R u7 Z342 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5381 u42 42) u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2449 u107 107),(R (R Z5848 u48 48) u117 117),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3619,Z6604,Z3619,Z3619⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z5073 u84 84) u90 90),(R Z7777 u104 104),(R (R Z621 u14 14) u45 45)⟩,⟨Z1597,(R (R Z5484 u45 45) u117 117),Z1597,Z1597⟩,⟨(R Z2745 u61 61),Z6090,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3882,(R Z6785 u80 80),Z3882,Z3882⟩⟩,⟨⟨Z881,(R (R Z5171 u45 45) u84 84),Z881,Z881⟩,⟨(R Z1813 u107 107),Z5592,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z3059 121),Z6260,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4254 u90 90),(R Z6954 u104 104),(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4371 u93 93),Z7033,(R u1 Z15 1)⟩,⟨Z940,(R (R Z5199 u90 90) u107 107),Z940,Z940⟩,⟨Z1848,(R Z5627 u45 45),Z1848,Z1848⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6322 u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4695 u117 117),(R Z7414 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5308 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,(R Z5774 u42 42),Z2194,Z2194⟩,⟨Z3501,Z6480,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z424 65),(R Z5000 u14 14),(R Z7623 u104 104),(R u65 Z424 65)⟩,⟨Z1388,(R Z5407 u90 90),Z1388,Z1388⟩,⟨(R Z2556 u117 117),Z5980,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3725,(R Z6674 u104 104),Z3725,Z3725⟩⟩,⟨⟨(R u7 Z707 7),(R Z5101 u84 84),(R Z7845 u104 104),(R u7 Z707 7)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5516 u93 93),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u120 Z2908 120),Z6142,(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨(R (R Z4082 u14 14) u42 42),(R Z6829 u28 28),(R (R Z4082 u14 14) u42 42),(R (R Z4082 u14 14) u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4450,(R Z7147 u104 104),(R u65 Z32 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5229 u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1923 u117 117),Z5652,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3326,Z6360,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4921 u14 14) u90 90),Z7494,(R u7 Z304 7)⟩,⟨Z1193,(R (R Z5334 u90 90) u93 93),Z1193,Z1193⟩,⟨Z2280,(R (R Z5800 u48 48) u107 107),Z2280,Z2280⟩,⟨Z3534,Z6522,Z3534,Z3534⟩⟩,⟨⟨Z493,(R (R Z5030 u14 14) u45 45),Z7705,Z493⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5433 u42 42),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2634 u52 52),(R Z6012 u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3801,Z6723,Z3801,Z3801⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5123 u84 84) u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1703 65),(R (R Z5546 u42 42) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2956 121),Z6186,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4138 u84 84),Z6852,(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4564 u42 42) u48 48),(R Z7222 u104 104),(R u65 Z65 65)⟩,⟨Z1079,Z5252,Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R Z5682 u45 45),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3382,Z6402,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z329 71),(R Z4954 u14 14),Z7539,(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),(R (R Z5355 u45 45) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2418,(R (R Z5828 u45 45) u117 117),Z2418,Z2418⟩,⟨Z3589,(R Z6568 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5059 u84 84) u93 93),(R Z7747 u28 28),(R u76 Z586 76)⟩,⟨Z1566,(R Z5467 u42 42),Z1566,Z1566⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6056,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3858,Z6750,Z3858,Z3858⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5156 u42 42) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R (R Z5570 u48 48) u93 93),Z1765,Z1765⟩,⟨(R u57 Z3022 57),Z6224,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4200 u93 93),Z6880,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4631 u45 45),(R Z7283 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1121,(R Z5286 u45 45),Z1121,Z1121⟩,⟨(R (R Z2105 u42 42) u45 45),(R (R (R Z5754 u42 42) u48 48) u107 107),(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨Z3430,Z6434,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4975 u14 14) u93 93) u117 117),(R Z7588 u28 28),(R u71 Z363 71)⟩,⟨Z1355,(R (R Z5385 u90 90) u107 107),Z1355,Z1355⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z5865 u117 117),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3645,Z6620,Z3645,Z3645⟩⟩,⟨⟨Z632,(R (R (R Z5078 u42 42) u84 84) u90 90),Z7791,Z632⟩,⟨(R Z1602 u93 93),(R Z5489 u48 48),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2825,Z6102,Z2825,Z2825⟩,⟨(R Z3898 u14 14),Z6795,(R Z3898 u14 14),(R Z3898 u14 14)⟩⟩,⟨⟨Z897,(R (R Z5176 u48 48) u84 84),Z897,Z897⟩,⟨(R Z1817 u107 107),(R (R Z5608 u42 42) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6276 u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R (R Z4281 u45 45) u90 90),(R Z6966 u104 104),(R (R Z4281 u45 45) u90 90),(R (R Z4281 u45 45) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4395 u48 48) u93 93),(R (R Z7077 u80 80) u104 104),(R u65 Z19 65)⟩,⟨Z958,(R Z5203 u90 90),Z958,Z958⟩,⟨(R u116 Z1858 116),(R Z5632 u48 48),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z3257,(R (R Z6332 u80 80) u104 104),Z3257,Z3257⟩⟩,⟨⟨Z247,(R Z4715 u117 117),(R (R Z7446 u28 28) u80 80),Z247⟩,⟨(R u71 Z1163 71),(R Z5314 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2204,(R Z5782 u42 42),Z2204,Z2204⟩,⟨Z3509,(R Z6494 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5014 u14 14) u42 42) u48 48),(R Z7633 u28 28),(R u65 Z431 65)⟩,⟨Z1392,(R (R Z5414 u90 90) u117 117),Z1392,Z1392⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5988,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3756,(R Z6686 u104 104),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5107 u45 45) u84 84) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),(R (R Z5522 u42 42) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2939 57),(R Z6152 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4092 u14 14) u45 45),(R Z6834 u104 104),(R (R Z4092 u14 14) u45 45),(R (R Z4092 u14 14) u45 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4467,(R Z7163 u104 104),(R u1 Z36 1)⟩,⟨Z1038,(R Z5234 u93 93),Z1038,Z1038⟩,⟨(R u38 Z1931 38),(R Z5666 u42 42),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3341,Z6368,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z315 7),(R Z4931 u14 14),Z7503,(R u7 Z315 7)⟩,⟨Z1203,(R Z5340 u90 90),Z1203,Z1203⟩,⟨(R u76 Z2286 76),(R (R Z5807 u107 107) u117 117),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3548,(R Z6536 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5035 u14 14) u45 45),(R Z7723 u104 104),(R Z518 u12 12)⟩,⟨(R u126 Z1546 126),Z5437,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 Z2642 116),Z6020,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3809,Z6734,Z3809,Z3809⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z5130 u45 45) u84 84),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R u38 Z1718 38),(R (R (R Z5551 u45 45) u93 93) u107 107),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u121 Z2960 121),(R Z6196 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4154 u84 84) u107 107),Z6857,(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4583 u42 42),Z7241,(R u65 Z69 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5268 u42 42) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),(R Z5687 u48 48),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3388,(R Z6410 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4959 u14 14) u48 48),Z7548,(R u71 Z333 71)⟩,⟨(R u57 Z1244 57),(R Z5362 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2429,(R (R Z5834 u45 45) u117 117),Z2429,Z2429⟩,⟨Z3596,(R Z6582 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5064 u84 84) u107 107),(R Z7753 u28 28),(R (R u76 Z593 76) u80 80)⟩,⟨Z1577,(R (R Z5473 u45 45) u107 107),Z1577,Z1577⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6068,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3862,Z6757,Z3862,Z3862⟩⟩,⟨⟨Z859,(R (R Z5160 u84 84) u107 107),Z859,Z859⟩,⟨Z1771,(R (R Z5577 u93 93) u117 117),Z1771,Z1771⟩,⟨(R u57 Z3032 57),Z6238,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4227 u48 48),(R Z6912 u104 104),(R Z4227 u48 48),(R Z4227 u48 48)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4646 u45 45),Z7320,(R Z163 u12 12)⟩,⟨Z1126,(R Z5291 u45 45),Z1126,Z1126⟩,⟨(R u121 Z2126 121),(R (R Z5760 u42 42) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3447,Z6448,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4982 u14 14) u107 107),(R (R Z7592 u28 28) u104 104),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R (R Z5391 u45 45) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),Z5956,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3656,(R Z6634 u104 104),Z3656,Z3656⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z5082 u84 84) u90 90),Z7799,(R Z650 u93 93)⟩,⟨Z1606,Z5494,Z1606,Z1606⟩,⟨Z2839,(R Z6112 u80 80),Z2839,Z2839⟩,⟨(R Z3939 u107 107),(R Z6801 u104 104),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨(R Z913 u84 84),(R Z5181 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1822,(R Z5612 u42 42),Z1822,Z1822⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6292,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,⟨(R Z4292 u90 90),Z6988,(R Z4292 u90 90),(R Z4292 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4322,Z7005,(R u1 Z4 1)⟩,⟨Z919,(R (R Z5189 u84 84) u117 117),Z919,Z919⟩,⟨Z1831,(R (R Z5618 u48 48) u107 107),Z1831,Z1831⟩,⟨(R u126 Z3206 126),(R Z6302 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4666 u48 48),(R Z7338 u104 104),(R u76 Z185 76)⟩,⟨(R u7 Z1135 7),(R Z5297 u48 48),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2171,(R (R Z5766 u42 42) u45 45),Z2171,Z2171⟩,⟨Z3472,Z6464,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z402 1),(R Z4989 u14 14),Z7601,(R u1 Z402 1)⟩,⟨Z1373,(R (R Z5397 u48 48) u90 90),Z1373,Z1373⟩,⟨(R u57 Z2516 57),Z5966,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3690,Z6652,Z3690,Z3690⟩⟩,⟨⟨Z695,(R (R Z5088 u84 84) u93 93),Z7820,Z695⟩,⟨Z1633,Z5508,Z1633,Z1633⟩,⟨(R Z2849 u56 56),Z6122,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨(R (R Z4060 u14 14) u90 90),Z6811,(R (R Z4060 u14 14) u90 90),(R (R Z4060 u14 14) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4415 u93 93),Z7096,(R u65 Z25 65)⟩,⟨Z969,(R Z5215 u48 48),Z969,Z969⟩,⟨Z1871,Z5638,Z1871,Z1871⟩,⟨Z3317,(R Z6346 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z287,(R (R Z4909 u14 14) u84 84),(R (R Z7469 u80 80) u104 104),Z287⟩,⟨(R u71 Z1172 71),(R Z5321 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2212,(R (R Z5791 u45 45) u107 107),Z2212,Z2212⟩,⟨Z3521,Z6508,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5020 u14 14) u42 42),Z7656,(R u76 Z470 76)⟩,⟨(R u76 Z1439 76),(R (R Z5424 u48 48) u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u116 Z2598 116),Z5998,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3780,Z6706,Z3780,Z3780⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5113 u84 84) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),(R Z5527 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2949 121),Z6172,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4105 u14 14) u117 117),(R (R Z6843 u28 28) u104 104),(R (R Z4105 u14 14) u117 117),(R (R Z4105 u14 14) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4494,(R Z7195 u80 80),(R u1 Z41 1)⟩,⟨(R Z1070 u93 93),Z5242,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1977,(R (R Z5673 u48 48) u107 107),Z1977,Z1977⟩,⟨Z3357,Z6380,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4944 u14 14) u45 45) u90 90),Z7514,(R u71 Z321 71)⟩,⟨Z1210,(R Z5346 u90 90),Z1210,Z1210⟩,⟨Z2334,(R (R Z5818 u45 45) u48 48),Z2334,Z2334⟩,⟨Z3568,(R Z6548 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5041 u14 14) u48 48),(R Z7735 u28 28),(R Z545 u107 107)⟩,⟨Z1557,(R Z5445 u107 107),Z1557,Z1557⟩,⟨(R u116 Z2648 116),Z6036,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3825,Z6740,Z3825,Z3825⟩⟩,⟨⟨(R u1 Z825 1),(R Z5137 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1758,(R (R Z5561 u45 45) u93 93),Z1758,Z1758⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6206,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4167 u84 84),(R Z6864 u104 104),(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4602 u107 107),Z7265,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R Z5275 u42 42),Z1108,Z1108⟩,⟨(R u71 Z2023 71),Z5696,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3417,Z6420,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z339 7),(R Z4965 u14 14),(R Z7568 u28 28),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),(R (R Z5377 u42 42) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2441,(R Z5842 u48 48),Z2441,Z2441⟩,⟨Z3614,Z6598,Z3614,Z3614⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5069 u84 84) u117 117),Z7769,(R (R u76 Z598 76) u80 80)⟩,⟨Z1586,(R (R Z5481 u45 45) u48 48),Z1586,Z1586⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6082 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3875,Z6768,Z3875,Z3875⟩⟩,⟨⟨Z877,(R (R Z5167 u45 45) u84 84),Z877,Z877⟩,⟨Z1790,(R Z5588 u42 42),Z1790,Z1790⟩,⟨(R u121 Z3048 121),Z6252,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4247,Z6947,Z4247,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4346,(R Z7028 u104 104),(R u1 Z12 1)⟩,⟨Z932,(R Z5195 u90 90),Z932,Z932⟩,⟨(R Z1842 u52 52),(R Z5624 u107 107),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z3231,(R (R Z6312 u28 28) u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4674,(R Z7404 u80 80),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),Z5302,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2186,(R (R (R Z5770 u42 42) u48 48) u117 117),Z2186,Z2186⟩,⟨Z3493,(R Z6474 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4994 u14 14) u45 45),Z7608,(R u65 Z418 65)⟩,⟨Z1379,(R (R Z5402 u48 48) u90 90),Z1379,Z1379⟩,⟨(R u121 Z2542 121),Z5974,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3703,Z6664,Z3703,Z3703⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5094 u45 45) u84 84),(R Z7834 u104 104),(R Z703 u110 110)⟩,⟨(R Z1654 u128 128),(R (R Z5513 u45 45) u93 93),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 Z2860 120),Z6134,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨(R Z4071 u14 14),Z6820,(R Z4071 u14 14),(R Z4071 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4434 u107 107),Z7121,(R u65 Z29 65)⟩,⟨Z982,(R (R Z5225 u42 42) u93 93),Z982,Z982⟩,⟨(R (R Z1920 u102 102) u117 117),Z5646,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z3322,Z6354,Z3322,Z3322⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4915 u14 14) u84 84),Z7489,(R Z296 u102 102)⟩,⟨Z1182,(R (R (R Z5330 u42 42) u90 90) u93 93),Z1182,Z1182⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R Z5796 u48 48) u107 107),(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,⟨Z3527,(R Z6516 u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5027 u14 14) u107 107),Z7698,(R u76 Z481 76)⟩,⟨Z1464,(R Z5429 u93 93),Z1464,Z1464⟩,⟨Z2625,Z6006,Z2625,Z2625⟩,⟨Z3787,Z6719,Z3787,Z3787⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5119 u45 45) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z5543 u42 42) u45 45) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2953 121),Z6180,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4119 u14 14),Z6848,(R Z4119 u14 14),(R Z4119 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4510,(R Z7210 u104 104),(R u65 Z62 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5249 u107 107),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),(R Z5678 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3375,Z6390,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4948 u14 14) u90 90) u117 117),(R Z7524 u28 28),(R u71 Z326 71)⟩,⟨(R u120 Z1223 120),(R Z5351 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2345 u110 110),(R Z5823 u45 45),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3575,(R Z6558 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5053 u14 14) u117 117),(R Z7741 u28 28),(R u76 Z580 76)⟩,⟨Z1562,Z5453,Z1562,Z1562⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6046,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3837,Z6745,Z3837,Z3837⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5152 u42 42) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,(R (R Z5566 u48 48) u93 93),Z1762,Z1762⟩,⟨(R u57 Z3019 57),(R Z6216 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4171 u84 84),(R Z6875 u104 104),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4618 u107 107),Z7274,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1116,(R Z5283 u107 107),Z1116,Z1116⟩,⟨Z2083,(R Z5703 u117 117),Z2083,Z2083⟩,⟨Z3425,Z6428,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4971 u14 14) u45 45) u93 93),Z7581,(R u7 Z343 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5382 u45 45) u90 90) u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2450 u107 107),(R Z5852 u48 48),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3620,Z6606,Z3620,Z3620⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R (R (R Z5074 u84 84) u90 90) u93 93),Z7778,(R (R Z623 u14 14) u45 45)⟩,⟨Z1598,(R Z5486 u45 45),Z1598,Z1598⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6092,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3883,(R Z6786 u80 80),Z3883,Z3883⟩⟩,⟨⟨Z882,(R (R Z5172 u48 48) u84 84),Z882,Z882⟩,⟨Z1814,Z5593,Z1814,Z1814⟩,⟨Z3071,Z6264,Z3071,Z3071⟩,⟨(R Z4262 u90 90),Z6955,(R Z4262 u90 90),(R Z4262 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4374 u93 93),Z7046,(R u1 Z16 1)⟩,⟨Z941,(R (R Z5200 u45 45) u90 90),Z941,Z941⟩,⟨(R u116 Z1852 116),(R (R Z5628 u45 45) u117 117),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z3254,(R Z6324 u80 80),Z3254,Z3254⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4703,(R Z7416 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5309 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2196,(R Z5777 u42 42),Z2196,Z2196⟩,⟨Z3503,Z6484,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z427 65),(R Z5001 u14 14),(R Z7624 u104 104),(R u65 Z427 65)⟩,⟨Z1389,(R (R Z5408 u90 90) u117 117),Z1389,Z1389⟩,⟨Z2560,Z5982,Z2560,Z2560⟩,⟨Z3729,(R Z6676 u104 104),Z3729,Z3729⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5102 u84 84) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5517 u93 93) u117 117),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6146,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨(R (R Z4083 u14 14) u42 42),Z6830,(R (R Z4083 u14 14) u42 42),(R (R Z4083 u14 14) u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4453 u117 117),(R Z7153 u104 104),(R u65 Z33 65)⟩,⟨Z1023,(R Z5230 u93 93),Z1023,Z1023⟩,⟨(R u38 Z1925 38),(R (R Z5663 u42 42) u107 107),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z3328,(R Z6362 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4927 u14 14) u42 42),(R Z7496 u104 104),(R u7 Z305 7)⟩,⟨Z1194,(R (R Z5335 u90 90) u93 93),Z1194,Z1194⟩,⟨(R u76 Z2281 76),(R (R Z5801 u48 48) u107 107),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3545,Z6524,Z3545,Z3545⟩⟩,⟨⟨Z512,(R (R Z5031 u14 14) u45 45),(R Z7707 u104 104),Z512⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5434 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2635 u52 52),Z6014,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3803,(R Z6726 u104 104),Z3803,Z3803⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R Z5126 u84 84),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨(R u65 Z1704 65),(R (R (R Z5547 u42 42) u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2957 121),Z6188,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4142 u84 84),Z6853,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4566 u42 42),Z7224,(R u65 Z66 65)⟩,⟨Z1082,Z5253,Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R (R Z5683 u45 45) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3384,Z6404,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4956 u14 14) u42 42),(R Z7541 u104 104),(R u71 Z330 71)⟩,⟨Z1235,(R (R Z5356 u48 48) u90 90),Z1235,Z1235⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z5830 u45 45),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3591,Z6572,Z3591,Z3591⟩⟩,⟨⟨(R u76 Z587 76),(R Z5060 u84 84),(R (R Z7749 u28 28) u104 104),(R u76 Z587 76)⟩,⟨Z1568,(R Z5468 u42 42),Z1568,Z1568⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6060,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3859,Z6751,Z3859,Z3859⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5157 u45 45) u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1767,(R (R Z5571 u48 48) u93 93),Z1767,Z1767⟩,⟨(R u57 Z3029 57),Z6230,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4206,Z6909,Z4206,Z4206⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4635 u45 45) u117 117),(R Z7295 u80 80),Z141⟩,⟨Z1123,(R Z5287 u45 45),Z1123,Z1123⟩,⟨(R u121 Z2115 121),(R (R Z5755 u42 42) u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3441,Z6438,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4977 u14 14) u93 93),(R Z7589 u28 28),(R u71 Z366 71)⟩,⟨Z1358,(R (R Z5388 u90 90) u107 107),Z1358,Z1358⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z5868,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3647,Z6626,Z3647,Z3647⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5079 u84 84) u90 90) u107 107),Z7793,(R Z646 u93 93)⟩,⟨(R Z1603 u93 93),(R (R Z5490 u48 48) u117 117),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2836,Z6104,Z2836,Z2836⟩,⟨(R Z3903 u84 84),(R Z6796 u28 28),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩,⟨⟨Z909,(R (R Z5177 u48 48) u84 84),Z909,Z909⟩,⟨Z1818,(R (R Z5609 u42 42) u45 45),Z1818,Z1818⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6278,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R (R Z4284 u45 45) u90 90),(R Z6972 u28 28),(R (R Z4284 u45 45) u90 90),(R (R Z4284 u45 45) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4399 u93 93),Z7082,(R u65 Z20 65)⟩,⟨(R Z964 u84 84),(R Z5206 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1859,(R Z5633 u48 48),Z1859,Z1859⟩,⟨(R Z3258 u128 128),(R Z6334 u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4718 u117 117),(R (R Z7449 u28 28) u80 80),(R u38 Z263 38)⟩,⟨(R u71 Z1165 71),(R (R Z5317 u42 42) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,(R (R Z5784 u42 42) u117 117),Z2207,Z2207⟩,⟨Z3512,(R Z6496 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z436,(R (R Z5015 u14 14) u42 42),Z7636,Z436⟩,⟨Z1393,(R Z5417 u90 90),Z1393,Z1393⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5990 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3763,(R Z6688 u104 104),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5108 u48 48) u84 84) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1668 1),(R (R Z5523 u93 93) u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2941 57),Z6154,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4094 u14 14) u48 48),Z6835,(R (R Z4094 u14 14) u48 48),(R (R Z4094 u14 14) u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4474 u42 42),Z7169,(R u1 Z37 1)⟩,⟨Z1044,(R Z5237 u42 42),Z1044,Z1044⟩,⟨(R u46 (R u38 Z1933 38) 46),(R Z5667 u42 42),(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨Z3351,Z6370,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z317 7),(R Z4935 u14 14),Z7506,(R u7 Z317 7)⟩,⟨(R Z1205 u56 56),(R (R Z5342 u42 42) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u76 Z2287 76),(R Z5810 u107 107),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3550,(R Z6538 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z519,(R (R Z5036 u14 14) u48 48),(R Z7724 u104 104),Z519⟩,⟨(R (R Z1547 u90 90) u93 93),Z5438,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u116 Z2643 116),Z6026,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3818,Z6735,Z3818,Z3818⟩⟩,⟨⟨Z811,(R (R Z5131 u48 48) u84 84),Z811,Z811⟩,⟨(R u38 Z1724 38),(R (R (R Z5552 u48 48) u93 93) u107 107),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u121 Z2961 121),Z6198,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4160 u45 45) u84 84),(R Z6858 u104 104),(R (R Z4160 u45 45) u84 84),(R (R Z4160 u45 45) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4590 u45 45) u107 107),(R Z7243 u104 104),(R u65 Z70 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5269 u42 42) u45 45),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R Z5688 u48 48),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3390,(R Z6412 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z334,(R Z4960 u14 14),Z7553,Z334⟩,⟨(R u57 Z1245 57),(R (R (R Z5373 u42 42) u90 90) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2430,(R Z5837 u45 45),Z2430,Z2430⟩,⟨Z3609,(R Z6584 u104 104),Z3609,Z3609⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5065 u45 45) u84 84),(R (R Z7754 u28 28) u104 104),(R (R u76 Z594 76) u80 80)⟩,⟨Z1578,(R (R Z5474 u48 48) u107 107),Z1578,Z1578⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6070,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3863,(R Z6759 u104 104),Z3863,Z3863⟩⟩,⟨⟨Z864,(R (R Z5163 u84 84) u107 107),Z864,Z864⟩,⟨Z1773,(R Z5580 u93 93),Z1773,Z1773⟩,⟨(R u57 Z3033 57),Z6240,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4229,Z6918,Z4229,Z4229⟩⟩⟩,⟨⟨⟨Z164,(R Z4650 u48 48),(R Z7322 u28 28),Z164⟩,⟨Z1127,(R Z5292 u48 48),Z1127,Z1127⟩,⟨(R u121 Z2128 121),(R (R (R Z5761 u42 42) u45 45) u48 48),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3449,Z6452,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4984 u14 14) u48 48),(R Z7593 u28 28),(R u1 Z392 1)⟩,⟨(R Z1365 u28 28),(R (R Z5392 u45 45) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2507,Z5958,Z2507,Z2507⟩,⟨Z3658,(R Z6636 u104 104),Z3658,Z3658⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5083 u84 84) u90 90),Z7800,(R Z651 u93 93)⟩,⟨Z1614,(R Z5495 u117 117),Z1614,Z1614⟩,⟨Z2840,Z6114,Z2840,Z2840⟩,⟨(R Z3947 u48 48),Z6802,(R Z3947 u48 48),(R Z3947 u48 48)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5182 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1823,(R (R Z5613 u42 42) u117 117),Z1823,Z1823⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6294 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨(R Z4294 u90 90),(R Z6993 u28 28),(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4334 u107 107),Z7009,(R u1 Z5 1)⟩,⟨Z922,(R Z5192 u84 84),Z922,Z922⟩,⟨Z1833,(R Z5619 u107 107),Z1833,Z1833⟩,⟨(R u126 Z3208 126),(R Z6304 u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4667 u48 48),(R Z7343 u28 28),(R Z190 u84 84)⟩,⟨(R u7 Z1137 7),Z5298,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2177,(R (R Z5767 u42 42) u45 45),Z2177,Z2177⟩,⟨Z3473,Z6466,Z3473,Z3473⟩⟩,⟨⟨(R u1 Z404 1),(R Z4990 u14 14),Z7602,(R u1 Z404 1)⟩,⟨Z1374,(R (R Z5398 u48 48) u90 90),Z1374,Z1374⟩,⟨(R u57 Z2518 57),Z5968,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3691,(R Z6654 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5089 u84 84),(R Z7823 u104 104),(R (R Z700 u80 80) u110 110)⟩,⟨Z1634,(R Z5509 u93 93),Z1634,Z1634⟩,⟨(R Z2850 u56 56),Z6124,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R Z4064 u14 14),(R Z6813 u104 104),(R Z4064 u14 14),(R Z4064 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4422,(R Z7097 u28 28),(R u65 Z26 65)⟩,⟨Z971,Z5216,Z971,Z971⟩,⟨(R u38 Z1874 38),(R Z5639 u117 117),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z3318,(R Z6348 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z290,(R (R (R Z4911 u14 14) u42 42) u84 84),(R Z7470 u80 80),Z290⟩,⟨(R u71 Z1174 71),(R Z5326 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2213,(R (R (R Z5792 u45 45) u107 107) u117 117),Z2213,Z2213⟩,⟨Z3522,Z6510,Z3522,Z3522⟩⟩,⟨⟨Z473,(R (R (R Z5021 u14 14) u45 45) u107 107),(R Z7668 u104 104),Z473⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5425 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u116 Z2602 116),Z6000,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3783,Z6708,Z3783,Z3783⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5114 u84 84) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R Z5530 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2950 121),(R Z6174 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4107 u14 14) u117 117),(R Z6844 u28 28),(R (R Z4107 u14 14) u117 117),(R (R Z4107 u14 14) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4498 u117 117),(R (R Z7197 u80 80) u104 104),(R u1 Z43 1)⟩,⟨(R Z1072 u117 117),(R Z5243 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1981 7),(R Z5674 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3359,(R Z6382 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4945 u14 14) u48 48) u90 90),Z7515,(R u71 Z322 71)⟩,⟨(R u120 Z1212 120),(R Z5347 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2336,(R (R (R Z5819 u45 45) u48 48) u117 117),Z2336,Z2336⟩,⟨Z3570,(R (R Z6550 u28 28) u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z574 76),(R Z5042 u14 14),(R Z7737 u28 28),(R u76 Z574 76)⟩,⟨Z1558,(R Z5447 u48 48),Z1558,Z1558⟩,⟨(R u116 Z2649 116),Z6040,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3830,Z6741,Z3830,Z3830⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5148 u42 42) u84 84) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1759 u102 102),(R (R (R Z5562 u45 45) u93 93) u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6208,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4168 u84 84),Z6865,(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4603 u107 107),Z7266,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1113,(R Z5276 u42 42),Z1113,Z1113⟩,⟨(R Z2024 u104 104),(R Z5698 u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3418,Z6422,Z3418,Z3418⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4966 u14 14) u93 93),Z7569,(R u7 Z340 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5378 u42 42) u90 90) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2443,(R Z5845 u48 48),Z2443,Z2443⟩,⟨Z3615,Z6600,Z3615,Z3615⟩⟩,⟨⟨Z599,(R Z5071 u84 84),(R Z7771 u104 104),Z599⟩,⟨Z1588,(R Z5482 u45 45),Z1588,Z1588⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6084 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3880,Z6771,Z3880,Z3880⟩⟩,⟨⟨Z878,(R (R (R Z5168 u45 45) u84 84) u117 117),Z878,Z878⟩,⟨Z1791,(R Z5589 u107 107),Z1791,Z1791⟩,⟨(R u121 Z3055 121),(R Z6254 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨Z4248,Z6950,Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4350,(R Z7030 u104 104),(R u1 Z13 1)⟩,⟨Z935,(R Z5196 u90 90),Z935,Z935⟩,⟨Z1846,(R (R Z5625 u45 45) u48 48),Z1846,Z1846⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6314 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4675,(R (R Z7406 u80 80) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),Z5305,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2187 u110 110),(R (R Z5772 u42 42) u48 48),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3495,(R Z6476 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4995 u14 14) u48 48),(R Z7613 u104 104),(R u65 Z421 65)⟩,⟨Z1384,(R Z5403 u90 90),Z1384,Z1384⟩,⟨(R u121 Z2547 121),Z5976,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3716,Z6670,Z3716,Z3716⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5096 u84 84),Z7839,(R (R Z704 u80 80) u110 110)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5514 u48 48) u93 93),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2868,Z6136,Z2868,Z2868⟩,⟨(R Z4076 u14 14),Z6821,(R Z4076 u14 14),(R Z4076 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4443 u48 48),(R Z7133 u28 28),(R u65 Z30 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5227 u45 45) u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5648 u117 117),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z3323,Z6356,Z3323,Z3323⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4919 u14 14) u84 84),(R Z7491 u28 28),(R Z297 u102 102)⟩,⟨Z1184,(R (R (R Z5332 u45 45) u90 90) u93 93),Z1184,Z1184⟩,⟨(R (R Z2267 u12 12) u48 48),(R (R Z5797 u48 48) u107 107),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3528,Z6518,Z3528,Z3528⟩⟩,⟨⟨Z484,(R (R Z5028 u14 14) u107 107),Z7701,Z484⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5430 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2626,Z6008,Z2626,Z2626⟩,⟨Z3789,Z6720,Z3789,Z3789⟩⟩,⟨⟨(R u71 Z749 71),(R Z5121 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),(R (R (R Z5544 u42 42) u48 48) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2954 121),Z6182,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4128 u84 84) u90 90),Z6849,(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4554 u42 42) u107 107),(R Z7217 u28 28),(R u65 Z63 65)⟩,⟨Z1076,(R Z5250 u45 45),Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z5679 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3376,Z6392,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4950 u14 14) u90 90),(R (R Z7526 u28 28) u104 104),(R u71 Z327 71)⟩,⟨(R u120 Z1224 120),(R (R Z5353 u42 42) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2346 u110 110),(R (R Z5824 u45 45) u117 117),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3577,(R Z6560 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R u76 Z581 76),(R Z5056 u14 14),(R Z7742 u28 28),(R u76 Z581 76)⟩,⟨Z1563,(R (R Z5465 u42 42) u45 45),Z1563,Z1563⟩,⟨(R u116 Z2694 116),Z6050,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3840,Z6747,Z3840,Z3840⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5153 u42 42) u84 84) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1763 u102 102),(R (R Z5567 u48 48) u93 93),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z3020 57),Z6218,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4183 u84 84),(R Z6877 u104 104),(R Z4183 u84 84),(R Z4183 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4623 u45 45) u48 48),Z7275,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,(R Z5284 u107 107),Z1118,Z1118⟩,⟨(R u57 Z2097 57),(R Z5704 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3427,(R Z6430 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4972 u14 14) u48 48) u93 93),(R Z7583 u104 104),(R u7 Z344 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5383 u48 48) u90 90) u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2452 u107 107),(R Z5853 u117 117),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3642,(R Z6610 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z5075 u84 84) u90 90),Z7783,(R Z625 u45 45)⟩,⟨(R Z1600 u93 93),(R Z5487 u45 45),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6098,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3884,(R (R Z6788 u80 80) u104 104),Z3884,Z3884⟩⟩,⟨⟨Z884,(R (R Z5173 u48 48) u84 84),Z884,Z884⟩,⟨(R Z1815 u107 107),Z5596,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6268,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨(R Z4266 u90 90),(R Z6961 u28 28),(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4390 u45 45) u93 93),(R Z7048 u104 104),(R u1 Z17 1)⟩,⟨Z942,(R (R Z5201 u48 48) u90 90),Z942,Z942⟩,⟨Z1853,(R Z5630 u45 45),Z1853,Z1853⟩,⟨Z3255,(R Z6328 u80 80),Z3255,Z3255⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4704,(R (R Z7418 u80 80) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),Z5312,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2198,(R Z5778 u42 42),Z2198,Z2198⟩,⟨Z3505,Z6490,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5012 u14 14) u42 42) u107 107),Z7627,(R u65 Z428 65)⟩,⟨Z1390,(R Z5411 u90 90),Z1390,Z1390⟩,⟨Z2570,Z5984,Z2570,Z2570⟩,⟨Z3750,(R Z6678 u104 104),Z3750,Z3750⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5103 u84 84) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R Z5519 u93 93),Z1659,Z1659⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6148,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨(R (R Z4084 u14 14) u42 42),Z6831,(R (R Z4084 u14 14) u42 42),(R (R Z4084 u14 14) u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4462,Z7154,(R u65 Z34 65)⟩,⟨Z1027,(R (R Z5231 u93 93) u117 117),Z1027,Z1027⟩,⟨(R u46 (R u38 Z1926 38) 46),(R (R Z5664 u42 42) u45 45),(R u46 (R u38 Z1926 38) 46),(R u46 (R u38 Z1926 38) 46)⟩,⟨Z3333,(R Z6364 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4929 u14 14) u45 45),Z7497,(R u7 Z309 7)⟩,⟨Z1196,(R (R Z5338 u90 90) u93 93),Z1196,Z1196⟩,⟨(R u76 Z2283 76),(R Z5802 u107 107),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3546,Z6532,Z3546,Z3546⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5032 u14 14) u45 45) u117 117),(R Z7713 u104 104),(R Z514 u12 12)⟩,⟨(R u126 Z1541 126),(R Z5435 u45 45),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2637 u52 52),Z6016,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3805,Z6731,Z3805,Z3805⟩⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u48 48),(R (R Z5128 u42 42) u84 84),(R (R (R Z780 u12 12) u14 14) u48 48),(R (R (R Z780 u12 12) u14 14) u48 48)⟩,⟨Z1706,(R (R Z5549 u42 42) u93 93),Z1706,Z1706⟩,⟨(R u121 Z2958 121),Z6192,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4150 u42 42) u84 84),Z6855,(R (R Z4150 u42 42) u84 84),(R (R Z4150 u42 42) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4570 u42 42),Z7231,(R u65 Z67 65)⟩,⟨Z1088,Z5256,Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R Z5685 u45 45),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3385,Z6406,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4957 u14 14) u107 107),Z7542,(R u71 Z331 71)⟩,⟨(R u57 Z1239 57),(R Z5358 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2425 u45 45) u48 48),(R Z5831 u45 45),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3593,Z6576,Z3593,Z3593⟩⟩,⟨⟨(R u76 Z588 76),(R Z5061 u84 84),(R Z7750 u28 28),(R u76 Z588 76)⟩,⟨Z1572,(R (R Z5469 u42 42) u117 117),Z1572,Z1572⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6062 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3860,Z6753,Z3860,Z3860⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5158 u48 48) u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1768,(R Z5572 u93 93),Z1768,Z1768⟩,⟨(R u57 Z3030 57),Z6232,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4224 u45 45),Z6910,(R Z4224 u45 45),(R Z4224 u45 45)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4636 u45 45) u117 117),Z7308,Z160⟩,⟨Z1124,(R (R Z5288 u45 45) u117 117),Z1124,Z1124⟩,⟨(R u121 Z2117 121),(R (R (R Z5757 u42 42) u107 107) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3443,Z6440,Z3443,Z3443⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4978 u14 14) u93 93),(R Z7590 u28 28),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1362 u28 28),(R (R Z5389 u90 90) u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R Z5871 u117 117),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3649,Z6628,Z3649,Z3649⟩⟩,⟨⟨Z647,(R (R (R Z5080 u45 45) u84 84) u90 90),Z7797,Z647⟩,⟨Z1604,(R Z5492 u48 48),Z1604,Z1604⟩,⟨Z2837,Z6108,Z2837,Z2837⟩,⟨Z3915,Z6798,Z3915,Z3915⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5178 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1819,(R (R Z5610 u42 42) u48 48),Z1819,Z1819⟩,⟨(R u116 Z3117 116),Z6280,(R u116 Z3117 116),(R u116 Z3117 116)⟩,⟨(R (R Z4286 u48 48) u90 90),Z6978,(R (R Z4286 u48 48) u90 90),(R (R Z4286 u48 48) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4403 u93 93),Z7084,(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R Z5207 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1860 116),(R (R Z5634 u48 48) u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z3259 u128 128),(R Z6336 u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u38 Z266 38),(R Z4719 u117 117),(R Z7457 u80 80),(R u38 Z266 38)⟩,⟨(R u71 Z1167 71),(R (R Z5318 u90 90) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2208,(R Z5788 u42 42),Z2208,Z2208⟩,⟨Z3515,Z6500,Z3515,Z3515⟩⟩,⟨⟨Z440,(R (R Z5016 u14 14) u42 42),Z7639,Z440⟩,⟨(R u76 Z1426 76),(R Z5419 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5992 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3775,Z6690,Z3775,Z3775⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5109 u84 84) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R (R Z5524 u45 45) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2946 57),Z6160,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4095 u14 14) u48 48),Z6838,(R (R Z4095 u14 14) u48 48),(R (R Z4095 u14 14) u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4478 u107 107),Z7176,(R u1 Z38 1)⟩,⟨Z1046,(R Z5239 u45 45),Z1046,Z1046⟩,⟨(R u38 Z1937 38),(R (R Z5668 u42 42) u117 117),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z3352,Z6374,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z318 71),(R Z4936 u14 14),Z7508,(R u71 Z318 71)⟩,⟨(R Z1206 u56 56),(R (R Z5343 u90 90) u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u76 Z2288 76),(R (R Z5812 u107 107) u117 117),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3563,(R Z6542 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z5037 u14 14) u48 48),Z7727,(R u76 Z520 76)⟩,⟨Z1553,(R Z5439 u117 117),Z1553,Z1553⟩,⟨(R u116 Z2645 116),Z6028,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3821,Z6737,Z3821,Z3821⟩⟩,⟨⟨(R u1 Z814 1),(R Z5132 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1740,(R (R Z5558 u93 93) u107 107),Z1740,Z1740⟩,⟨(R u121 Z2962 121),Z6200,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4162 u48 48) u84 84),Z6859,(R (R Z4162 u48 48) u84 84),(R (R Z4162 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4594 u48 48) u107 107),(R Z7250 u28 28),(R u65 Z71 65)⟩,⟨Z1103,(R (R Z5270 u42 42) u48 48),Z1103,Z1103⟩,⟨(R u71 Z2019 71),(R (R Z5689 u48 48) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3412,Z6414,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z335 7),(R Z4961 u14 14),(R Z7557 u104 104),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5374 u42 42) u45 45) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2431,(R Z5838 u48 48),Z2431,Z2431⟩,⟨Z3610,Z6586,Z3610,Z3610⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5066 u48 48) u84 84),(R (R Z7759 u28 28) u104 104),(R (R u76 Z595 76) u80 80)⟩,⟨Z1579,(R Z5475 u107 107),Z1579,Z1579⟩,⟨Z2732,Z6074,Z2732,Z2732⟩,⟨Z3864,Z6760,Z3864,Z3864⟩⟩,⟨⟨Z866,(R (R Z5164 u84 84) u107 107),Z866,Z866⟩,⟨Z1782,(R (R Z5582 u93 93) u117 117),Z1782,Z1782⟩,⟨(R u57 Z3034 57),Z6242,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4232,Z6920,Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4654 u48 48),Z7332,(R Z166 u12 12)⟩,⟨Z1128,(R Z5293 u48 48),Z1128,Z1128⟩,⟨(R Z2131 u107 107),(R (R Z5762 u42 42) u45 45),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3469,(R Z6454 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z395 1),(R Z4985 u14 14),(R Z7594 u28 28),(R u1 Z395 1)⟩,⟨(R Z1366 u28 28),(R (R (R Z5393 u45 45) u90 90) u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u57 Z2509 57),Z5960,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,Z6638,Z3663,Z3663⟩⟩,⟨⟨Z683,(R (R (R Z5084 u84 84) u90 90) u117 117),(R Z7808 u104 104),Z683⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5498,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2842,Z6116,Z2842,Z2842⟩,⟨(R (R Z4051 u14 14) u84 84),(R Z6808 u28 28),(R (R Z4051 u14 14) u84 84),(R (R Z4051 u14 14) u84 84)⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5183 u84 84) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1825,(R Z5615 u42 42),Z1825,Z1825⟩,⟨(R u126 Z3197 126),(R Z6296 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨(R Z4295 u90 90),(R Z6995 u28 28),(R Z4295 u90 90),(R Z4295 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4340 u45 45),(R Z7011 u104 104),(R u1 Z6 1)⟩,⟨Z924,(R Z5193 u90 90),Z924,Z924⟩,⟨Z1836,(R (R Z5621 u107 107) u117 117),Z1836,Z1836⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),(R Z6308 u80 80),(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨Z194,(R Z4671 u48 48),(R Z7358 u28 28),Z194⟩,⟨(R u7 Z1139 7),(R Z5299 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2183 u110 110),(R (R Z5768 u42 42) u48 48),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3475,Z6468,Z3475,Z3475⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4992 u14 14) u42 42),Z7605,(R u1 Z405 1)⟩,⟨Z1375,(R (R (R Z5399 u48 48) u90 90) u117 117),Z1375,Z1375⟩,⟨(R u57 Z2522 57),(R Z5970 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3692,(R Z6656 u104 104),Z3692,Z3692⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z5092 u42 42) u84 84),(R Z7824 u104 104),(R (R Z701 u80 80) u110 110)⟩,⟨Z1637,(R (R Z5511 u42 42) u93 93),Z1637,Z1637⟩,⟨(R u120 Z2856 120),Z6128,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨(R (R Z4067 u14 14) u93 93),Z6814,(R (R Z4067 u14 14) u93 93),(R (R Z4067 u14 14) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4423,Z7100,(R u65 Z27 65)⟩,⟨Z973,Z5221,Z973,Z973⟩,⟨(R u38 Z1877 38),Z5642,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨Z3319,Z6350,Z3319,Z3319⟩⟩,⟨⟨Z294,(R (R (R Z4913 u14 14) u45 45) u84 84),(R Z7483 u80 80),Z294⟩,⟨(R u71 Z1175 71),(R (R Z5327 u90 90) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2242,(R (R Z5794 u45 45) u107 107),Z2242,Z2242⟩,⟨Z3524,Z6512,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5022 u14 14) u48 48) u107 107),(R Z7688 u28 28),(R u76 Z477 76)⟩,⟨Z1458,(R Z5426 u93 93),Z1458,Z1458⟩,⟨Z2611,Z6002,Z2611,Z2611⟩,⟨Z3784,Z6714,Z3784,Z3784⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5117 u42 42) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),(R Z5531 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2951 121),(R Z6176 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4108 u14 14) u117 117),(R Z6845 u28 28),(R (R Z4108 u14 14) u117 117),(R (R Z4108 u14 14) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4506,Z7202,(R u1 Z44 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5245,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1984 7),(R Z5675 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3372,(R Z6384 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4946 u14 14) u90 90),(R Z7517 u104 104),(R u71 Z324 71)⟩,⟨(R u120 Z1217 120),(R (R Z5348 u90 90) u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2342 u110 110),(R (R Z5821 u45 45) u48 48),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3572,(R (R Z6552 u28 28) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u76 Z575 76),(R Z5046 u14 14),(R Z7738 u28 28),(R u76 Z575 76)⟩,⟨Z1559,Z5448,Z1559,Z1559⟩,⟨Z2658,(R Z6042 u80 80),Z2658,Z2658⟩,⟨Z3833,(R Z6743 u104 104),Z3833,Z3833⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5150 u42 42) u48 48) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u102 102),(R (R Z5564 u45 45) u93 93),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6212,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4169 u84 84),Z6866,(R Z4169 u84 84),(R Z4169 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4614 u107 107),(R Z7267 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R (R Z5278 u48 48) u107 107),Z1114,Z1114⟩,⟨(R u38 Z2031 38),Z5700,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z3422,Z6424,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4967 u14 14) u93 93),(R Z7578 u28 28),(R u7 Z341 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5380 u42 42) u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2448 u107 107),(R Z5846 u48 48),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3616,Z6602,Z3616,Z3616⟩⟩,⟨⟨(R Z620 u14 14),(R Z5072 u84 84),Z7772,(R Z620 u14 14)⟩,⟨Z1589,(R Z5483 u45 45),Z1589,Z1589⟩,⟨(R (R Z2744 u54 54) u61 61),Z6086,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3881,(R Z6784 u80 80),Z3881,Z3881⟩⟩,⟨⟨Z879,(R (R Z5170 u45 45) u84 84),Z879,Z879⟩,⟨Z1797,(R Z5591 u48 48),Z1797,Z1797⟩,⟨(R u121 Z3057 121),(R Z6256 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨Z4250,Z6952,Z4250,Z4250⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4370 u93 93),Z7031,(R u1 Z14 1)⟩,⟨Z938,(R (R Z5198 u42 42) u90 90),Z938,Z938⟩,⟨(R u116 Z1847 116),(R Z5626 u45 45),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6316 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4687,(R (R Z7413 u28 28) u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),Z5306,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2188 u110 110),(R (R Z5773 u42 42) u48 48),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3498,Z6478,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z422 65),(R Z4997 u14 14),Z7614,(R u65 Z422 65)⟩,⟨Z1386,(R Z5406 u90 90),Z1386,Z1386⟩,⟨(R u121 Z2548 121),Z5978,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3722,Z6672,Z3722,Z3722⟩⟩,⟨⟨Z705,(R (R Z5098 u84 84) u117 117),(R Z7843 u104 104),Z705⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5515 u93 93),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2877 u117 117),Z6138,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨(R (R Z4081 u14 14) u42 42),(R Z6824 u104 104),(R (R Z4081 u14 14) u42 42),(R (R Z4081 u14 14) u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4446,Z7145,(R u65 Z31 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5228 u48 48) u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5649 u117 117),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z3324,Z6358,Z3324,Z3324⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4920 u14 14) u84 84),Z7493,(R Z298 u102 102)⟩,⟨Z1187,(R (R (R Z5333 u48 48) u90 90) u93 93),Z1187,Z1187⟩,⟨Z2279,(R (R (R Z5798 u48 48) u107 107) u117 117),Z2279,Z2279⟩,⟨Z3531,Z6520,Z3531,Z3531⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5029 u14 14) u45 45) u48 48),Z7702,(R Z491 u90 90)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5431,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2632,(R Z6010 u104 104),Z2632,Z2632⟩,⟨Z3792,Z6722,Z3792,Z3792⟩⟩,⟨⟨(R u71 Z751 71),(R Z5122 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),(R (R Z5545 u42 42) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2955 121),Z6184,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4130 u84 84),(R Z6851 u104 104),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4560 u42 42) u45 45),Z7220,(R u65 Z64 65)⟩,⟨Z1077,(R Z5251 u48 48),Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R (R Z5680 u45 45) u48 48),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3378,Z6400,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4951 u14 14) u90 90),Z7535,(R u71 Z328 71)⟩,⟨(R u120 Z1228 120),(R (R Z5354 u90 90) u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2401,(R Z5827 u45 45),Z2401,Z2401⟩,⟨Z3579,(R Z6566 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u76 Z582 76),(R Z5058 u84 84),(R (R Z7743 u28 28) u104 104),(R u76 Z582 76)⟩,⟨Z1564,(R (R Z5466 u42 42) u48 48),Z1564,Z1564⟩,⟨(R u116 Z2695 116),Z6052,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3854,(R Z6749 u80 80),Z3854,Z3854⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5155 u42 42) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u102 102),(R (R (R Z5568 u48 48) u93 93) u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z3021 57),Z6222,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4184 u84 84),Z6878,(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4624 u45 45) u48 48),(R Z7278 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1119,(R (R Z5285 u45 45) u48 48),Z1119,Z1119⟩,⟨(R u57 Z2099 57),Z5707,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3428,(R Z6432 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4973 u14 14) u93 93),Z7584,(R u71 Z361 71)⟩,⟨Z1341,(R (R Z5384 u90 90) u107 107),Z1341,Z1341⟩,⟨(R Z2453 u107 107),(R Z5859 u117 117),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3644,Z6614,Z3644,Z3644⟩⟩,⟨⟨Z629,(R (R Z5076 u84 84) u90 90),(R Z7787 u104 104),Z629⟩,⟨(R Z1601 u93 93),(R Z5488 u48 48),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u126 Z2816 126),Z6100,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3886,Z6794,Z3886,Z3886⟩⟩,⟨⟨Z887,(R (R (R Z5174 u48 48) u84 84) u117 117),Z887,Z887⟩,⟨(R Z1816 u107 107),Z5597,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6272,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R (R Z4278 u90 90) u107 107),Z6964,(R (R Z4278 u90 90) u107 107),(R (R Z4278 u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4392 u45 45) u93 93),(R Z7075 u80 80),(R u1 Z18 1)⟩,⟨Z943,(R Z5202 u90 90),Z943,Z943⟩,⟨(R u116 Z1854 116),(R Z5631 u45 45),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z3256,(R (R Z6330 u80 80) u104 104),Z3256,Z3256⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4707,(R Z7437 u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5313 u90 90) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2202,(R Z5781 u42 42),Z2202,Z2202⟩,⟨Z3506,Z6492,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5013 u14 14) u42 42) u45 45),Z7629,(R u65 Z430 65)⟩,⟨Z1391,(R (R Z5413 u90 90) u117 117),Z1391,Z1391⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5986,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3754,(R Z6680 u104 104),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5105 u42 42) u84 84) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R Z5520 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6150 u104 104),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨(R (R Z4091 u14 14) u45 45),Z6832,(R (R Z4091 u14 14) u45 45),(R (R Z4091 u14 14) u45 45)⟩⟩⟩,⟨⟨⟨Z35,Z4463,Z7157,Z35⟩,⟨Z1032,(R Z5233 u93 93),Z1032,Z1032⟩,⟨(R u38 Z1928 38),(R (R Z5665 u42 42) u48 48),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z3339,Z6366,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4930 u14 14) u48 48),Z7501,(R u7 Z314 7)⟩,⟨Z1199,(R (R Z5339 u90 90) u93 93),Z1199,Z1199⟩,⟨(R u76 Z2284 76),(R Z5805 u107 107),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3547,(R Z6534 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z5034 u14 14) u45 45),Z7714,(R Z515 u12 12)⟩,⟨(R u126 Z1542 126),(R Z5436 u48 48),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2638 u52 52),Z6018,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3806,(R Z6733 u80 80),Z3806,Z3806⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R Z5129 u84 84) u107 107),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1712,(R (R Z5550 u42 42) u93 93),Z1712,Z1712⟩,⟨(R u121 Z2959 121),(R Z6194 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4151 u42 42) u84 84),Z6856,(R (R Z4151 u42 42) u84 84),(R (R Z4151 u42 42) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4575 u42 42) u117 117),(R Z7238 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5257,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R Z5686 u45 45),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3386,Z6408,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4958 u14 14) u45 45),(R Z7547 u104 104),(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),(R Z5361 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2427 u45 45),(R (R Z5833 u45 45) u117 117),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3594,Z6580,Z3594,Z3594⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5063 u42 42) u84 84),(R Z7751 u28 28),(R u76 Z592 76)⟩,⟨Z1574,(R Z5472 u42 42),Z1574,Z1574⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6064 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3861,Z6756,Z3861,Z3861⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5159 u84 84) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1770,(R Z5576 u93 93),Z1770,Z1770⟩,⟨(R u57 Z3031 57),(R Z6236 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4226 u48 48),Z6911,(R Z4226 u48 48),(R Z4226 u48 48)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4643 u45 45),Z7309,(R Z162 u12 12)⟩,⟨Z1125,(R Z5290 u45 45),Z1125,Z1125⟩,⟨(R u121 Z2119 121),(R (R Z5759 u42 42) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3445,Z6446,Z3445,Z3445⟩⟩,⟨⟨Z387,(R (R Z4981 u14 14) u42 42),(R Z7591 u28 28),Z387⟩,⟨(R Z1363 u28 28),(R (R (R Z5390 u45 45) u48 48) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z5954,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3651,Z6632,Z3651,Z3651⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R Z5081 u48 48) u84 84) u90 90),(R Z7798 u104 104),(R Z649 u93 93)⟩,⟨(R Z1605 u93 93),(R Z5493 u48 48),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2838,(R Z6110 u80 80),Z2838,Z2838⟩,⟨(R Z3935 u42 42),Z6799,(R Z3935 u42 42),(R Z3935 u42 42)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5179 u84 84) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1820,(R Z5611 u42 42),Z1820,Z1820⟩,⟨(R Z3120 u128 128),Z6284,(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R Z4291 u90 90),Z6985,(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4405 u93 93) u117 117),Z7088,(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R Z5213 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 Z1864 116),(R Z5636 u48 48),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z3260 u128 128),(R Z6338 u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4904 u14 14) u84 84),(R Z7461 u80 80),(R Z268 u14 14)⟩,⟨(R u71 Z1169 71),(R (R Z5319 u45 45) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2209,(R (R (R Z5789 u45 45) u48 48) u107 107),Z2209,Z2209⟩,⟨Z3517,Z6502,Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z462 u12 12) u14 14) u42 42),(R (R (R Z5017 u14 14) u42 42) u117 117),(R Z7643 u28 28),(R (R (R Z462 u12 12) u14 14) u42 42)⟩,⟨Z1427,(R (R Z5422 u93 93) u107 107),Z1427,Z1427⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5994,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3776,Z6698,Z3776,Z3776⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5110 u84 84) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1677 1),(R (R Z5525 u48 48) u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2947 57),Z6166,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4099 u14 14),(R Z6840 u28 28),(R Z4099 u14 14),(R Z4099 u14 14)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4486 u48 48),Z7181,(R u1 Z39 1)⟩,⟨Z1047,(R Z5240 u48 48),Z1047,Z1047⟩,⟨(R u46 (R u38 Z1939 38) 46),(R Z5670 u42 42),(R u46 (R u38 Z1939 38) 46),(R u46 (R u38 Z1939 38) 46)⟩,⟨Z3353,Z6376,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4939 u14 14) u90 90),(R Z7512 u28 28),(R u71 Z319 71)⟩,⟨(R Z1207 u56 56),(R (R Z5344 u45 45) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2289 u107 107),(R Z5816 u107 107),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3564,(R Z6544 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5038 u14 14) u48 48) u117 117),Z7729,(R u76 Z522 76)⟩,⟨Z1554,Z5441,Z1554,Z1554⟩,⟨(R u116 Z2646 116),Z6030,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3823,(R Z6738 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5134 u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,(R (R (R Z5559 u45 45) u48 48) u93 93),Z1746,Z1746⟩,⟨(R u121 Z2963 121),Z6202,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4163 u48 48) u84 84),Z6860,(R (R Z4163 u48 48) u84 84),(R (R Z4163 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4595 u48 48) u107 107),(R Z7254 u28 28),Z87⟩,⟨Z1105,(R Z5271 u42 42),Z1105,Z1105⟩,⟨(R u71 Z2021 71),(R Z5691 u48 48),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3413,Z6416,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4962 u14 14) u117 117),Z7561,(R u7 Z336 7)⟩,⟨(R u57 Z1250 57),(R (R (R Z5375 u42 42) u48 48) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2435,(R (R Z5839 u48 48) u117 117),Z2435,Z2435⟩,⟨Z3611,Z6588,Z3611,Z3611⟩⟩,⟨⟨(R u76 Z596 76),(R Z5067 u84 84),(R (R Z7760 u28 28) u104 104),(R u76 Z596 76)⟩,⟨Z1584,(R Z5476 u107 107),Z1584,Z1584⟩,⟨Z2735,Z6076,Z2735,Z2735⟩,⟨Z3866,Z6761,Z3866,Z3866⟩⟩,⟨⟨Z873,(R (R (R Z5165 u45 45) u48 48) u84 84),Z873,Z873⟩,⟨Z1787,(R (R Z5583 u93 93) u117 117),Z1787,Z1787⟩,⟨(R u121 Z3045 121),Z6244,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨Z4235,(R Z6939 u80 80),Z4235,Z4235⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4655 u48 48),(R Z7333 u28 28),(R u76 Z178 76)⟩,⟨Z1129,(R (R Z5294 u48 48) u117 117),Z1129,Z1129⟩,⟨Z2164,(R (R Z5763 u42 42) u45 45),Z2164,Z2164⟩,⟨Z3470,(R Z6456 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z396 1),(R Z4986 u14 14),(R Z7596 u28 28),(R u1 Z396 1)⟩,⟨Z1368,(R (R Z5395 u45 45) u90 90),Z1368,Z1368⟩,⟨(R u57 Z2512 57),Z5962,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3668,Z6644,Z3668,Z3668⟩⟩,⟨⟨Z684,(R (R Z5086 u84 84) u90 90),(R Z7809 u104 104),Z684⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5502,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2843,Z6118,Z2843,Z2843⟩,⟨(R (R Z4052 u14 14) u84 84),Z6809,(R (R Z4052 u14 14) u84 84),(R (R Z4052 u14 14) u84 84)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5186 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1827,(R Z5616 u42 42),Z1827,Z1827⟩,⟨(R u126 Z3199 126),(R Z6298 u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R Z4307 u90 90),(R (R Z6996 u28 28) u104 104),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36154 ok36154)
