import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s28840 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150359763266782461976) (lf 57349) (lf 57349)) (node (lf 97318390243469) (lf 918844287629197370) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 1130534359092019232) (lf 13893198023) (lf 13893198023)) (node (lf 3293467) (lf 101166881308694) (lf 3293467) (lf 3293467))) (node (node (lf 253969) (lf 1035911484293300248) (lf 253969) (lf 253969)) (node (lf 1499191) (lf 8486529200181396406336) (lf 1499191) (lf 1499191)) (node (lf 15101321375) (lf 1130534361507938372) (lf 15101321375) (lf 15101321375)) (node (lf 3293515) (lf 738678305724858400) (lf 3293515) (lf 3293515))) (node (node (lf 10805780629) (lf 1116987274044571692) (lf 10805780629) (lf 10805780629)) (node (lf 864796144299327662) (lf 125359359688804) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1117020816129425608) (lf 7453205258689818394636) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 116558434230296) (lf 8781559997477323096102) (lf 116558434230296) (lf 116558434230296))) (node (node (lf 15235063971) (lf 7379535399074901999670) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 134705744805900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023607) (lf 6125057704176870785044) (lf 2023607) (lf 2023607)) (node (lf 112163071459339) (lf 1044949476047454278) (lf 112163071459339) (lf 112163071459339)))) (node (node (node (lf 1335443) (lf 918834389742698520) (lf 1335443) (lf 1335443)) (node (lf 4228243499) (lf 123159933567034) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322191048) (lf 1130496976098770982) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3244331) (lf 936853181466918934) (lf 3244331) (lf 3244331))) (node (node (lf 2214731789) (lf 7379517379178834346028) (lf 2214731789) (lf 2214731789)) (node (lf 1107989974287311014) (lf 1026937276695609416) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 15369789635) (lf 1130534362313244752) (lf 15369789635) (lf 15369789635)) (node (lf 3342687) (lf 7453340377673756033056) (lf 3342687) (lf 3342687))) (node (node (lf 1812111373) (lf 102261695397940) (lf 1812111373) (lf 1812111373)) (node (lf 106115557171361) (lf 15034171498) (lf 106115557171361) (lf 106115557171361)) (node (lf 8523735119) (lf 1044931879968833548) (lf 8523735119) (lf 8523735119)) (node (lf 94567328989228) (lf 999892582073565226) (lf 94567328989228) (lf 94567328989228))) (node (node (lf 94569074278532) (lf 864791191127326774) (lf 94569074278532) (lf 94569074278532)) (node (lf 128106595147973) (lf 134705744871444) (lf 128106595147973) (lf 128106595147973)) (node (lf 2056429) (lf 6494019607249497178132) (lf 2056429) (lf 2056429)) (lf 13691076619))) (node (node (node (lf 13221601413) (lf 7379562404179991855128) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 1116994970223198266) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 1130507971483648042) (lf 14698569875) (lf 14698569875)) (node (lf 3424567) (lf 7231844337501482516506) (lf 3424567) (lf 3424567))) (node (node (lf 1204243) (lf 8412580083304722071596) (lf 1204243) (lf 1204243)) (node (lf 1414164371814563866) (lf 109959619362888) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 130307497435301) (lf 828743704692031500) (lf 130307497435301) (lf 130307497435301)) (node (lf 3285391) (lf 7010528450110397169700) (lf 3285391) (lf 3285391))) (node (node (lf 4228112407) (lf 1026930672914726964) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 125359358984292) (lf 14161584323) (lf 14161584323)) (node (lf 1666396739890462770) (lf 999876089399148556) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 125351036878855) (lf 999895880608448560) (lf 125351036878855) (lf 125351036878855))) (node (node (lf 1035927981531652258) (lf 119860995997750) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8043708269824413548682) (lf 138003608223766) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17249018049) (lf 882786896731209748) (lf 17249018049) (lf 17249018049)) (lf 125358956437604))) (node (node (node (lf 106507) (lf 123159530635288) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 1026937276158738496) (lf 1466419) (lf 1466419)) (node (lf 1549304248486395928) (lf 138002266783818) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3506497) (lf 909828290133966874) (lf 3506497) (lf 3506497))) (node (node (lf 83572884127876) (lf 1026937274816561196) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564735) (lf 136354475901048) (lf 1564735) (lf 1564735)) (node (lf 131407143526567) (lf 127552744243212) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539321) (lf 828759099599880230) (lf 3539321) (lf 3539321))) (node (node (lf 123705863905425) (lf 126458467762228) (lf 123705863905425) (lf 123705863905425)) (node (lf 125908377182403) (lf 137998104707084) (lf 125908377182403) (lf 125908377182403)) (node (lf 9224480056518695862450) (lf 7305604288900155785236) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 100064014286859) (lf 127558248497246) (lf 100064014286859) (lf 100064014286859))) (node (node (lf 837765199679471754) (lf 1026920777712959542) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062963875027648652) (lf 1130525562596212762) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3162383) (lf 792721498568917014) (lf 3162383) (lf 3162383)) (lf 1117018061242564708)))) (node (node (node (node (lf 286731) (lf 112160387006488) (lf 286731) (lf 286731)) (node (lf 6936768500368374268044) (lf 900822188511789114) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714439) (lf 1130500274499485732) (lf 16040714439) (lf 16040714439)) (node (lf 3211553) (lf 909823886718533654) (lf 3211553) (lf 3211553))) (node (node (lf 1187979) (lf 837764092583641132) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578662) (lf 1116998268758081600) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 141302345490641) (lf 1130525565549002822) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244369) (lf 747685504979615776) (lf 3244369) (lf 3244369))) (node (node (lf 101165808427156) (lf 112162400288820) (lf 101165808427156) (lf 101165808427156)) (node (lf 860289795624386718) (lf 15034122366) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1630363545429098570) (lf 7453223273088327909388) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 819749693805658123) (lf 909828291207708714) (lf 819749693805658123) (lf 819749693805658123))) (node (node (lf 12013887651) (lf 1008908583326662710) (lf 12013887651) (lf 12013887651)) (node (lf 13893181639) (lf 1130491477332590612) (lf 13893181639) (lf 13893181639)) (node (lf 206716307161176) (lf 7305649324896429572116) (lf 206716307161176) (lf 206716307161176)) (node (lf 119859652853771) (lf 1044949476315889738) (lf 119859652853771) (lf 119859652853771)))) (node (node (node (lf 1089541) (lf 819738703521300504) (lf 1089541) (lf 1089541)) (node (lf 7449600047) (lf 1117012566838542394) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322158224) (lf 1130507971215212582) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3375405) (lf 127556636950550) (lf 3375405) (lf 3375405))) (node (node (lf 5436088337) (lf 8412535047308448284716) (lf 5436088337) (lf 5436088337)) (node (lf 136901614297241) (lf 116561655349320) (lf 136901614297241) (lf 136901614297241)) (node (lf 1035953273856082082) (lf 134706147213400) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424613) (lf 7453376406470775062560) (lf 3424613) (lf 3424613))) (node (node (lf 270357) (lf 112163071459380) (lf 270357) (lf 270357)) (node (lf 7121298999747529801888) (lf 125358956167268) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040902830) (lf 127555697999884) (lf 16040902830) (lf 16040902830)) (node (lf 100059182432267) (lf 891813893100847152) (lf 100059182432267) (lf 100059182432267))) (node (node (lf 125355869642884) (lf 954873084379725878) (lf 125355869642884) (lf 125355869642884)) (node (lf 15638012103) (lf 134700912082966) (lf 15638012103) (lf 15638012103)) (node (lf 2105533) (lf 7231916391796985692180) (lf 2105533) (lf 2105533)) (lf 14631469063))) (node (node (node (lf 188423) (lf 1008911879848329240) (lf 188423) (lf 188423)) (node (lf 4362477613) (lf 954873085050814528) (lf 4362477613) (lf 4362477613)) (node (lf 1098995421161226388) (lf 1130525563669954602) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3473723) (lf 720660608680460314) (lf 3473723) (lf 3473723))) (node (node (lf 10403094675) (lf 918844286689673260) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276699) (lf 126458065944678) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003074083391570215076) (lf 7453151215494289850380) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457393) (lf 828759099465662500) (lf 3457393) (lf 3457393))) (node (node (lf 12819112095) (lf 15034056756) (lf 12819112095) (lf 12819112095)) (node (lf 15235342531) (lf 15033417834) (lf 15235342531) (lf 15235342531)) (node (lf 2007251) (lf 720657306387398676) (lf 2007251) (lf 2007251)) (node (lf 7113965579) (lf 104465953390654) (lf 7113965579) (lf 7113965579))) (node (node (lf 19864616996) (lf 116560447225910) (lf 19864616996) (lf 19864616996)) (node (lf 981897982089117834) (lf 1103469879971020826) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3227907) (lf 8191264177221939052564) (lf 3227907) (lf 3227907)) (lf 136354072715384))) (node (node (node (lf 1155211) (lf 1117009266021957656) (lf 1155211) (lf 1155211)) (node (lf 3959873587) (lf 116561118478400) (lf 3959873587) (lf 3959873587)) (node (lf 122610245001371) (lf 16846225592) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195205) (lf 855768597501820954) (lf 3195205) (lf 3195205))) (node (node (lf 116558434312324) (lf 123159933452332) (lf 116558434312324) (lf 116558434312324)) (node (lf 69823216705591) (lf 125358016807012) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805189808295) (lf 7010456379322219577356) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359103) (lf 891813892429758502) (lf 3359103) (lf 3359103))) (node (node (lf 1008894837821472912) (lf 125359358771252) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 117111478853765) (lf 1130491476795719692) (lf 117111478853765) (lf 117111478853765)) (node (lf 2023543) (lf 1044919785877618708) (lf 2023543) (lf 2023543)) (node (lf 119859250815034) (lf 1044943977952362558) (lf 119859250815034) (lf 119859250815034))) (node (node (lf 24741897609229) (lf 1035927978309894198) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 1130493677161185312) (lf 6376005711) (lf 6376005711)) (node (lf 3293455) (lf 1071944679626637334) (lf 3293455) (lf 3293455)) (lf 126452293746699)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026904284635496472) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709974640019669132) (lf 1035940076964331578) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465225) (lf 1103489671851704356) (lf 5436465225) (lf 5436465225)) (node (lf 3227943) (lf 111063023042582) (lf 3227943) (lf 3227943))) (node (node (lf 1302667) (lf 116559775694892) (lf 1302667) (lf 1302667)) (node (lf 101717107957927) (lf 119860459274312) (lf 101717107957927) (lf 101717107957927)) (node (lf 140752589668512) (lf 1130517869235929162) (lf 140752589668512) (lf 140752589668512)) (node (lf 3227993) (lf 7305703374689027883040) (lf 3227993) (lf 3227993))) (node (node (lf 837756402512576650) (lf 1026920777309929524) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 175926223028256) (lf 126458065141862) (lf 175926223028256) (lf 175926223028256)) (node (lf 15906676941) (lf 7010510422517748121612) (lf 15906676941) (lf 15906676941)) (node (lf 864785690750451723) (lf 855777393594843178) (lf 864785690750451723) (lf 864785690750451723))) (node (node (lf 6778298403) (lf 837769594705231926) (lf 6778298403) (lf 6778298403)) (node (lf 15503843527) (lf 1130496974890811412) (lf 15503843527) (lf 15503843527)) (node (lf 1153058410315284712) (lf 6494001592850987663380) (lf 1153058410315284712) (lf 1153058410315284712)) (node (lf 112163608395783) (lf 127557308186704) (lf 112163608395783) (lf 112163608395783)))) (node (node (node (lf 4630683653) (lf 954865385784950808) (lf 4630683653) (lf 4630683653)) (node (lf 16040468655) (lf 123157785428026) (lf 16040468655) (lf 16040468655)) (node (lf 1745107) (lf 134701315194918) (lf 1745107) (lf 1745107)) (node (lf 3522861) (lf 127557308121110) (lf 3522861) (lf 3522861))) (node (node (lf 11879456909) (lf 7379535393577343860780) (lf 11879456909) (lf 11879456909)) (node (lf 136351858475160) (lf 1117012567778066504) (lf 136351858475160) (lf 136351858475160)) (node (lf 1603336999258325028) (lf 138004683096174) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408231) (lf 1044946174962384928) (lf 3408231) (lf 3408231))) (node (node (lf 1302559) (lf 1026926274868150324) (lf 1302559) (lf 1302559)) (node (lf 9445602264933327044768) (lf 1117019166055792742) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449747505) (lf 7453376395475658784780) (lf 7449747505) (lf 7449747505)) (node (lf 13690634247) (lf 1071957878195994672) (lf 13690634247) (lf 13690634247))) (node (node (lf 88859811120685952352403462) (lf 900819988146356278) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15638077641) (lf 137999849668630) (lf 15638077641) (lf 15638077641)) (node (lf 1153058959936815292) (lf 792714904183635988) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 14227947531))) (node (node (node (lf 13490135173) (lf 8486403077401597247512) (lf 13490135173) (lf 13490135173)) (node (lf 401425) (lf 900825487046672448) (lf 401425) (lf 401425)) (node (lf 14899888326) (lf 1130507971886301232) (lf 14899888326) (lf 14899888326)) (node (lf 3277119) (lf 828753601236353050) (lf 3277119) (lf 3277119))) (node (node (lf 14161240211) (lf 116561924161580) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 15034171596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13208400242012121219142) (lf 1044916486805815308) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391859) (lf 909828290805055524) (lf 3391859) (lf 3391859))) (node (node (lf 14966841503) (lf 15034122292) (lf 14966841503) (lf 14966841503)) (node (lf 1459205866317692932) (lf 125352782151780) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 2023635) (lf 909808493555531796) (lf 2023635) (lf 2023635)) (node (lf 837769590141796363) (lf 909835988728627270) (lf 837769590141796363) (lf 837769590141796363))) (node (node (lf 90068884478223274941366282) (lf 1026940574022533174) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 1130496975293464602) (lf 112713566560397) (lf 112713566560397)) (node (lf 3326211) (lf 999880487445659668) (lf 3326211) (lf 3326211)) (lf 126458870415371))) (node (node (node (lf 1155085) (lf 119856968843288) (lf 1155085) (lf 1155085)) (node (lf 12550824099) (lf 119859653197888) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956382669815962) (lf 1130517868430622782) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211591) (lf 909811793030365210) (lf 3211591) (lf 3211591))) (node (node (lf 10256632915856673923078) (lf 119858311184428) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 96114251527134608856825886) (lf 13691240554) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9076870067985174806694) (lf 7674539165976971395084) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473791) (lf 999900283486847014) (lf 3473791) (lf 3473791))) (node (node (lf 1335331) (lf 15033417780) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 1103475376589717516) (lf 125907840311429) (lf 125907840311429)) (node (lf 8523800679) (lf 7010483405318030360596) (lf 8523800679) (lf 8523800679)) (node (lf 1035930175722176523) (lf 8781560010671462629438) (lf 1035930175722176523) (lf 1035930175722176523))) (node (node (lf 1351106279510458380) (lf 7379562422871689527354) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731147) (lf 138001058627616) (lf 7449731147) (lf 7449731147)) (node (lf 3211543) (lf 909817289648668694) (lf 3211543) (lf 3211543)) (lf 9329164394)))) (node (node (node (node (lf 1597573) (lf 83571339853848) (lf 1597573) (lf 1597573)) (node (lf 3288719399) (lf 123159530913850) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573321) (lf 1103496268921569316) (lf 123709085573321) (lf 123709085573321)) (node (lf 3424553) (lf 130854232637462) (lf 3424553) (lf 3424553))) (node (node (lf 1695903) (lf 1116987273641361452) (lf 1695903) (lf 1695903)) (node (lf 855785096552530086) (lf 112163608674376) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 6913040483) (lf 134704133767248) (lf 6913040483) (lf 6913040483)) (node (lf 3162463) (lf 1044931881311010848) (lf 3162463) (lf 3162463))) (node (node (lf 8043618172539877081226) (lf 900822184887795764) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691389089) (lf 14228111466) (lf 106115691389089) (lf 106115691389089)) (node (lf 7449960551) (lf 1044928581433901068) (lf 7449960551) (lf 7449960551)) (node (lf 1026915279751708679) (lf 909820589123387434) (lf 1026915279751708679) (lf 1026915279751708679))) (node (node (lf 6778429477) (lf 981890284097372214) (lf 6778429477) (lf 6778429477)) (node (lf 48933166964805) (lf 1130514567077117972) (lf 48933166964805) (lf 48933166964805)) (node (lf 1153058410180968632) (lf 7453232284685629177876) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 14631403531))) (node (node (node (lf 1351813) (lf 8486340027006813945880) (lf 1351813) (lf 1351813)) (node (lf 12819226791) (lf 9150611983537613340730) (lf 12819226791) (lf 12819226791)) (node (lf 1794259) (lf 1130534359494672422) (lf 1794259) (lf 1794259)) (node (lf 3473717) (lf 6125039693076896153626) (lf 3473717) (lf 3473717))) (node (node (lf 1712273) (lf 837764097147093036) (lf 1712273) (lf 1712273)) (node (lf 34638576115755) (lf 123158724952136) (lf 34638576115755) (lf 34638576115755)) (node (lf 128108474425509) (lf 6051198665889813790732) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391851) (lf 1071984265401319456) (lf 3391851) (lf 3391851))) (node (node (lf 6375612447) (lf 105561572507700) (lf 6375612447) (lf 6375612447)) (node (lf 5570601027) (lf 136354072608888) (lf 5570601027) (lf 5570601027)) (node (lf 974947) (lf 8191264172823892541452) (lf 974947) (lf 974947)) (node (lf 14630871092) (lf 8781541988576371720240) (lf 14630871092) (lf 14630871092))) (node (node (lf 100067236438178) (lf 123158994010166) (lf 100067236438178) (lf 100067236438178)) (node (lf 12175328513094792527882) (lf 138001460477974) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1720444884563640382) (lf 1071957876316946452) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 14228111371))) (node (node (node (lf 13422952580) (lf 119860458881048) (lf 13422952580) (lf 13422952580)) (node (lf 105564995961004) (lf 1035940077366984768) (lf 105564995961004) (lf 105564995961004)) (node (lf 135254830104774) (lf 1130534360165761072) (lf 135254830104774) (lf 135254830104774)) (node (lf 3375425) (lf 7453250302382673575962) (lf 3375425) (lf 3375425))) (node (node (lf 3556974613) (lf 112161729626156) (lf 3556974613) (lf 3556974613)) (node (lf 12953559227) (lf 136354073247864) (lf 12953559227) (lf 12953559227)) (node (lf 131407277777095) (lf 738667307118805004) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424633) (lf 909817290588504100) (lf 3424633) (lf 3424633))) (node (node (lf 35736342700049) (lf 136353669906484) (lf 35736342700049) (lf 35736342700049)) (node (lf 117111478853827) (lf 1117019159881777254) (lf 117111478853827) (lf 117111478853827)) (node (lf 2056371) (lf 6272586620770541846548) (lf 2056371) (lf 2056371)) (node (lf 123157517262902) (lf 127556906319946) (lf 123157517262902) (lf 123157517262902))) (node (node (lf 6862972516324592599178) (lf 119858982273078) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1062963875027697860) (lf 1130512368456482842) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3383707) (lf 720660604922314774) (lf 3383707) (lf 3383707)) (lf 15033417739))) (node (node (node (lf 774698310208405636) (lf 123155503890456) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 169328347856916) (lf 1035951072483262528) (lf 169328347856916) (lf 169328347856916)) (node (lf 1576329145188204574) (lf 138004280098878) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3342663) (lf 127553684307994) (lf 3342663) (lf 3342663))) (node (node (lf 48929945346069) (lf 9150611975841031946284) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691405471) (lf 126458468663398) (lf 106115691405471) (lf 106115691405471)) (node (lf 136904835899593) (lf 828750301761896460) (lf 136904835899593) (lf 136904835899593)) (node (lf 864774695634010119) (lf 7453376409769309945894) (lf 864774695634010119) (lf 864774695634010119))) (node (node (lf 3422904355) (lf 126452293746740) (lf 3422904355) (lf 3422904355)) (node (lf 8412670170696942895236) (lf 138001058463756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2040055) (lf 7674566191972782178324) (lf 2040055) (lf 2040055)) (node (lf 1116994971498381370) (lf 1071984267414585406) (lf 1116994971498381370) (lf 1116994971498381370))) (node (node (lf 97318390292621) (lf 1008911882130030650) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 1130517866417356832) (lf 14027448523) (lf 14027448523)) (node (lf 3326231) (lf 792726996127137814) (lf 3326231) (lf 3326231)) (lf 7379472332187444281368))))) (node (node (node (node (node (lf 155653) (lf 819738698689445912) (lf 155653) (lf 155653)) (node (lf 103915728511117) (lf 954873084648161338) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972619) (lf 1103475378200330276) (lf 14966972619) (lf 14966972619)) (node (lf 3490077) (lf 855780690384781334) (lf 3490077) (lf 3490077))) (node (node (lf 385041) (lf 1116976278525526040) (lf 385041) (lf 385041)) (node (lf 34638307680279) (lf 1026926275271098432) (lf 34638307680279) (lf 34638307680279)) (node (lf 14967070927) (lf 1130514570432561222) (lf 14967070927) (lf 14967070927)) (node (lf 3342667) (lf 828753601639006240) (lf 3342667) (lf 3342667))) (node (node (lf 101715631349909) (lf 837769590141796404) (lf 101715631349909) (lf 101715631349909)) (node (lf 864796144299327646) (lf 126458871316582) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 136355080093896) (lf 7674566187574735667212) (lf 136355080093896) (lf 136355080093896)) (node (lf 119856969113624) (lf 7453277332776530870314) (lf 119856969113624) (lf 119856969113624))) (node (node (lf 11476983971) (lf 918836590779252790) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106405347334) (lf 1130534357749841932) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2039929) (lf 6272631656766815633428) (lf 2039929) (lf 2039929)) (node (lf 116561117970439) (lf 127556637098054) (lf 116561117970439) (lf 116561117970439)))) (node (node (node (lf 1597587) (lf 954863186761662488) (lf 1597587) (lf 1597587)) (node (lf 7449468971) (lf 1026940574290968634) (lf 7449468971) (lf 7449468971)) (node (lf 8265082710607389065360) (lf 1130500274633703462) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3260715) (lf 104459510726678) (lf 3260715) (lf 3260715))) (node (node (lf 3288473613) (lf 918834391084875820) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974220161190) (lf 1035944475950366792) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15369789603) (lf 134705073340504) (lf 15369789603) (lf 15369789603)) (node (lf 3514795) (lf 855771896036704288) (lf 3514795) (lf 3514795))) (node (node (lf 221205) (lf 1116994970222805044) (lf 221205) (lf 221205)) (node (lf 106115288670369) (lf 136354476015736) (lf 106115288670369) (lf 106115288670369)) (node (lf 69826438324327) (lf 909828289194442764) (lf 69826438324327) (lf 69826438324327)) (node (lf 1116987273641295883) (lf 127554758049834) (lf 1116987273641295883) (lf 1116987273641295883))) (node (node (lf 125355869642914) (lf 9150449851752004452406) (lf 125355869642914) (lf 125355869642914)) (node (lf 13490512069) (lf 138004279754772) (lf 13490512069) (lf 13490512069)) (node (lf 2056381) (lf 7453250299084138692628) (lf 2056381) (lf 2056381)) (lf 136353133035531))) (node (node (node (lf 11074183301) (lf 918839887300919320) (lf 11074183301) (lf 11074183301)) (node (lf 4362477615) (lf 102263037968442) (lf 4362477615) (lf 4362477615)) (node (lf 117112149942421) (lf 1130512369530224682) (lf 117112149942421) (lf 117112149942421)) (node (lf 3359035) (lf 7305631313796454940698) (lf 3359035) (lf 3359035))) (node (node (lf 1543675923) (lf 864785693569187884) (lf 1543675923) (lf 1543675923)) (node (lf 1414162721943142426) (lf 14631469260) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9003074085041039229124) (lf 7010429357724455305228) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375473) (lf 7453250307880231714852) (lf 3375473) (lf 3375473))) (node (node (lf 6375596055) (lf 109959619084340) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 126458870448230) (lf 15235326147) (lf 15235326147)) (node (lf 2023669) (lf 1071933684510818316) (lf 2023669) (lf 2023669)) (node (lf 125351036878859) (lf 127555160703024) (lf 125351036878859) (lf 125351036878859))) (node (node (lf 3288653861) (lf 123159530881078) (lf 3288653861) (lf 3288653861)) (node (lf 927853687049044106) (lf 16443572246) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17248821441) (lf 1044943975133790228) (lf 17248821441) (lf 17248821441)) (lf 14630600715))) (node (node (node (lf 221195) (lf 1026937273474383896) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 1035944475413495872) (lf 3691421747) (lf 3691421747)) (node (lf 1549304248486395928) (lf 138002669437008) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3522881) (lf 101165405241370) (lf 3522881) (lf 3522881))) (node (node (lf 954846693886673028) (lf 116559776137260) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356244535) (lf 15034056830) (lf 35738356244535) (lf 35738356244535)) (node (lf 127008828350631) (lf 6125012663782550487052) (lf 127008828350631) (lf 127008828350631)) (node (lf 3187075) (lf 7453277330577507614758) (lf 3187075) (lf 3187075))) (node (node (lf 123708011454617) (lf 14630600756) (lf 123708011454617) (lf 123708011454617)) (node (lf 117111747322053) (lf 1103466580496564236) (lf 117111747322053) (lf 117111747322053)) (node (lf 2040053) (lf 7453178241490100633620) (lf 2040053) (lf 2040053)) (node (lf 864793387331960843) (lf 130857454469230) (lf 864793387331960843) (lf 864793387331960843))) (node (node (lf 1417261) (lf 9150611981338590085174) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 138004279803930) (lf 1695823) (lf 1695823)) (node (lf 3211535) (lf 909815090625380374) (lf 3211535) (lf 3211535)) (lf 125352782102539)))) (node (node (node (node (lf 548875) (lf 116558433517592) (lf 548875) (lf 548875)) (node (lf 8707709976289488486564) (lf 119860459159610) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040845519) (lf 134702523777060) (lf 16040845519) (lf 16040845519)) (node (lf 3244321) (lf 936845484885409814) (lf 3244321) (lf 3244321))) (node (node (lf 1302673) (lf 864785690750517292) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578646) (lf 105561572851776) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025113761) (lf 134705745281094) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342673) (lf 7453250305681208459296) (lf 3342673) (lf 3342673))) (node (node (lf 1269787) (lf 116560446799924) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 125358553514084) (lf 1581121) (lf 1581121)) (node (lf 1630363545429098538) (lf 738667310608580620) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 819749699509993516) (lf 101166478983210) (lf 819749699509993516) (lf 819749699509993516))) (node (node (lf 15235113123) (lf 8412553067204515938358) (lf 15235113123) (lf 15235113123)) (node (lf 127007486189767) (lf 1103472078591655956) (lf 127007486189767) (lf 127007486189767)) (node (lf 25233924184) (lf 7674584206371291693076) (lf 25233924184) (lf 25233924184)) (node (lf 1026926274868150279) (lf 999910174259609674) (lf 1026926274868150279) (lf 1026926274868150279)))) (node (node (node (lf 2483134469) (lf 7084387477402337886232) (lf 2483134469) (lf 2483134469)) (node (lf 11879702699) (lf 119859250708538) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229187940496) (lf 1130512369261789222) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3391789) (lf 936859778536783894) (lf 3391789) (lf 3391789))) (node (node (lf 5436219409) (lf 819749697295401004) (lf 5436219409) (lf 5436219409)) (node (lf 136902151184537) (lf 123159933681736) (lf 136902151184537) (lf 136902151184537)) (node (lf 1876069) (lf 138004682096728) (lf 1876069) (lf 1876069)) (node (lf 3457381) (lf 1044943975939096608) (lf 3457381) (lf 3457381))) (node (node (lf 270349) (lf 116561117970484) (lf 270349) (lf 270349)) (node (lf 9445602264933595545776) (lf 1117018066544164964) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040706222) (lf 7453340366678639755276) (lf 16040706222) (lf 16040706222)) (node (lf 102258474123275) (lf 909828291610361904) (lf 102258474123275) (lf 102258474123275))) (node (node (lf 1368103) (lf 981894682143948854) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 137999446966294) (lf 128107132035269) (lf 128107132035269)) (node (lf 2007277) (lf 7305703368091958116372) (lf 2007277) (lf 2007277)) (lf 14631469195))) (node (node (node (lf 319495) (lf 8412580072309605793816) (lf 319495) (lf 319495)) (node (lf 401453) (lf 981894682815037504) (lf 401453) (lf 401453)) (node (lf 134154714382484) (lf 138004279935018) (lf 134154714382484) (lf 134154714382484)) (node (lf 3522875) (lf 1044923084815204378) (lf 3522875) (lf 3522875))) (node (node (lf 12013707411) (lf 900814490588217388) (lf 12013707411) (lf 12013707411)) (node (lf 105015911211163) (lf 14228750442) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003074085041038983332) (lf 7674512144379207122956) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3482023) (lf 792723700276658212) (lf 3482023) (lf 3482023))) (node (node (lf 14966595743) (lf 125358016593972) (lf 14966595743) (lf 14966595743)) (node (lf 14161633475) (lf 136354475262072) (lf 14161633475) (lf 14161633475)) (node (lf 2007219) (lf 738671705165316116) (lf 2007219) (lf 2007219)) (node (lf 136347495333899) (lf 127556101013566) (lf 136347495333899) (lf 136347495333899))) (node (node (lf 1400875) (lf 1117009268035223606) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 1130491477735243802) (lf 114912724082885) (lf 114912724082885)) (node (lf 3252619) (lf 1044946174157078548) (lf 3252619) (lf 3252619)) (lf 14630764555))) (node (node (node (lf 1269899) (lf 116558434123800) (lf 1269899) (lf 1269899)) (node (lf 12550856883) (lf 123159933616192) (lf 12550856883) (lf 12550856883)) (node (lf 1126021967331868874) (lf 138004682702958) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227973) (lf 7453376403172240179226) (lf 3227973) (lf 3227973))) (node (node (lf 84022336846697872777953286) (lf 1026940573351444524) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823216672815) (lf 1117019165116268646) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870068535266394310) (lf 7231817308207136849932) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3383707) (lf 909828290939273254) (lf 3383707) (lf 3383707))) (node (node (lf 1008911880453079192) (lf 126458870415412) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125907571875973) (lf 1103472078054785036) (lf 125907571875973) (lf 125907571875973)) (node (lf 8523817079) (lf 6051252713483388846100) (lf 8523817079) (lf 8523817079)) (node (lf 123157785034759) (lf 7674755366246876266558) (lf 123157785034759) (lf 123157785034759))) (node (node (lf 26941055082509) (lf 1116992771199942710) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 1130494776672829472) (lf 7449747535) (lf 7449747535)) (node (lf 3326223) (lf 765702099425329174) (lf 3326223) (lf 3326223)) (lf 136347495776267)))) (node (node (node (node (lf 1138821) (lf 1035911484024455192) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488437388) (lf 112162669150266) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436416017) (lf 1103490771363348516) (lf 5436416017) (lf 5436416017)) (node (lf 3260711) (lf 114361557975062) (lf 3260711) (lf 3260711))) (node (node (lf 1433739) (lf 119858310578220) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 123158994157640) (lf 105015777091751) (lf 105015777091751)) (node (lf 1153045214564843680) (lf 1130525565817438282) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3277145) (lf 7453277327278972731424) (lf 3277145) (lf 3277145))) (node (node (lf 981871590588432522) (lf 100062672109620) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 175926222913568) (lf 1117019165653139558) (lf 175926222913568) (lf 175926222913568)) (node (lf 15906676909) (lf 7453232280287582666764) (lf 15906676909) (lf 15906676909)) (node (lf 116559776407596) (lf 8781505956480817807402) (lf 116559776407596) (lf 116559776407596))) (node (node (lf 55528894275619) (lf 7379562420672666271798) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035941177416278210) (lf 1103478675661520916) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 9445854497302812360888) (lf 828753600833699860) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 112163608944712) (lf 1071984268622544976) (lf 112163608944712) (lf 112163608944712)))) (node (node (node (lf 4630814725) (lf 981886983549173784) (lf 4630814725) (lf 4630814725)) (node (lf 11745452199) (lf 1117015865373425722) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 137999850078246) (lf 14698586323) (lf 14698586323)) (node (lf 3375413) (lf 130849266401302) (lf 3375413) (lf 3375413))) (node (node (lf 14026940557) (lf 918836590108164140) (lf 14026940557) (lf 14026940557)) (node (lf 1116998273120780440) (lf 119860190232648) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1603336999258325028) (lf 666609712141336588) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424615) (lf 1044949473497317408) (lf 3424615) (lf 3424615))) (node (node (lf 2214846491) (lf 1035933474257109044) (lf 2214846491) (lf 2214846491)) (node (lf 9445602263833815416992) (lf 126458467958886) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 24696963152) (lf 1044943974596919308) (lf 24696963152) (lf 24696963152)) (node (lf 13690634251) (lf 7453340386469849055280) (lf 13690634251) (lf 13690634251))) (node (node (lf 100617059360931) (lf 900819989488533558) (lf 100617059360931) (lf 100617059360931)) (node (lf 1663051) (lf 138000118136854) (lf 1663051) (lf 1663051)) (node (lf 69826975096895) (lf 1044931880505704468) (lf 69826975096895) (lf 69826975096895)) (lf 14228217962))) (node (node (node (lf 13490135185) (lf 900803495471939608) (lf 13490135185) (lf 13490135185)) (node (lf 106114751783085) (lf 116561924325440) (lf 106114751783085) (lf 106114751783085)) (node (lf 16510599378) (lf 1130514568956166192) (lf 16510599378) (lf 16510599378)) (node (lf 3309887) (lf 7010510430214329516058) (lf 3309887) (lf 3309887))) (node (node (lf 945853788618653843) (lf 119860459044908) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 9224227824150619963546) (lf 125358956970084) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13208400242012121219110) (lf 8781316788803793485836) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3252619) (lf 127555698196516) (lf 3252619) (lf 3252619))) (node (node (lf 999903581619609754) (lf 125358553464884) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 11953940559313576148996) (lf 1117018060370149476) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2023603) (lf 81369766215700) (lf 2023603) (lf 2023603)) (node (lf 837769595577647158) (lf 127556637884486) (lf 837769595577647158) (lf 837769595577647158))) (node (node (lf 90068884532267570048622602) (lf 1035947773277290550) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130306155323589) (lf 1130500273828397082) (lf 130306155323589) (lf 130306155323589)) (node (lf 3449251) (lf 127553281654804) (lf 3449251) (lf 3449251)) (lf 15033253899))) (node (node (node (lf 9887652990688889487364) (lf 1117012564556840984) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550824083) (lf 1117012567241195584) (lf 12550824083) (lf 12550824083)) (node (lf 1826911) (lf 134702925807678) (lf 1826911) (lf 1826911)) (node (lf 3227975) (lf 1044946174559731738) (lf 3227975) (lf 3227975))) (node (node (lf 10256632915856606773254) (lf 1026943871886327852) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 96114251527134608588390430) (lf 136353133084792) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 136904835916005) (lf 693631314334793740) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539327) (lf 127555698212902) (lf 3539327) (lf 3539327))) (node (node (lf 2617548835) (lf 1035953265466703924) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 1130496974353940492) (lf 125908377182341) (lf 125908377182341)) (node (lf 8523800631) (lf 7231844334202947633172) (lf 8523800631) (lf 8523800631)) (node (lf 102261695397899) (lf 1044949475510583358) (lf 102261695397899) (lf 102261695397899))) (node (node (lf 1351104630041640972) (lf 918839889582620730) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 1130507970812559392) (lf 6375989319) (lf 6375989319)) (node (lf 3227927) (lf 90165859352598) (lf 3227927) (lf 3227927)) (lf 136348771008632)))) (node (node (node (node (lf 1204363) (lf 6863008534118911098904) (lf 1204363) (lf 1204363)) (node (lf 4228259887) (lf 116560715661370) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556937) (lf 134701180977188) (lf 123709085556937) (lf 123709085556937)) (node (lf 3457321) (lf 882809985133166614) (lf 3457321) (lf 3457321))) (node (node (lf 1695919) (lf 94566456131628) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925158) (lf 1117004871196672072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181475939) (lf 1130525566220091472) (lf 7181475939) (lf 7181475939)) (node (lf 3244383) (lf 909828290536620064) (lf 3244383) (lf 3244383))) (node (node (lf 2214813717) (lf 116560715268148) (lf 2214813717) (lf 2214813717)) (node (lf 106115691323553) (lf 136353669955704) (lf 106115691323553) (lf 106115691323553)) (node (lf 8523735147) (lf 828759097855049740) (lf 8523735147) (lf 8523735147)) (node (lf 1026915279751708683) (lf 1044946175633473578) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 55528894341157) (lf 1008911881861595190) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 134700107235348) (lf 48933703852103) (lf 48933703852103)) (node (lf 2056411) (lf 7674593213570546450452) (lf 2056411) (lf 2056411)) (lf 14631403659))) (node (node (node (lf 1613957) (lf 837753100688637976) (lf 1613957) (lf 1613957)) (node (lf 16040452263) (lf 1026922978078392378) (lf 16040452263) (lf 16040452263)) (node (lf 1728707) (lf 1103478677137915946) (lf 1728707) (lf 1728707)) (node (lf 3506485) (lf 6272613645666841002010) (lf 3506485) (lf 3506485))) (node (node (lf 11879587985) (lf 7379562415175108132908) (lf 11879587985) (lf 11879587985)) (node (lf 34638576050203) (lf 1117015866312949832) (lf 34638576050203) (lf 34638576050203)) (node (lf 125909316706469) (lf 6124985642184786214924) (lf 125909316706469) (lf 125909316706469)) (node (lf 3441003) (lf 6272640672762163413028) (lf 3441003) (lf 3441003))) (node (node (lf 2080595991) (lf 112163608395828) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 1035953273654001764) (lf 5033746499) (lf 5033746499)) (node (lf 974899) (lf 1044946173620207628) (lf 974899) (lf 974899)) (node (lf 15032811527) (lf 909823887658270768) (lf 15032811527) (lf 15032811527))) (node (node (lf 126455515504802) (lf 1026932877441138742) (lf 126455515504802) (lf 126455515504802)) (node (lf 113813212455107) (lf 138001997414422) (lf 113813212455107) (lf 113813212455107)) (node (lf 1720444884563509310) (lf 7453340371076686266388) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 14228217982))) (node (node (node (lf 13423018116) (lf 123158993764376) (lf 13423018116) (lf 13423018116)) (node (lf 97318457409680) (lf 112163071803456) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426767385) (lf 134702926594110) (lf 66526426767385) (lf 66526426767385)) (node (lf 3408193) (lf 1044928582373425178) (lf 3408193) (lf 3408193))) (node (node (lf 10182836929063844724740) (lf 1117004869317623852) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12685107373) (lf 14631403646) (lf 12685107373) (lf 12685107373)) (node (lf 131407277777063) (lf 765688905285681164) (lf 131407277777063) (lf 131407277777063)) (node (lf 3449251) (lf 999889283538681892) (lf 3449251) (lf 3449251))) (node (node (lf 10625612834976808763408) (lf 14228111412) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 125907571876035) (lf 136347898544234) (lf 125907571876035) (lf 125907571876035)) (node (lf 1859795) (lf 828747003763834900) (lf 1859795) (lf 1859795)) (node (lf 100062672109579) (lf 127557308973136) (lf 100062672109579) (lf 100062672109579))) (node (node (lf 783720904639398026) (lf 1026943872557416502) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 936861435992506508) (lf 1130514567479771162) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3178765) (lf 909811792090447894) (lf 3178765) (lf 3178765)) (lf 1035953265466703883))) (node (node (node (lf 918813498284261508) (lf 1026904285038542872) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1387137825643986964) (lf 123158188081216) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101321435) (lf 1130534361105285182) (lf 15101321435) (lf 15101321435)) (node (lf 3162443) (lf 1071941381092212762) (lf 3162443) (lf 3162443))) (node (node (lf 48930482233367) (lf 1026915281496997932) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691372703) (lf 14631469162) (lf 106115691372703) (lf 106115691372703)) (node (lf 1117020816129425608) (lf 7010483400919983849484) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 900803493189844999) (lf 7674755353052736733222) (lf 900803493189844999) (lf 900803493189844999))) (node (node (lf 11208532131) (lf 136347495776308) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 1130507969470382092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712130743) (lf 720657310145576980) (lf 16712130743) (lf 16712130743)) (node (lf 102263037575179) (lf 999906875724726340) (lf 102263037575179) (lf 102263037575179))) (node (node (lf 95119232770189) (lf 864793390150582330) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 134700912541728) (lf 14027448519) (lf 14027448519)) (node (lf 3490073) (lf 909820588183601174) (lf 3490073) (lf 3490073)) (lf 954857689203441688))))) (node (node (node (node (node (lf 548869) (lf 837753097467363352) (lf 548869) (lf 548869)) (node (lf 130304007577741) (lf 981894682412384314) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 1130496975964553252) (lf 16040714443) (lf 16040714443)) (node (lf 3522845) (lf 882802288551657494) (lf 3522845) (lf 3522845))) (node (node (lf 647215) (lf 1116976278928293912) (lf 647215) (lf 647215)) (node (lf 34638307581975) (lf 9150611986836148224064) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967070879) (lf 1130517868967493702) (lf 14967070879) (lf 14967070879)) (node (lf 3178833) (lf 7010510433512864399392) (lf 3178833) (lf 3178833))) (node (node (lf 12416393365) (lf 864791188308672564) (lf 12416393365) (lf 12416393365)) (node (lf 864796144299262110) (lf 15034122346) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 136355080077512) (lf 720652912099065868) (lf 136355080077512) (lf 136355080077512)) (node (lf 94561490010119) (lf 792726998811541546) (lf 94561490010119) (lf 94561490010119))) (node (node (lf 12013854883) (lf 954865387798216758) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106338197510) (lf 137998641578004) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 206716307161176) (lf 6493992585651732906004) (lf 206716307161176) (lf 206716307161176)) (node (lf 116561117970443) (lf 1044957172628963398) (lf 116561117970443) (lf 116561117970443)))) (node (node (node (lf 1597603) (lf 8412535036313332006936) (lf 1597603) (lf 1597603)) (node (lf 4228243495) (lf 1035947773545726010) (lf 4228243495) (lf 4228243495)) (node (lf 941365585509941392) (lf 134702523793446) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3309867) (lf 127556100014102) (lf 3309867) (lf 3309867))) (node (node (lf 5435957261) (lf 954863188103839788) (lf 5435957261) (lf 5435957261)) (node (lf 106115288719513) (lf 116561655185480) (lf 106115288719513) (lf 106115288719513)) (node (lf 15504007363) (lf 16443572312) (lf 15504007363) (lf 15504007363)) (node (lf 3375461) (lf 1044939577892519968) (lf 3375461) (lf 3375461))) (node (node (lf 221197) (lf 102263037575220) (lf 221197) (lf 221197)) (node (lf 141300197695665) (lf 15034171518) (lf 141300197695665) (lf 141300197695665)) (node (lf 69826438291535) (lf 936849886958714892) (lf 69826438291535) (lf 69826438291535)) (node (lf 1116987274916986924) (lf 1071950177185234986) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 1026915284114751620) (lf 864791192469504054) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035271) (lf 1130534358286712852) (lf 128107132035271) (lf 128107132035271)) (node (lf 2105589) (lf 765693306419363860) (lf 2105589) (lf 2105589)) (lf 136353133191288))) (node (node (node (lf 13221666949) (lf 954868684319883288) (lf 13221666949) (lf 13221666949)) (node (lf 401455) (lf 1116994970625966138) (lf 401455) (lf 401455)) (node (lf 134154714497220) (lf 1130514568553513002) (lf 134154714497220) (lf 134154714497220)) (node (lf 3391803) (lf 7453205266386399789082) (lf 3391803) (lf 3391803))) (node (node (lf 1812111379) (lf 9150449846254446313516) (lf 1812111379) (lf 1812111379)) (node (lf 103916399583387) (lf 15034122444) (lf 103916399583387) (lf 103916399583387)) (node (lf 9003074085041039229092) (lf 7231790286609372577804) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3408241) (lf 765702102512386084) (lf 3408241) (lf 3408241))) (node (node (lf 6375858207) (lf 14228750388) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 1117019166458445926) (lf 13624729795) (lf 13624729795)) (node (lf 2056437) (lf 1071984264059142156) (lf 2056437) (lf 2056437)) (node (lf 125353654517812) (lf 1071984266475061296) (lf 125353654517812) (lf 125353654517812))) (node (node (lf 162730942447652) (lf 1026937275487649846) (lf 162730942447652) (lf 162730942447652)) (node (lf 981897982156300426) (lf 16846225430) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 141303889002688) (lf 7674755343157132083220) (lf 141303889002688) (lf 141303889002688)) (lf 14630871146))) (node (node (node (lf 352267) (lf 1035944472729141272) (lf 352267) (lf 352267)) (node (lf 3959857203) (lf 116561118314560) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066955) (lf 138003608961118) (lf 122610245066955) (lf 122610245066955)) (node (lf 3547567) (lf 127555698114586) (lf 3547567) (lf 3547567))) (node (node (lf 116558434312338) (lf 1117009267364134956) (lf 116558434312338) (lf 116558434312338)) (node (lf 69823350956091) (lf 125358016643172) (lf 69823350956091) (lf 69823350956091)) (node (lf 135805726941351) (lf 6272586616372495335436) (lf 135805726941351) (lf 135805726941351)) (node (lf 3219847) (lf 855785095410728998) (lf 3219847) (lf 3219847))) (node (node (lf 123708011454609) (lf 136354072559668) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840344261) (lf 1130488178260787212) (lf 125907840344261) (lf 125907840344261)) (node (lf 2007269) (lf 7674539170375017906196) (lf 2007269) (lf 2007269)) (node (lf 116560715931706) (lf 882809986475393086) (lf 116560715931706) (lf 116560715931706))) (node (node (lf 26941055131685) (lf 1026920779055136822) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 1130534358689366042) (lf 5436465227) (lf 5436465227)) (node (lf 3244303) (lf 936836688792256534) (lf 3244303) (lf 3244303)) (lf 126450951569419)))) (node (node (node (node (lf 286739) (lf 119856968400920) (lf 286739) (lf 286739)) (node (lf 8707655931444491223180) (lf 123158994042938) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092566125297862) (lf 138001058660388) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3277089) (lf 96762929217558) (lf 3277089) (lf 3277089))) (node (node (lf 1433745) (lf 900814488306352172) (lf 1433745) (lf 1433745)) (node (lf 11437512780695877238806) (lf 1116998269160849472) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140752589668560) (lf 138004280164422) (lf 140752589668560) (lf 140752589668560)) (node (lf 3342675) (lf 765699903489130528) (lf 3342675) (lf 3342675))) (node (node (lf 10404224882845061103626) (lf 119858981683252) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356162593) (lf 1117018066141511780) (lf 35738356162593) (lf 35738356162593)) (node (lf 1630363545428901930) (lf 1044925282898968588) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 837764092583575559) (lf 127555698245674) (lf 837764092583575559) (lf 837764092583575559))) (node (node (lf 8338730055520019054755) (lf 837769593363054646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503794375) (lf 1130493676355878932) (lf 15503794375) (lf 15503794375)) (node (lf 136905775456441) (lf 738671708655091732) (lf 136905775456441) (lf 136905775456441)) (node (lf 105560230330379) (lf 127556905533514) (lf 105560230330379) (lf 105560230330379)))) (node (node (node (lf 4630618117) (lf 7379535382582227583000) (lf 4630618117) (lf 4630618117)) (node (lf 11879702695) (lf 1026943872825851962) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1130514568285077542) (lf 1728595) (lf 1728595)) (node (lf 3440941) (lf 111056580591638) (lf 3440941) (lf 3440941))) (node (node (lf 1187981) (lf 819749698637578284) (lf 1187981) (lf 1187981)) (node (lf 105565532897432) (lf 1026940575230492744) (lf 105565532897432) (lf 105565532897432)) (node (lf 195719848542276) (lf 1130534363252768862) (lf 195719848542276) (lf 195719848542276)) (node (lf 3539301) (lf 7674755349754201849888) (lf 3539301) (lf 3539301))) (node (node (lf 172045) (lf 119859652853812) (lf 172045) (lf 172045)) (node (lf 9445602264933595545760) (lf 125358956331108) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407076245678) (lf 855760900920426508) (lf 131407076245678) (lf 131407076245678)) (node (lf 102263909990452) (lf 936849889374634032) (lf 102263909990452) (lf 102263909990452))) (node (node (lf 3691307043) (lf 1008916279908171830) (lf 3691307043) (lf 3691307043)) (node (lf 14027399365) (lf 134701180551190) (lf 14027399365) (lf 14027399365)) (node (lf 2007229) (lf 7453277320681902964756) (lf 2007229) (lf 2007229)) (lf 15034122379))) (node (node (node (lf 581639) (lf 9150449835259330035736) (lf 581639) (lf 581639)) (node (lf 4362477613) (lf 1008916280579260480) (lf 4362477613) (lf 4362477613)) (node (lf 14967005383) (lf 1130534359763107882) (lf 14967005383) (lf 14967005383)) (node (lf 3211583) (lf 7453223280784909303834) (lf 3211583) (lf 3211583))) (node (node (lf 14161191059) (lf 9150485875051465343020) (lf 14161191059) (lf 14161191059)) (node (lf 102816351084699) (lf 136353670594680) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892455) (lf 666609716570521612) (lf 1892455) (lf 1892455)) (node (lf 3539313) (lf 1044931881579446308) (lf 3539313) (lf 3539313))) (node (node (lf 12819095707) (lf 13691240500) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 1035953267077333092) (lf 15235375299) (lf 15235375299)) (node (lf 2056439) (lf 792714901499068436) (lf 2056439) (lf 2056439)) (node (lf 136348770959412) (lf 909834889216999492) (lf 136348770959412) (lf 136348770959412))) (node (node (lf 58827831877675) (lf 116560447389750) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 1130493676758532122) (lf 114912724082829) (lf 114912724082829)) (node (lf 3260675) (lf 8781559987581718446100) (lf 3260675) (lf 3260675)) (lf 14630871166))) (node (node (node (lf 1400971) (lf 123159933288472) (lf 1400971) (lf 1400971)) (node (lf 12282388643) (lf 1026940574693621824) (lf 12282388643) (lf 12282388643)) (node (lf 1126021967331868826) (lf 1130512370872401982) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260741) (lf 1044943975536443418) (lf 3260741) (lf 3260741))) (node (node (lf 10256524826167014998022) (lf 119858311020588) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823216672799) (lf 126457528434790) (lf 69823216672799) (lf 69823216672799)) (node (lf 9076870068535266394278) (lf 7305604284502109274124) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408255) (lf 936849888703545382) (lf 3408255) (lf 3408255))) (node (node (lf 1008911880453079184) (lf 15033253940) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377247941) (lf 1130493675819008012) (lf 125908377247941) (lf 125908377247941)) (node (lf 8121147495) (lf 6272613642368306118676) (lf 8121147495) (lf 8121147495)) (node (lf 1026922976333217799) (lf 909831584239665214) (lf 1026922976333217799) (lf 1026922976333217799))) (node (node (lf 11068262641749675245580) (lf 100064014712886) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5302214727) (lf 1130496975696117792) (lf 5302214727) (lf 5302214727)) (node (lf 3178773) (lf 792723697592205334) (lf 3178773) (lf 3178773)) (lf 136348770959466)))) (node (node (node (node (lf 1204357) (lf 83569997676568) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 112162669314106) (lf 1433647) (lf 1433647)) (node (lf 1513254010252492816) (lf 1130512369127571492) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3309863) (lf 12348751894) (lf 3309863) (lf 3309863))) (node (node (lf 1695883) (lf 123156845461548) (lf 1695883) (lf 1695883)) (node (lf 135802505339063) (lf 1026932878649098312) (lf 135802505339063) (lf 135802505339063)) (node (lf 140752589553824) (lf 138004280197194) (lf 140752589553824) (lf 140752589553824)) (node (lf 3293529) (lf 7674638256163890004000) (lf 3293529) (lf 3293529))) (node (node (lf 981886983952621706) (lf 100064014286900) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115691421873) (lf 126458065305702) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906480301) (lf 7453250294686092181516) (lf 15906480301) (lf 15906480301)) (node (lf 119858311290924) (lf 1044943976610185258) (lf 119858311290924) (lf 119858311290924))) (node (node (lf 3557138469) (lf 918839889314185270) (lf 3557138469) (lf 3557138469)) (node (lf 1646665) (lf 138001058529300) (lf 1646665) (lf 1646665)) (node (lf 1153058410315284664) (lf 7231871355800711905300) (lf 1153058410315284664) (lf 1153058410315284664)) (node (lf 116561654906887) (lf 1071978764487606360) (lf 116561654906887) (lf 116561654906887)))) (node (node (node (lf 1155205) (lf 1008908581313396760) (lf 1155205) (lf 1155205)) (node (lf 12819226795) (lf 123157785591866) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 1130525563401519142) (lf 14295916739) (lf 14295916739)) (node (lf 3391797) (lf 127558247759894) (lf 3391797) (lf 3391797))) (node (node (lf 1319057) (lf 981886984891351084) (lf 1319057) (lf 1319057)) (node (lf 136352328261784) (lf 1026943873765376072) (lf 136352328261784) (lf 136352328261784)) (node (lf 195719848296484) (lf 5682263784414951669772) (lf 195719848296484) (lf 195719848296484)) (node (lf 3457383) (lf 127554086961184) (lf 3457383) (lf 3457383))) (node (node (lf 2214846487) (lf 105560230330420) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 136354072559722) (lf 4765294659) (lf 4765294659)) (node (lf 24696963120) (lf 7674755338759085572108) (lf 24696963120) (lf 24696963120)) (node (lf 13691346996) (lf 1044942877501194288) (lf 13691346996) (lf 13691346996))) (node (node (lf 127005875298467) (lf 116561924243510) (lf 127005875298467) (lf 127005875298467)) (node (lf 1486230763019452426) (lf 138000520839190) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 69826438225983) (lf 909828289731313684) (lf 69826438225983) (lf 69826438225983)) (lf 136353669906443))) (node (node (node (lf 10201727108) (lf 9150485864056349065240) (lf 10201727108) (lf 10201727108)) (node (lf 106114751766673) (lf 119860459208768) (lf 106114751766673) (lf 106114751766673)) (node (lf 16510501062) (lf 1130517867491098672) (lf 16510501062) (lf 16510501062)) (node (lf 3326271) (lf 7453232287984164061210) (lf 3326271) (lf 3326271))) (node (node (lf 1220629) (lf 123158993928236) (lf 1220629) (lf 1220629)) (node (lf 9224218816401005428890) (lf 126458468597862) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 13208400242012120989734) (lf 693631310174011404) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3375481) (lf 7453340379872779288612) (lf 3375481) (lf 3375481))) (node (node (lf 1318945) (lf 126458065109044) (lf 1318945) (lf 1318945)) (node (lf 11953940559313576148996) (lf 1117019159479009382) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2056419) (lf 127553281114132) (lf 2056419) (lf 2056419)) (node (lf 116560447496246) (lf 936859785516154954) (lf 116560447496246) (lf 116560447496246))) (node (node (lf 90068884532267569981440010) (lf 119858982109238) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724033677) (lf 138001058578458) (lf 114912724033677) (lf 114912724033677)) (node (lf 3482023) (lf 1071938082557329428) (lf 3482023) (lf 3482023)) (lf 136354475212811))) (node (node (node (lf 112711552868493) (lf 119856969007128) (lf 112711552868493) (lf 112711552868493)) (node (lf 837769598262853778) (lf 119859653361728) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 192420910841886) (lf 138001460691006) (lf 192420910841886) (lf 192420910841886)) (node (lf 3260743) (lf 8781559990880253329434) (lf 3260743) (lf 3260743))) (node (node (lf 1253401) (lf 1117015864433901612) (lf 1253401) (lf 1253401)) (node (lf 106115691405495) (lf 15034171604) (lf 106115691405495) (lf 106115691405495)) (node (lf 128108608659657) (lf 6272613637970259607564) (lf 128108608659657) (lf 128108608659657)) (node (lf 774702701744422923) (lf 1071957877524906022) (lf 774702701744422923) (lf 774702701744422923))) (node (node (lf 2885984291) (lf 1117018059967332404) (lf 2885984291) (lf 2885984291)) (node (lf 7822338331541218279556) (lf 1103478675124649996) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986798647) (lf 7305631310497920057364) (lf 7986798647) (lf 7986798647)) (node (lf 102263910383674) (lf 999903577189843006) (lf 102263910383674) (lf 102263910383674))) (node (node (lf 1351106279510409228) (lf 954868686601584698) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731143) (lf 1103492970118201376) (lf 7449731143) (lf 7449731143)) (node (lf 3277079) (lf 101166210138134) (lf 3277079) (lf 3277079)) (lf 774702702281457688)))) (node (node (node (node (lf 1335435) (lf 7084369463003828371480) (lf 1335435) (lf 1335435)) (node (lf 7449485359) (lf 1117009268303659066) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556881) (lf 134705745002532) (lf 123709085556881) (lf 123709085556881)) (node (lf 3522857) (lf 891817184522125334) (lf 3522857) (lf 3522857))) (node (node (lf 927837191354318986) (lf 6863008545114027376684) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1107989974287311026) (lf 112163608838216) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 7181492323) (lf 134705745363024) (lf 7181492323) (lf 7181492323)) (node (lf 3277151) (lf 101165807894560) (lf 3277151) (lf 3277151))) (node (node (lf 2214813709) (lf 119859250151476) (lf 2214813709) (lf 2214813709)) (node (lf 141300197744817) (lf 125359359737956) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449960527) (lf 7453277316283856453644) (lf 7449960527) (lf 7449960527)) (node (lf 1035922479140667403) (lf 8781559999676346351658) (lf 1035922479140667403) (lf 1035922479140667403))) (node (node (lf 125905692565667) (lf 8412580088802280210486) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852101) (lf 137998642118676) (lf 48933703852101) (lf 48933703852101)) (node (lf 2056379) (lf 747678907909849108) (lf 2056379) (lf 2056379)) (lf 125358016593927))) (node (node (node (lf 10000375941) (lf 9150422813661565763608) (lf 10000375941) (lf 10000375941)) (node (lf 16040583343) (lf 1035930175990972474) (lf 16040583343) (lf 16040583343)) (node (lf 1728659) (lf 1130500274902138922) (lf 1728659) (lf 1728659)) (node (lf 3522869) (lf 828750302701420570) (lf 3522869) (lf 3522869))) (node (node (lf 14027071633) (lf 954868685662060588) (lf 14027071633) (lf 14027071633)) (node (lf 1414164371814629418) (lf 123158725115976) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 130307766132933) (lf 6272559594774731063308) (lf 130307766132933) (lf 130307766132933)) (node (lf 3457387) (lf 828753601907441700) (lf 3457387) (lf 3457387))) (node (node (lf 4228112411) (lf 116561654906932) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 125359358820452) (lf 13356277955) (lf 13356277955)) (node (lf 811059) (lf 8781559983183671934988) (lf 811059) (lf 811059)) (node (lf 15032811531) (lf 1044946176036126768) (lf 15032811531) (lf 15032811531))) (node (node (lf 126456052375714) (lf 112162400714806) (lf 126456052375714) (lf 126456052375714)) (node (lf 120410416455883) (lf 138002265882646) (lf 120410416455883) (lf 120410416455883)) (node (lf 1720444884026638398) (lf 855765298966937620) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 15034171403))) (node (node (node (lf 13423018128) (lf 1117004867975446552) (lf 13423018128) (lf 13423018128)) (node (lf 105564995960976) (lf 119860996079680) (lf 105564995960976) (lf 105564995960976)) (node (lf 189121973256216) (lf 138001461477438) (lf 189121973256216) (lf 189121973256216)) (node (lf 3440961) (lf 7453277323980437848090) (lf 3440961) (lf 3440961))) (node (node (lf 117108257235091) (lf 119860995915820) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953559213) (lf 125359359623268) (lf 12953559213) (lf 12953559213)) (node (lf 135805324288199) (lf 792710503452557324) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473785) (lf 828755801064947750) (lf 3473785) (lf 3473785))) (node (node (lf 106113677910169) (lf 15034171444) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111747289283) (lf 1103463281961631756) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859763) (lf 7010456383720266088468) (lf 1859763) (lf 1859763)) (node (lf 100064887128118) (lf 122058139484248) (lf 100064887128118) (lf 100064887128118))) (node (node (lf 837765199746654346) (lf 1117015865104990262) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1062963875027697804) (lf 1130517866014703642) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3195149) (lf 84668301131798) (lf 3195149) (lf 3195149)) (lf 125351439925259))) (node (node (node (lf 7527046280383705464964) (lf 9150611964845915668504) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1387137825643986964) (lf 1117015865776078912) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123710025195727) (lf 134703328460868) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195211) (lf 6493992592248802672672) (lf 3195211) (lf 3195211))) (node (node (lf 48930482233365) (lf 1035922480751755308) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015911309487) (lf 136354073313400) (lf 105015911309487) (lf 105015911309487)) (node (lf 136355080093924) (lf 7231844329804901122060) (lf 136355080093924) (lf 136355080093924)) (node (lf 900803493189845003) (lf 909818390100131878) (lf 900803493189845003) (lf 900803493189845003))) (node (node (lf 11476967587) (lf 8456585268) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 1130514566540247052) (lf 1630279) (lf 1630279)) (node (lf 2023655) (lf 1044923084412551188) (lf 2023655) (lf 2023655)) (node (lf 102263910547514) (lf 1044946177512521798) (lf 102263910547514) (lf 102263910547514))) (node (node (lf 130303739125925) (lf 9150449853951027707962) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966989007) (lf 134705744969760) (lf 14966989007) (lf 14966989007)) (node (lf 3195163) (lf 93464394285078) (lf 3195163) (lf 3195163)) (lf 981879286967664664))))) (node (node (node (node (node (lf 155659) (lf 864774695634239512) (lf 155659) (lf 155659)) (node (lf 103915460010125) (lf 1008916280176607290) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966972615) (lf 1103478676735262756) (lf 14966972615) (lf 14966972615)) (node (lf 3178785) (lf 891809487940616214) (lf 3178785) (lf 3178785))) (node (node (lf 81605370723245044590002182) (lf 819749693805723692) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 65425170161687) (lf 1035933474525855808) (lf 65425170161687) (lf 65425170161687)) (node (lf 1008928926708908190) (lf 134703462678598) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211601) (lf 7453232291282698944544) (lf 3211601) (lf 3211601))) (node (node (lf 12416458905) (lf 900819985864507444) (lf 12416458905) (lf 12416458905)) (node (lf 864796144030826654) (lf 136354475966584) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61030076604459) (lf 1044923083875680268) (lf 61030076604459) (lf 61030076604459)) (node (lf 94561490010123) (lf 1044931881982099498) (lf 94561490010123) (lf 94561490010123))) (node (node (lf 15235080355) (lf 981886985562439734) (lf 15235080355) (lf 15235080355)) (node (lf 13490512067) (lf 1130488178797658132) (lf 13490512067) (lf 13490512067)) (node (lf 25233924214) (lf 7231862348601457147924) (lf 25233924214) (lf 25233924214)) (node (lf 116561118584896) (lf 1071984267951456326) (lf 116561118584896) (lf 116561118584896)))) (node (node (node (lf 873787397950750852) (lf 819738702179123224) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 7449468967) (lf 119859250544698) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322190992) (lf 138001058676774) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326251) (lf 1071961172301299734) (lf 3326251) (lf 3326251))) (node (node (lf 3288604689) (lf 981884785868062764) (lf 3288604689) (lf 3288604689)) (node (lf 136902151184567) (lf 1117009269243183176) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504007331) (lf 16846225496) (lf 15504007331) (lf 15504007331)) (node (lf 3391845) (lf 7453367399271520305184) (lf 3391845) (lf 3391845))) (node (node (lf 2214764557) (lf 900825483422728244) (lf 2214764557) (lf 2214764557)) (node (lf 141300197695649) (lf 1035953273251348580) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040902862) (lf 101164465717260) (lf 16040902862) (lf 16040902862)) (node (lf 94566456066059) (lf 882806693846089776) (lf 94566456066059) (lf 94566456066059))) (node (node (lf 125355399856260) (lf 918844287360761910) (lf 125355399856260) (lf 125355399856260)) (node (lf 14027399367) (lf 137999044263958) (lf 14027399367) (lf 14027399367)) (node (lf 2105581) (lf 1044928581970771988) (lf 2105581) (lf 2105581)) (lf 13691240459))) (node (node (node (lf 13221798021) (lf 981890282084106264) (lf 13221798021) (lf 13221798021)) (node (lf 4362477615) (lf 918844288031850560) (lf 4362477615) (lf 4362477615)) (node (lf 134154714497172) (lf 1130517867088445482) (lf 134154714497172) (lf 134154714497172)) (node (lf 3440955) (lf 7674566195271317061658) (lf 3440955) (lf 3440955))) (node (node (lf 1812127763) (lf 864785694911365164) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276715) (lf 125358554316900) (lf 105015911276715) (lf 105015911276715)) (node (lf 9003056068993060733092) (lf 7305577262904345001996) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3441009) (lf 1044928583044513828) (lf 3441009) (lf 3441009))) (node (node (lf 10805829787) (lf 14631403572) (lf 10805829787) (lf 10805829787)) (node (lf 14161600707) (lf 136354475212906) (lf 14161600707) (lf 14161600707)) (node (lf 2007267) (lf 693635708220522516) (lf 2007267) (lf 2007267)) (node (lf 126450682724363) (lf 909831590682116158) (lf 126450682724363) (lf 126450682724363))) (node (node (lf 19864535076) (lf 1035944474742407222) (lf 19864535076) (lf 19864535076)) (node (lf 981896882577490058) (lf 138004682096662) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3195139) (lf 909808494495481876) (lf 3195139) (lf 3195139)) (lf 136354072559627))) (node (node (node (lf 614411) (lf 116558433959960) (lf 614411) (lf 614411)) (node (lf 3557187603) (lf 1117009268706312256) (lf 3557187603) (lf 3557187603)) (node (lf 122610245066907) (lf 16443572408) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178821) (lf 7453340374375221149722) (lf 3178821) (lf 3178821))) (node (node (lf 116558232961156) (lf 116559776301100) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956087) (lf 1117018065604640868) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407143297191) (lf 828747003226963980) (lf 131407143297191) (lf 131407143297191)) (node (lf 3416479) (lf 882806693175001126) (lf 3416479) (lf 3416479))) (node (node (lf 864779649745617040) (lf 14630764596) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 125908377215173) (lf 1103469879031496716) (lf 125908377215173) (lf 125908377215173)) (node (lf 2007253) (lf 693635712381304852) (lf 2007253) (lf 2007253)) (node (lf 119859250151435) (lf 7453376422963449479230) (lf 119859250151435) (lf 119859250151435))) (node (node (lf 26941055131661) (lf 1035927976967716918) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 1103472079396962336) (lf 5436465223) (lf 5436465223)) (node (lf 3260687) (lf 127554086502422) (lf 3260687) (lf 3260687)) (lf 1117019159478976523)))) (node (node (node (node (lf 548883) (lf 123155503284248) (lf 548883) (lf 548883)) (node (lf 8707709976289488486540) (lf 1026932877709574202) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1712209) (lf 1130507971080994852) (lf 1712209) (lf 1712209)) (node (lf 3293473) (lf 127555160375318) (lf 3293473) (lf 3293473))) (node (node (lf 1695889) (lf 112161729183788) (lf 1695889) (lf 1695889)) (node (lf 105015777091763) (lf 116561924390984) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709957996704) (lf 1130534361642156102) (lf 123709957996704) (lf 123709957996704)) (node (lf 3178841) (lf 7231916398394055458848) (lf 3178841) (lf 3178841))) (node (node (lf 120409073868947) (lf 123157516566580) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028272) (lf 125358553677924) (lf 175926223028272) (lf 175926223028272)) (node (lf 1630361895557480490) (lf 828753600296828940) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 837764098019508268) (lf 7453340383171314171946) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 1351717) (lf 9150422830154240180278) (lf 1351717) (lf 1351717)) (node (lf 15503777987) (lf 1130494775867523092) (lf 15503777987) (lf 15503777987)) (node (lf 141303956185273) (lf 8781388850795878055956) (lf 141303956185273) (lf 141303956185273)) (node (lf 105561572507659) (lf 1071967769371279434) (lf 105561572507659) (lf 105561572507659)))) (node (node (node (lf 2483200005) (lf 918836588765986840) (lf 2483200005) (lf 2483200005)) (node (lf 12819243183) (lf 1035951072080609338) (lf 12819243183) (lf 12819243183)) (node (lf 185823035670546) (lf 1130517866820010022) (lf 185823035670546) (lf 185823035670546)) (node (lf 3457325) (lf 1071967769371164694) (lf 3457325) (lf 3457325))) (node (node (lf 10805715085) (lf 7084387488397454164012) (lf 10805715085) (lf 10805715085)) (node (lf 136352328261814) (lf 1035947774485250120) (lf 136352328261814) (lf 136352328261814)) (node (lf 195719848542244) (lf 134706148212846) (lf 195719848542244) (lf 195719848542244)) (node (lf 3359079) (lf 909815091565248544) (lf 3359079) (lf 3359079))) (node (node (lf 1279039888104259596) (lf 123158187737140) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 9445602264933595480224) (lf 126458467795046) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407076245678) (lf 7453367388276404027404) (lf 131407076245678) (lf 131407076245678)) (node (lf 105557411659787) (lf 127555698294832) (lf 105557411659787) (lf 105557411659787))) (node (node (lf 6912663591) (lf 8412616117599299239990) (lf 6912663591) (lf 6912663591)) (node (lf 15638012101) (lf 137999715434518) (lf 15638012101) (lf 15638012101)) (node (lf 1941693) (lf 7674638249566820237332) (lf 1941693) (lf 1941693)) (lf 126458065109003))) (node (node (node (lf 10268844165) (lf 864774699795087384) (lf 10268844165) (lf 10268844165)) (node (lf 532529) (lf 900825485704495168) (lf 532529) (lf 532529)) (node (lf 135254830104774) (lf 138001058758704) (lf 135254830104774) (lf 135254830104774)) (node (lf 3244351) (lf 738675007189975066) (lf 3244351) (lf 3244351))) (node (node (lf 12013756563) (lf 900814491930394668) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 14228750462) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 61029808136231) (lf 8191020978444014092300) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359091) (lf 855785095276511268) (lf 3359091) (lf 3359091))) (node (node (lf 14966579355) (lf 14631469108) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 1117018059967381604) (lf 1613893) (lf 1613893)) (node (lf 2023651) (lf 855765297221779476) (lf 2023651) (lf 2023651)) (node (lf 8456142859) (lf 127556503666756) (lf 8456142859) (lf 8456142859))) (node (node (lf 90067113590792198824411146) (lf 123159933534262) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871749) (lf 1130494776270176282) (lf 130305886871749) (lf 130305886871749)) (node (lf 3318163) (lf 1044949472692011028) (lf 3318163) (lf 3318163)) (lf 125359358771207))) (node (node (node (lf 1663115) (lf 1026940572009267224) (lf 1663115) (lf 1663115)) (node (lf 12282388627) (lf 1035947773948379200) (lf 12282388627) (lf 12282388627)) (node (lf 1126020317460381850) (lf 1130514569895690302) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162439) (lf 7674755346455666966554) (lf 3162439) (lf 3162439))) (node (node (lf 10256632912558071889926) (lf 1117012565899018284) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 96111964126363120197550110) (lf 136353133035626) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9076843046387410583718) (lf 7453178237092054122508) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3441023) (lf 101166210547750) (lf 3441023) (lf 3441023))) (node (node (lf 1008911880453030032) (lf 136354475212852) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 117111747289221) (lf 1130494775330652172) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121147447) (lf 828750302298767380) (lf 8121147447) (lf 8121147447)) (node (lf 1026922978950807610) (lf 1044946176975650878) (lf 1026922978950807610) (lf 1026922978950807610))) (node (node (lf 1351106279510458404) (lf 1116992771602710582) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989323) (lf 1130500274231050272) (lf 6375989323) (lf 6375989323)) (node (lf 3162391) (lf 101166075904022) (lf 3162391) (lf 3162391)) (lf 8456585227)))) (node (node (node (node (lf 1335429) (lf 1116976278525083672) (lf 1335429) (lf 1335429)) (node (lf 3288719403) (lf 119860996030522) (lf 3288719403) (lf 3288719403)) (node (lf 123709085573325) (lf 1130514568150859812) (lf 123709085573325) (lf 123709085573325)) (node (lf 3408169) (lf 15570763798) (lf 3408169) (lf 3408169))) (node (node (lf 1433759) (lf 1035922479140732972) (lf 1433759) (lf 1433759)) (node (lf 135802102669479) (lf 1035940077903855688) (lf 135802102669479) (lf 135802102669479)) (node (lf 1859683) (lf 1130534361910591562) (lf 1859683) (lf 1859683)) (node (lf 3342681) (lf 792721501253402656) (lf 3342681) (lf 3342681))) (node (node (lf 981886983751221386) (lf 864793387331960884) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115691389105) (lf 136353669906538) (lf 106115691389105) (lf 106115691389105)) (node (lf 1957999) (lf 765688908372852748) (lf 1957999) (lf 1957999)) (node (lf 123156845395979) (lf 7674755355251759988778) (lf 123156845395979) (lf 123156845395979))) (node (node (lf 6778363941) (lf 954868686333149238) (lf 6778363941) (lf 6778363941)) (node (lf 44535120453701) (lf 1130507970007253012) (lf 44535120453701) (lf 44535120453701)) (node (lf 1121531563521933496) (lf 7305658332095684329492) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 119860190339144) (lf 130857453863000) (lf 119860190339144) (lf 119860190339144)))) (node (node (node (lf 1220741) (lf 8412553050711841521688) (lf 1220741) (lf 1220741)) (node (lf 16040452267) (lf 1026922976736215098) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 138004279902246) (lf 14295916691) (lf 14295916691)) (node (lf 3424565) (lf 130857453862934) (lf 3424565) (lf 3424565))) (node (node (lf 1450129) (lf 837764095804915756) (lf 1450129) (lf 1450129)) (node (lf 1531963) (lf 1035951073020133448) (lf 1531963) (lf 1531963)) (node (lf 128108474425541) (lf 5903624713299868942348) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359083) (lf 1071944679627096096) (lf 3359083) (lf 3359083))) (node (node (lf 4228128799) (lf 1116998268757737524) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 14630764650) (lf 5033730115) (lf 5033730115)) (node (lf 24696717360) (lf 909804096448970764) (lf 24696717360) (lf 24696717360)) (node (lf 14228217908) (lf 1044943977012838448) (lf 14228217908) (lf 14228217908))) (node (node (lf 127005875364007) (lf 119860459126838) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328513094792527882) (lf 16845832214) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1720444884563640414) (lf 127555698065428) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 136353670062200))) (node (node (node (lf 109961364504708) (lf 900803496814116888) (lf 109961364504708) (lf 109961364504708)) (node (lf 864788446912544912) (lf 1026932878112227392) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16510599366) (lf 134701986283568) (lf 16510599366) (lf 16510599366)) (node (lf 3350935) (lf 747682206444732442) (lf 3350935) (lf 3350935))) (node (node (lf 3556941843) (lf 1026932876770050092) (lf 3556941843) (lf 3556941843)) (node (lf 9224227823600260169882) (lf 14631403626) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 128108608643271) (lf 720652908340887564) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408249) (lf 855774095059959844) (lf 3408249) (lf 3408249))) (node (node (lf 4362346521) (lf 14227947572) (lf 4362346521) (lf 4362346521)) (node (lf 1459221259480481796) (lf 126452293779558) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 2056403) (lf 6125012668180596998164) (lf 2056403) (lf 2056403)) (node (lf 119858982379574) (lf 111063023157322) (lf 119858982379574) (lf 119858982379574))) (node (node (lf 102815948431523) (lf 1117012566570106934) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323533) (lf 1130507970409906202) (lf 130306155323533) (lf 130306155323533)) (node (lf 3514795) (lf 1071984264596013076) (lf 3514795) (lf 3514795)) (lf 136354475368568))) (node (node (node (lf 112711552835717) (lf 1117015863091724312) (lf 112711552835717) (lf 112711552835717)) (node (lf 169328347856932) (lf 1026943873228505152) (lf 169328347856932) (lf 169328347856932)) (node (lf 1576329145188204574) (lf 1130525565012131902) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3293511) (lf 999883785980543002) (lf 3293511) (lf 3293511))) (node (node (lf 18143619768341) (lf 123156846067756) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691405487) (lf 125358957035620) (lf 106115691405487) (lf 106115691405487)) (node (lf 136904835915977) (lf 6493974566855176880140) (lf 136904835915977) (lf 136904835915977)) (node (lf 837753102903230488) (lf 7453340380972290916390) (lf 837753102903230488) (lf 837753102903230488))) (node (node (lf 2886000675) (lf 125352782102580) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 1130500272888872972) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712130791) (lf 7453205263087864905748) (lf 16712130791) (lf 16712130791)) (node (lf 1116994970222805003) (lf 127556100227134) (lf 1116994970222805003) (lf 1116994970222805003))) (node (node (lf 97318390292645) (lf 981890284365807674) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 1130514567882424352) (lf 7449862223) (lf 7449862223)) (node (lf 3293463) (lf 909818389160312854) (lf 3293463) (lf 3293463)) (lf 7084324427007554584600)))) (node (node (node (node (lf 1597579) (lf 7379517368183718068248) (lf 1597579) (lf 1597579)) (node (lf 3154468903) (lf 116560715825210) (lf 3154468903) (lf 3154468903)) (node (lf 123709085524113) (lf 1130534359360454692) (lf 123709085524113) (lf 123709085524113)) (node (lf 3195179) (lf 909831583300042774) (lf 3195179) (lf 3195179))) (node (node (lf 1187857) (lf 7084369473998944649260) (lf 1187857) (lf 1187857)) (node (lf 1107986675685277862) (lf 119860996145224) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15504023779) (lf 138004280246352) (lf 15504023779) (lf 15504023779)) (node (lf 3318163) (lf 127555698163744) (lf 3318163) (lf 3318163))) (node (node (lf 270363) (lf 123157785034804) (lf 270363) (lf 270363)) (node (lf 106115557171377) (lf 126458871365734) (lf 106115557171377) (lf 106115557171377)) (node (lf 8523735143) (lf 792710506137124876) (lf 8523735143) (lf 8523735143)) (node (lf 94565113888779) (lf 1044949474168406058) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 125905692565637) (lf 8486367065097252634678) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614661) (lf 1130525562193559572) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105595) (lf 8781397857995132813332) (lf 2105595) (lf 2105595)) (lf 126457528238091))) (node (node (node (lf 11074117765) (lf 837753102030815256) (lf 11074117765) (lf 11074117765)) (node (lf 8781505959783715651750) (lf 1035930177333149754) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 138001058709546) (lf 14698569923) (lf 14698569923)) (node (lf 3359031) (lf 7010483408616565243930) (lf 3359031) (lf 3359031))) (node (node (lf 14027202705) (lf 981890283426283564) (lf 14027202705) (lf 14027202705)) (node (lf 1414164371814629402) (lf 1035937872572366920) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 128108474179749) (lf 6493920523659648335884) (lf 128108474179749) (lf 128108474179749)) (node (lf 3539307) (lf 7453232293481722200100) (lf 3539307) (lf 3539307))) (node (node (lf 6375596059) (lf 123158724673588) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 1117018066946818148) (lf 13624713411) (lf 13624713411)) (node (lf 679987) (lf 1044949472155140108) (lf 679987) (lf 679987)) (node (lf 15033524276) (lf 1044949474571059248) (lf 15033524276) (lf 15033524276))) (node (node (lf 126456052433063) (lf 112162400878646) (lf 126456052433063) (lf 126456052433063)) (node (lf 120410282221763) (lf 16442392598) (lf 120410282221763) (lf 120410282221763)) (node (lf 17249018081) (lf 1044939577087213588) (lf 17249018081) (lf 17249018081)) (lf 15034171531))) (node (node (node (lf 1138699) (lf 119860995751960) (lf 1138699) (lf 1138699)) (node (lf 105564995944592) (lf 123159530963008) (lf 105564995944592) (lf 105564995944592)) (node (lf 189124053770264) (lf 134703731900490) (lf 189124053770264) (lf 189124053770264)) (node (lf 3473729) (lf 792718202718519322) (lf 3473729) (lf 3473729))) (node (node (lf 117108257235077) (lf 123159530799148) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565801365676) (lf 15034056810) (lf 105565801365676) (lf 105565801365676)) (node (lf 128108608413863) (lf 909804095509020684) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506553) (lf 7453250308979743342630) (lf 3506553) (lf 3506553))) (node (node (lf 123705863954585) (lf 125358956118068) (lf 123705863954585) (lf 123705863954585)) (node (lf 125907840311491) (lf 1130484879725854732) (lf 125907840311491) (lf 125907840311491)) (node (lf 1728691) (lf 7231817312605183361044) (lf 1728691) (lf 1728691)) (node (lf 1116992772475125814) (lf 15570763864) (lf 1116992772475125814) (lf 1116992772475125814))) (node (node (lf 837764100167843978) (lf 123157517156406) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062962225558880396) (lf 137999044771866) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3244301) (lf 127553683800086) (lf 3244301) (lf 3244301)) (lf 1117018059967332363))) (node (node (node (lf 918828891447050372) (lf 1026904286380720152) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 169328347742228) (lf 123158188245056) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101321423) (lf 134705745264708) (lf 15101321423) (lf 15101321423)) (node (lf 3244363) (lf 7453223284083444187168) (lf 3244363) (lf 3244363))) (node (node (lf 1261056276323049492) (lf 1116987273641803820) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 105015911309471) (lf 14631469182) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108541542600) (lf 7305631306099873546252) (lf 128108541542600) (lf 128108541542600)) (node (lf 900803497686532120) (lf 8191264187117543702566) (lf 900803497686532120) (lf 900803497686532120))) (node (node (lf 12013838499) (lf 7084387493895012302902) (lf 12013838499) (lf 12013838499)) (node (lf 12027628456416746422278) (lf 1130525561656688652) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16577781943) (lf 8781370836397368541204) (lf 16577781943) (lf 16577781943)) (node (lf 900825483422728199) (lf 8781560015069509140550) (lf 900825483422728199) (lf 900825483422728199))) (node (node (lf 103915460059277) (lf 864793391492759610) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040730831) (lf 138004279853088) (lf 16040730831) (lf 16040730831)) (node (lf 3244315) (lf 127554757672982) (lf 3244315) (lf 3244315)) (lf 8412490000317058220056))))))
set_option maxRecDepth 524288 in
private def p28840 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ed483b82390b3a0524184828118c62de2842c0391fa5318e5db90850276031c02480a303ce088c032908918c602741f1909c98c702f42988c62a11301bc390850718c142168278bd4989f17646348bb5189d305e01b8054976b41dc82c82390b3a166c149906f208a0c240dc8091013204c40a8814d002e00940bd83c9176a305c5f78bd3023a2dda60bd0932116305c84281e503ce2db260bc21d182e2fdc5ed8c93014e0fdc844906d01ee2e62845cb7317a2421e08e8bec976b024482c8bb5176531a611c908702f6422c634509fa13e021a84bd097010d428636985f298cb08745db8bf117aa012406380a701d6319484fc5f30da6179284bc5e71f7f3f7c0754c6984723efc843817b007e06ec634817b212d427604385e52137172c2f980f2a13314c45ee5097a0b60162849c06300ca2f42843d093210d40ce0349032a12b1b8c2f75087806a421a849c5a30b4208e4034907b0416022c848c03500f141b6024906ca11f03d402a4c65976e319402483f7010d423611c908b852606e2844c1e5210a417c63050858b364212843c5a30b4208e4034907b0416167418482931f7e01e25dac0250b3602641e48bb5175e2ef40f290858a0e23b27dfc5a30b3e167404580af1f7d41ee2ce818303c117662ec907b0aae1534658803500b2420e1d48454a10304ec075507d84720a7a82dc4f5034d17665c185d920ee41cc600905b029a41f282dc5d920ee08bc2ce905b060941fe37285fca0fb04745f250778b4616842ce820f042601b411a9076a0f717642d185a10b3a0224045808d060a0954056820f20f3084c83bc17d03c119be371866ea0eb1b942f1507382921674117907186360c122ecc5d918d540ae2d1859f0b3a40aa831c0872097412c30345d98b3a418c2ec8c59062e0c140458256a0df16740a483190609176682c8c4d0bb2079460f81e720ce2e0a836c0c720d7021c2f290698b9617cc0765067807e01a40568078a0cb053481750638bb24164626808d012608bc62c81e503ce307c5c19061807e01e282fc10500a92e962fa86c10c2517668308c6b062e31645d285d90b3a068c60f81c31872417c1498308a0c32e942ce830520bf176411c822f187231640e181a3183d2e962cd8715011605340a48ba4a0bb0e9c227505b862e31aa82cc59d035301b40d44fdd80de3f722e7c5cf0c29415e0839055806a0152829c6ed0d731b9c35c41a9846a07720d1c1a3002e06a2828c131209f16742cd904d80d60452825c6e30bc12e965f28c01023604745d28b83206700f403c45d98bb241141708cab00b240a481950498b3a0c24823c1510aae3f0a822c59d2087022c820c08d061140fe11c903d82f606e281dc239206f05ec0dd46c98de214d42eac5d50d9140ae04680b71f7f0ccc1824cab8b4215542a2803900761322640c56b202616e22ecccb10bb240ac8198cab0b3e15342a2900f0b2a0aa42798bc7190222ec3fc824f01f63164600822f1f8d32066558fbf19420e6c1ce8c8f19020cf48134fbf995616842aa8545206e323c7df9027099240e600c8025034140de1cc8c81119b00ec1d645d9a056240417090330aae153446685330d86176437485bd11b711cc22948cd919a32ac2d0859b081e0e6c1ce8c8f1902236c7f8803b07ba40d60568058a06740cc81a84f911c940d62cf859b0a9a15142c888eea067155c2a28367088940c620783d8a05f16742cd902d80d60462815c2e120533eb42cd88f09f5b15ac7d650278aae1534812c393080e114a181c5570a9a1152180c303012e0c02811c56706c61112800d0010c8540862b38594a03f06140c38560a03b158c80dc4f70b2140668049013a0261ba22ddc56b0b75405e36b90158dce18d22e9c6d90ba6197418750138bb21b542c4501181aa09e2807c57b0ac617041538594a01b15ac2c4500b8302009a804c5730b75401e188828b200b196431fc6eb0c7d18de31b83110ba61972801c6e920031bac31945fb84c609e22ebc5d70bf512a625485609fff1b6c31b44a98042008c2544ffd831608dc0ed4ffb8466076a215c51106da0f62210c421011e10aa7fcc01500460dd27fbc2d11fd601b40be823503b53fd605b80549fe7032c0704ff180de10041a283c89fdf038401081a69fdb16fc28242d58b3a0b6c16a4feb8b3a0b527f4c5790b2d3f9e16e85b09fcb15f41c94fe3816a040402b4001800a000c00083e707360dfc0768fe18cea3f7e36085f489bb0e4c26b84dd0ac106060bf81810ac111462be845108020e4a7eec40307913f6e2bc85909fb3102c04e4fd78a9e156c2294699816a041c02a416f8dc61a620b5c16f011605aa7eac8c505b627f27e9c3b100b116662b185989fa3122c7e7c3fd08513f362ce8a429f9702dc02c4fc9875e01627e3c0bb064609727e2c6e30d093f0e2a6845288af115c2a88450891312242d84fc188a611442be8fbf87f60e7c7dec33d07253ed61fd8fb4875b02e41d680589f77052c24583fd090d3ee61fd83a707253ede05c83ad00ad3ed61d384289f67161c2578fb18dae1a9e37386a69f5f155c2a4841f8a2a16c220cc419083e02727d6c5870b723eae36a8fa98dd61ba27d3c0d102253e962ad855109de13ac11d81b89f4715bc2c44fa1886a10dc0134f9f849a14da7cec26905c60af27cdc183046607027ccc1af0389) (q (ReplayFast.packedGroup 6 0x2dc05a832e8233022c60b4115823204545d342838462312a08ac1190b3a1dd47e681ad0b36045404b8099029e2f042da852b178d046663a859f0b4606b4545905905c2172c08c859d0eea2634141832f12420a142a28557179e08b42fa81b9179a2e3400b81990162286c51b807b06da1122141c59d02c628c208cc5cb0b3a06b43ba8a8b20b20b842d1859b0b3e0a0c52082ab17aa04641964283835a16744c682831f9a2e245cec63d0cca1b848624b8981aa167413c89208beb08b481e45cb8b3a263441d81ad050a2a2c82c85cb0bea2f545c38bcf17120c8c832823b17d12e265e580fb17bd17d62ab8bb10b96167441d85f5171203ec5ce45f58b3a1dd42cd90a68b9716742a2855701aa17d20d6c5cb035a2f5c63ac59b0b3a1dd408a86438aae190a5d8c0c9205e190e0a78fc2835b16742e589210eea06b42ce85450aae17d62238a1a835b168c2d08bb117aa17d45e98643179a06540e181ad179e082c11c907a8c874114021905e8beb167418b83008b97430c2e5818f1202244a2e5cc750b3a42ec86186430b960534184823513420c5c2d185a10416244c4558265032a40022e5c9a1062e0c64822875d13da2f4c8248235047208f45e885cb02ee070c2fa8bcca13305442294643a186244c8618265057e190c37586d5218e42644f550c7a18a27b263acc5d2186244c5dc90bb218626844f68265057e190c37586330daa09e486289eb0556209c07c8c74a18b15ac2c350b983a241a683486209847125424345f58bb22f2c5e98bd1014e17d401c90b903c6079c03c8b648b97172c61150c3a18642fc80486ed0dce191463150c384d20afc32186eb0c6615142ab897d04f2035485ec447163142ee85e8269217543062b78586a17f15342ab88daa17b244c13290bb857e190c3758659215f093c18746d98db61b622f4c5e9010d429e0a38114a13315142a6859f0b2941be1328278a0cf099415f505183c23102545c30b0b3a2a2c8288fcca0b3167482c506597ca2f4c2cd8fcd0b6a2f847dd9098a0b327ec545d05905c60ba4545505993da0b944d0505185ce2632823c26504ed40ae63783f118f540a60a683088233051c06481189f7f01ac2cd859d0192045a631c26905d20afa625c3ff0a551ba637586e90b7530ce5e8850717b530ae04580b520552ebe205852a971f0ffc04e41ad848206b42e5823d175e30ac5c78be9806e2fa25c7c23d20de15342ce8557171e0a4c18481bf02a2139c22c4b8f97d62f3c08d8b8e985709042e5823d20ca00545f44c05815a422a5dac23d0a552ec60649064975f06b41208bb50b952e560bd81a0971b2e345ca8b5f02362d925cac127023a2e1a5c6cb89179604845b441ad835a2e345ca851705c2166c81488ee972b167415582a906012e360d6823d20de2fa401b803917622e540e18b8d01ee2eba5f4c055011e14aa5dac23d0b3a411c18482a506092e562cd87fc835b06b482885f5826217d45c2c1071769240613290008beb429c5d38133175506b612090af020e070c61581ad048242bc48080f50bb208640259059020a17d46028baf171a01940bb80c31f7e312a2fad0590bea0194030906716e517d60e18c2b035a090485780f50bb208640259059170a2ecc5ca80eb0bea1b042f3808707e20fd46194b8580720904857810517d2070c61581ad120203d42ec82190096166c2ce817720ce068400e8021022e312c36085f518c62e140938b6098c703ac06380c3170d312e02585e70c26021c29281b097d3070c12090af0b3616745d88be9020a2e2483381a116d20074010811702422f2a615c09f0156029c5ff8bf9210a2fa20d6c241215e24042ec859d05020c0418c904520b2070c0d68c2b21723014625908518c542e610c804b00ca146c29090b783a242ce04390750c3d30ae05180a716d2419c5f449018b3a22e40e18c2b115a0c0413482ab1202226c2b790aa98570a9412788c696db30ac5b68b72a15f1534857855708a942be2ec90af00aa016c05c83a9216542be2ec90af07520e9c85950af995600645bc859d0aaa153402e808b011a023c822830507260a9c28284eca0af02b402a4c338b3631147f88c42985f1b4c3084c2b83d6079c6024bb5863202d40b34bb18072070c5f445cb96f22ed461585d90b362ec42e5813502862fac61a8fbb0a6230ba5dac59d00be018c0328bcf184205345da4c2b813e029c82b8bea8b972de45d890af00921764615821d0b3a021c2f285cb0be630cc5f5831906020a0484e4c33a16e03ec61950b7a15e03b602480ec9857166c1f883f5185a3fc4615509d8092427282bc0a320ae2dba857c0c1018e42ba800c27720020afa85ac6eb0c8542ce2988c9ea163133c64650afa0ca2f3a856c099061142ae13b90a9a02e161a853c13502762f2a5b6c1e516d93f8e01b8fe28c6b18d413b4c83985a133c64145dd8dca1772852cfa90d49428e372861ea123178437185daa11701a484850898b3a28fc28d8a3c98d30fc41fa8c8298cb17940434c638a62311a627c6d30ce52fc6025804d18552ede19d8384976b40bc11a802103c12de6634907720b217645da8b79187d2e5606080c720ca2f425bcc5d918d22ed411c85a30b3e16740328c4f16f20ccc18083050502022c0988151029a2edc5f88c6501ea03dc02a803717292de662785d918d2) (ReplayFast.packedGroup 6 0x2bb400b80b7013a0e2402c4aed986a4374141806d045607e42ac854d18d20a8c2e58cad15da30b45de8c9116fa029487d4aed8b4207e41ee806d045616740ee81e303c215342aa84f117e205c40e58bc1137e28448858c27023a43845f54a118b420f741428b611776284426782e915d926fe4df8c1f8b36274a4dfc9bd0a4626fa5e0c063178e32845c18c1f191e031c5e04cad817e0ff404e4c35850643d4115852a97830cec01580a500e6004487585de8c2b16841ee859b0b3a282c56d82e9136d1036848807285070a0c2069113186510362068bd721fa2f02206d0fd22210a0e2cd859f050630cc65683030c2a31bc63d80b70a0e3174870840d186a121c8958494986b30d4895c3a72247016488ec037006a2e32206c4070819438605b8323020e059a30ac5590a9a0a8c88e859d057643846168bbd192e012c0bb80c7050a26444c685230c2a06c2870c2bb0ab21534151859b0b3a448c51390e10a0e0a1461c4c899912431c88a832318d5448e15d91218b3616744c34a3d8b3a0a145dd8bc721c228f2656c283186615642a682a3223a166c6208c4518422ecc62680b7050a0fc422c8c4921f632b47dd83a717da02845b990f7806a0162656c0b70b42311c0528b73006a32b41ec90df87460162656c035192701a405b807a9893166c62485b513b111662cd85550a9a310c278912313a50a0e1188283016e11642049121013911662a6855721fa116261ac59b0b3e124c5904a3f8b3e124c51f4c3398660452509c5071425103620683fb186a31bc6498c97057616d487b4c358b3e124c2cd8a3f18f6141c5904a3f8b36167486f440d811e15542a684f1081a44a461a8c6f1926325c15d85b5147d30d68958c77195a0aec2838c34a25744ac597850718f544ae88a8cb0a2530ec427f8cab00b1449e63880a917e5415e01a9056a23b4474110821f1851447688e8c40a24b0f8c1f6910318d943868928bc6a19b43348708c3ca24b141c5d95123989a133c61051218b361684034806f223f0f743cd511d844a30825e0c141028a2f02597cc2918f6166c2aa854d09e231b42678b2ea23719943318312a1eb102c87a511983ce22d286bc2a3218f431c86b5117861a435a88ac59b0b3a0aec2da8a2a9913166c2ce8c89189232b47f882bb21b6324a5c3cb8702b5444e09e813b1771444609e813f18ed443e338867d8dca19f2886c06d045602721e2c06f0789442e61081f916dd42265bd81f9188128562cd83c980de0f22509c59d2112147c5214a118b4201c41ee859d142628542918a10a213141c4c65107845a02725c1cc4d03f22e0a882cb77023a2fba881c23b219543ee09e806321f54406047809b04b5421e8438b72a1ff08ec29550fd8816426287dc0c7050a427261acc35195a15542a6859d191213c451ec4cf147907e611581f898f7176463d50f9811e097251fcc970aaa15342ce84f1190628fa87bc59f0b3a124c51a50f58a9a155c2048458a1e71674036823703c200942cd8405079143c611b852aa1db2f1c8768c7aa1df2eec6218c6d21db031c15d810c8bd717ac04350eb8da617225cfc08b012e096a5bfcb9f02422dfa619cc3317c90ee628383b8a1d32e0c873c11d1801439615d800f021931a66348c8f07da325a2f0c5e1010d438e18682bb115d4386866821b1881437e15d8a20a1bb437411382291851437661c822518f5436e2838a26a1b3052c0a88bf28da31b9c36885408c2b185434f85f701e52f865f0814b1795431e2cd859d218e0b8c1738a2aa1af166c2ce899914ea0ba44fb50d58a3627a2869c2bb05dd434604c90cf812e14aa828c097012216740b8817720a1307e6269059183d4336110821718a1432e273852ea1930c2c12e50c78b3616744ec82e5130d19463608650a097021c825815aa187022c85fc09704b942f61f78086a1772a2c4fd5075866a0f9c008808720ea171a312c69f0c4941660be90588cd71b4c33550a782fa083a33cc6570cf107e6034859d03f2077284cc2310a5542468488086a0f705f40d050658bc6021a7e2c087082a3f142f04b9d80da2e7282cc59d00da07dc0ef504f82f64232824c0c701d5073e15d81cea08b01940e7502fa18a071480bc61b0db918d637386349f9b09241894be985ca0c3a5eec5a30b4216741098211045607825cec59d17392ec637686458dce19125c3d0a10c1504567e6811517a62ec45c3803700aa023405c8be917ba14c45f24fcd97622e1c0828bd4822b2ec45c381150b3615642a6859f0aae00dc05b805900aa0414080829d1f9a0bec85f8be108aa0e241d38c2284fb405c13e5001817609727e6c54d0b3a155c117909906093efe04f825c97632ec45ea81071f7d3f0e116825c9f7f04a45e5420180d202c4100906098eb058c24a4bdf8db21972480c2e512012ec65d880d50a8a155c22381ac976320545d380f917bd2e760c1823303c10a1e4ab81ad81b2219a08ac287022a06b45ce82e90a8a155c85e4b9d850e15142ab844713912e26243840708a9190e321904e93d708b40dc49138c72186e365861a8b9715342ab844e850f3efc0d68a8b20b2172c5d380d517aa0aac08a828713da244c4f58a4184ca2e7413c4287822a06b413482e9050e25f45ad8a37a15209e2490c5a30b3e0404082832c8b9706b4545905905c2168c2cf803700aa))) (q (q (ReplayFast.packedGroup 6 0x1541818407074612541ec8487071a024404b81bb037e05ec14e820b020a01f45c645e58b36167c045808f1845046651f811882a7038c11d8c4b01c60e2411d82830b3e168c197813d173a433484990ff011e102c4df81190ed600d40a985e30bca1b9436985fd0ce643942948b9d07121dac26684db14220e5402c4a1194220e04646428381c602dc1168b9d0b4615342cf85a10aae097412d832d0506084401a905500b20a940df8b83871a1152508c3ed07ca3212386c59d009a1db438681971829264685981d48ed7167c249859d009a310c15d876a87131024881428380723fd415285f481c70e2414180e3179e2f545e9892103862f321c4c28301c62f4c2d1859f065e2f2c5eb85590a9a2842141c0e305060e24614899118b928f601d8fb69323314449081c3181d0e2614180e318de018c5f98133071240ac63c8c5117e6029c614804b0432021c2f186e50c3e31ec45a80b9076228f402c8c410026264251ec21902ee141c0e881e303ce422c5bd49918172168c2d0859d0762421402c8017006a084c0ef48b598f631442988c708713314461488b5132202e41c48a3c8a5f08dc297438988160e22545c03900b128f60e180590072303a4c8c40b219e166c2cf8c22916b2fcc099806318a2029c025821918ee0fbc5b045cb8b3a0aec2e54283947a167c07185a306562a2c141806d0b3a02d4083892100aa005c01a8bdd03bd0a0e2cf80e30b460a0c19546158416422a141ca8b16ca0a0c54541dd80da168c2d0859d20f20772141c0e30c2a264445a82828c2b168c2d0820f0ab21534151859b187a30845d982850c2a229c4908b6c96ef0e9c02c4b6f988a314c2d1859b0b421674107911916f90e262aa854d074e0ec41c44b698b3616744fb49918576038c2d1859b0b4216741079119132122d615d80bd0b36168c2d0859d0aae18543b481071242082c60488b503d22ddc01a807d00ae408c50b4b65806a1a625b0c0870bce1b0434e8474965f179c0434a8b8b3e168c071832f147b15642a690d694230a8c88b49bf8b4616841079087057644142cd859d13ee22d418681e716d10e262778526850716841ee828305760e224c8c5a30b42083c2cd859d16ee22d45b68615124300e434c46158b4615642a6859f05360cac86343898b36167450542838b461684107859b0ab215342ce8c3d11a6282c56d8b6d05d200e434c829b136d07e60f1908a82a7054c62a8bf91936029c85e415387ca021c05580a917dd04662cf84930b3630f45f6830d14d5038e2a6859d0aae0a0c04880970262038c5eb8bdb179e019c025822521a230cc5f2905903f207741f88bcd16ca078c015840d0142236c5f040e38506025c048859d0712038c08c8c411922078208cc0e3137e40ac63d90dd050630a48288c6f071204c404585590a9a141c151811921b2054c1d390f70096018c5bd80a1010e178c372861f00b2074401c81e9181d054e14180e3071230a463789bf18f6141c2ac854d0546046486c814b20564374828804b00c604c404c808b012215542d09127010e178c372861f03a2078c0a9803500fa2bb41ec84ed067a11661d1839282a704745bd411982a6317408383230559038e1c48283012e02442ac854d0b3a26fc0718c2d05462ef41428119188a07845dd8c948233325c2ce82bb1322146c4c640e38b3a0a0c04b8091023207840128021002e18540a581f90ab2153415189bf071202642a285550aae2eec2768393074611145c690c71242038a08cc2830c2a052c2ac854d054626fc86e8389011611641d390f70231172e28390ba823315642a682a30b3a421c15d90e90a0e2a2c4fd8b8d1242046222cc14b011615542a68459006a2bb427685cb0576284c65846158ab2153415189bf07120df41418097012215542ce8153142207e40f080250c2a2eec2768fb8942332246268c2117660a1462449bfa1a20a0a2e5c14b188e2fb46108bb307ca02a487d4459a10e0aec8908459050a284222ccbab023a2d821c4c063050602645f8909918d20e246378c2918f631b4828833b099e2ee406384590a0e31048449059181e00ac5db44598132426459743898a9a0a0c04c90990aaa13c42ac89bf07120a0c04c90990a9a1554278808b0ab20a8c2e5814b16de11640e58a3d17062fac08e910a97070a148948bc4947b28f48948c36947b307c89490b088b315342aa84f108b244a451e8c3696df15342aa84f1225232c21c4c54d0506026484c855509e215641c489bf985a325c64182a3177a0a1486a89e687130a0c04c909921ba15342aa84f10262166c2ac859d0546172c0a5838900e207e44df8459147a442c15d90da947b0a1451e82bb176511662ce8459057644224dfcc6900c630e45e38ca118020a1406380a921390e262a6855509e216841ee8389137e28465b7811d17d526fe2d083dd142226fa1c4c59d18722f1c1c482850576260a1c4d0e717050a0e2ce828300da08ac0f08389174e2eec5f14ba7871230d45f28bcf17ae15642aa854d09e22f6426782a3174e0a1460f43898b3a0a0c036822b03c20e245e08c91977631e25e0c28303960e248449059181e00ac614804b186a40ac63d8c6f00c61674036822b03c205c4636833b099e2ee40638bb78022171c3728671176d2eee05b801715db0ea402c4389850601b42ce822b03c2) (ReplayFast.packedGroup 6 0x3c602480f081d7012407543b580ce0ed20eac06503a9074e03281d28d53158c7ed46a38db61aca320c6db0c81186636d86188d231b6c354462b8dce18aa2e4c6d30b9119ee36986908bc31b8c2f046658dc619ea331c6650cc5192e332864a8c7b199431e46318cca18c230ec6650c39181633286048c071a8c30146af8d961af2355c6cb0d691a8636586aa8a831bac2a046978dd61ada32bc6eb0d5d10be32b842e8d27195c350468d8cae1a5a345c6570d1519a636086928c1b1b0430645c78dca171a2e8c6e50cd115063678540885f1a3421740118ba200422e6c5cd002117262e480108b8f171c0084b91857604f411082ee971b031c0249080970b05245c24b7f8aee40725bec57920412dee0368ffc96e701b47fd4b6f80863fca5b6c0471f912da605c8fb4947f02f47e843c180de0f0203fc06900fd01f6034807c898b159426243c380de0f0a1e3c06f078d078603681e083b301b40ec41db80da076a0efc06d03bd0b462ce82d08b23158c2c844478ace111a236c59b08d911be2cd846e88d7166c235407b80d201ea03cc06900f1130e2b284c28997159426544c78aca131a264c5650991112e2b3844a888b159c22244498ace11222c9c5630b25165e2b185968b2b158c2ca42d78b3a0b5a169c59d05a50b3e2ce82ce942701ac7d3411380d6044a088c06b0221045e035811688e3166c2384a1180723f2a3b5c0b9210918061f1809d047a3c041f583f50c0119ce28885b08ca718e4317c6cb0c5d193628a820a8c3f02e41d48e6f07ce39aa2f9c5f30c23047408d8cc88be734040908d76883f170c16e841e810f021c77b8f331cce3c3c70f85e31d4217cc08e8d2a8be7399c063813b00c607e401a80ad211e17ca0fcc0ad03f117ce0bb8219009642e22f1c1c31daa00e41d6c6991e8d021e0438e5d1dc63c0c7048063027a0aec063804b044a05dc14283ac810f17bc3b580871cb234540e18ec30a4a04747454525807219ca043c0871bb6337c7088525023a378a292c921038637c2043c17700ca012c10d8141050a22d45088cef1c8a028c0f3830d03a2188430f86d30dca17cc30885e30c9a054c0d8808705e6358c26683e30a4a00dc7308e750ca602342964a11850a05040bb806504360aec0ea86210c3e1b4c37285f30c9a17f486980f506160c341568e9a916b0ee40e186158c2a00e472643b9850a05040bb80650096086c15d83b88ed73954386cd13023a04847438d990d3f02d401b810100a91a761f986019df60e9c77c45ef815a00d42e586011cb237ec847813d006a17f42f786e30c0e19cc74580a70d070c340ad46738d323c22300c6010ce6376a340c035015a423a339c285028205dc01a80ad0436193c72286730da6194c730467380ca02b431081f903a1194e02585f302a6417c6b1464f806a185634c8e608c0305dc032821b0576075431086d30be600d4056908f006a02b42fe8e1116ca378c08d905f1aa117f609e804b050a41222e5c5cb1ca9179e06385e5809241a22e5c035015a423c6fb80c7009204f476f82bb015a086c834806500d207540e9817503c6418475f43b9818e0eb60ea909b0c410e2e243843908dd0cc634f865286530cc42d4832887133bac1428e108507195c341416b80723fd20a9c0c301ee03aa058c2110162097208cc2a504b9038e32180e3173a0464619823b0a52136c5f1411982a631740a98119016a041c02a8037006a2e5c0908b7a82a704640a9816b0ab2153414e90c682d702d42a2854d0b3e041c02e816b02ce0ad40a58591076212320a9c119016a0a0c0718b9d02a6433409e90930b46167c185832b020e017402a8017006e00d41c483ad0502434c329869f0c021a041c58b9902422df21c5c13d0b360e2c8728fbb0bca0ee487643ad8a8a15342cf82b1203606f21c5c13d16fe4454876438981c6046405a859f02a6168c195810700aa32ac01a8037002e01741ca85a1173a2484105830b05060aec866813d212608ec1c481bb03721c342668281175e434c32786530da61a7c339860116fe2dbc09e90e507de0e0487742838232038c5ce8c3f016a041c02a8037006a2e440908b7282a704640718b9d0b4615642a685a10176179c0a98283075a084401a8055020e0a74635838b0b9631821c5c0e302322e742ac854d0b460a0c2d083ad042200d405d8055020e0a7411681bf00b201a40ae910707160c0a1d6c0bb045a096a0a9c1190176038c5ce83ad006a054a1d6c0e302322e7414180bb045a168c2d085fd07590a0e49082828bfb038c5ce8119064630fa2f3c0e307120c0a1d6c21104ad0a0e2ac854d053a17d20a9c055020e30fa08cc11902a602e489183b118f1054e08c8c6f01c62e748498283116a44945f9813318a2029c5ce90cd071231b402680870bce1b0434e90ff081611d463b41198b3e168c141832f01c62e7408c8c5317ee311418682bb16d1046608c80b9223a2ddc07182830b3e168c1978153023217f488e876b223a02e45ce85a30a8a15542d083ad00b20ec42618615137f05ec0d3476b8b462e742d0820f057602e42a285550a9a0eb402c83b109d6130c0d28a130b461684107859d18b230045b690e2834b05ec0d245fd81722e7418183a721ee421a2f2c3e507e2328208cc0e30506167c2d1832f173a447408c859b0ab215342d085e500b2)) (q (ReplayFast.packedGroup 6 0x5dc15d81d50c4242842fe869f1aa10bc6000802907122e5c10f817717322ebc10f817700ca012c60281e303a2428c83282f104b9148608286b485e305dc10f8c0503c6074431186510c4242845d7830b20ae0bc4750811b1b7604147a342f187c6087c15d85fd05e214ac2908e2e972f00a410f870d82ee2e6410f8177180a00d40f181d10c42428434c8f470bfa38421c4c02900020e2410f817700961c345cc8baf046201946028ba703c6080c5b481d105a6428c8328a3105763dc41fa8f668e1b08c410f817700961c345cb8d348e1b087c0bb8c0503c6074431090a10e1a2eaa5d7c13d02663a825d5cf6b0bfa38aa5cccd2b0576075466f86210d9742842fe43898002087c0bb804b17320e240008231012e05b42458ba71a5634f469c8cdf07ee1b2a5d3c03500b2106c03d4389812e059c000823107122e5c386c231180a00d40f1820500b201ec0e883950c4e0f6434583a3082a0fac1f38f7e871300047b58d350e1a0aec083820305320e24169898c9733094c1918c051a452e5e0328d2b1a7a0aec09e83eb13211c366028d348dd708bc800469d891605b230fc22f06360972014ce5500521c32308c30704d63faa0e9c317045e0972014c0011caa074c74380291dd5179e1178151195912e60a880c4877310c48114295866a0dfa014c6b5020a046c6cc400180023cac00080291e1107e620586ea818b08f47ec402980023984014811d018900a60008e610002348c3408028810f3e3c1fb8f8a8053000470884b9018a07e4099821902ee179c0e84001810e0a540008e5d1a3a2e141dc4001852a12e40258219172e029c0008e5919de01940bb81e703a2428c6ed813520ca33bc0938d63006e041402a805b0c3e39ca000c001023a3452000c001023a337c08e80fb1a6d0006000811d19bd000e05c8fd28003012c10c817703862e6400181330002079c34e4001805204cc69d8d090ed634d4308810500b60ea469b80011a612e66053811d1a76342466f876b1a6a00e4099806302aa031c5cc805b020a17ca5ccc3af075234bc83a8d30972f021c5cb8b851c892e5e04380c5170a3a2a25cce5509723b7a5c8c277202a196c1874b6f83c61a7245ac181034d108e1fd84228bcb00941bb4295916a00d40568087052a39645c28e8b00aa04143724295806a02b410b8b6f02ee0a545b28e4500aa03d40828d6303f2376c06181d1026a179214ac295006a02b4062905700b204141d8811b1b952dbe25c8e54852b0a5445ace5d20ae041c0828e93023636b214ac2951cb2415c08381051d161b9608d8da2852b00d405682951caa39bc025817700b21a647228ddb026a07e4055821700ca074485190651ce60f9c1d48e6a852b085c0328035015a01a404384b9018a012c0bb80a720ae0414372813321460a5483246eb847a14b22c6c27301c10a5608d83e31b8a0fa41f58dc91b9a05442c640c58972021c0e180c50dd62fdc5fa8e7f1d363ac401c85f3020a0a52375c69f0dd5172e09d80c70b951bae5c282a19a4604846da40c5838605dc025821700ca0a8473f8e9b1d6202b401a905700b204143b58b6d075235dc6f18ead1d4e3aa4062813b0dd50a8615080af038605dc025821700ca3b447ac80350d3e01643b58b6d1b6a38441d48f551e9a031409d8f510dd702ac01890748543041c15046e788123ef2372c1d103c601e2371c03900a90f5e19a838080fb0f5c03e46018276083606380ec841308342d782088bdf1a1420a458d847a027225cc0870bde180474342958d7a2dbc07084b9019a158414a858d05611806300811d1a25180603480ad0c02415a36dc33d06f1180607a80a70266085c0328df70092031c36d8ebf1516180483546db842e07940ba869d8bca0742300c60102a23bfc1f4869c8bdf074c689869f02423662292c66306210d0e1a183410ac10a8618c80af0292059a0e9cb651dd5021e15080871cba34740e983b9823a3a4a0e9c1210d3e36b2043c2a10772021c68a8e8b023a3962043c3b903a60864150804b010e0a0403281770a4a18843118625185e19440d881c3099a17bc7338e4519de3934739830d014204dc3b582f30bd239bc29083e307ce39d42968e6b011a184e1d48a8a8bdf074c043828102ee086415085250c42070c311865121420ee414c85ef1d42387c5c680fb1ed917be5c8830b061a17cc7588e7f020a00dc35e82b509f2016a292c1d10bde079c67743b983a60ee40e185251d85178e3098fdf01e50ee60e9808705320ee473388b51bb50ee62f181c312420ee46f845ef83aa074415d81e71a55172e85080f285430a842e58e931cba046c6d69057020a3caa2e5c1d304320a8401a80ad0096021c14085ef1c3e3c3c7338ea10276031c03280a70386415c02c8ed51ede03d43b583a901d63dac7b38fdf07ce2cba150c035010e1a6414cc2990aa60a820e9c0870502395477b8edf1dc60aec110813d0b96344c0f381d30c4242846fb86d3818e03ca367c6230ca20bba2e5cef70b963b8a206c061081911462288452839f01940e746cb844a43ea360c5631fd11af60218fee8d6f16747fb4153826a054a35ac0b720a91ace02181a080e7018403941d180ca0742086c06302190e060268380876f019c1db437f809a0dfa1c2c04d07090e0e02683828363012c0d840f3809203ca077c04901dd) (ReplayFast.packedGroup 6 0x34c6219846e99c7004c00e81a099ab338c1428d471bb2049c66a4d2f84ba08223e4cd090f91338e034806b1c72355c0938ce299cb187c10847f180d201b40358ce51c76049c6ac475d8eba0ba43f84d2d841e024c044825c9a57127c2b04d23802600740d34ca1893612ba64dc06900d6326c6504cfb9b7a04846964c9b993635c40908cfa9943328471f4d1d8036004c0734d1588520f72684c06f00d6341621c846e9a0301b40358e631e160aec7a44cf18ade09a4171900699d315e42ca4cdf824e046c6784cb18126022412d4cad823a3a72655c5790b821652650cd5d024e33a264dc11b023a330a64bc1211a09325611981830375062e0c4818b0ac1324603282170bd12eae19e8baa991305341658110990b15c42dc4c838292027205dc0bb18f3052c04e46e3816a1b8a63bc6e90da931c625a8c6f9f62161a259c49b096531b65d3850a98d314d4630c5d50db9317e28383b698bb01b411a809c98b308e40dc4c558186031c65a4c53845e0c1a628c04920d531360238026989712942bf85609893023c046852a988f1324288851300fd074610b817503ca0742622c09b011e06ec00b80588e8f10043a34c43826a427c0784c418a16097e17081cb059d096612f808d04b130fe7ff865c987b073428d8f1298730bd413582ce98670ba480c4bf3845e0c225f6c499095d2f062698bb78cae1a923f4c5c10b6103a6064811081cb03a400a80e48fcf146c2dc47e586c6112a3edc5bf0d511f4627c86a88f5f11142ad84c28f3f10cc8114771846a0c1a38ecbf30fce1c742df87d08e8f0d141c9471d8e8e1dc438e47478e8e2fcc3f385630f5e16c428a879e8f5f1f6c2ab84450f5d1dc63f4806700c2019412581f10c521a5c5f647479866035403080650e8e1dc431c86330c5e42d45db871d032a07ca3b8d06f04fe1dc40ca8bc08fb70d3c3cf87af06da1f6c3f2849b172e30de2568c358d221aea619cbf90f5d30b629e84ac985310cc22442c185ca0b02611c06100ca2eea610c433088d307e2198c1786da112260ac3670895303e2e1848c9803098c173828a97f310c42234bf78d2e18a25f9c7e90ad6161c5f986d697eb0db42644bf38d721fa4033806517d92fc63238fff20dd2fbe2c0829c97db1f94286c51b0a192fae2c0845297c7128c0134be1846a0c12339c5650ce52f76219844497af0d3c2564bd5894612840134bd3886611aa5e6c43908d92ede031806505b62eda5e5c06700ca14325e3c2db0b612f0616d871c977b2f7c1884bbb849a07c25dcc36708892ede3b88747176709941614b9780ce01945cb4ba78db21aea5cbc49b0a1d2dbe11a82cb2051264603480af01391c3600a81a08dcb16bc1ec46cb808201ea35ac3c507920cfc1f0469d8086069a340c0bd0d39193e10d830d05dd187e2b281a68c2b00d403d4483890610e423545218a2a0f7a1d6c46714250e2605b837b80763f221a4c44706f50c7621c847b08d50c5606482a1828e044212bc0a5005a01ca0e9c25b01361092014c09702cd000612b800100520a8407a81d285430a847228d6301ee376a150c6810be5095e01480010d3e0a8407a82571cc10a8618a868105410c5607a825781760eb2102c349068e15820eac06504420aec4c841d3816e305a014c0290002074c0ea8b991e11075674586e51cb1074e01481d3013e075468a80a51e2e3c24083805d07623c6a0eac02916ca3c22041c22f062e2eba03ec3fb072500a60e9809f0052000403e80831cce075467780a1174d075601a809f0c9e39140548e6f1fa639ca041c09f010633bc05280a11cde3914730810700ba0ec473940838c9e2e5a03ec1d3005200040ea838900fa2e6434f86ca810310c4222407d8712027c041861f0a42020474d80a91eaa148401e807d040a08bc0bb8e11018e095a102c315063a318462f85b080fb081403e43898d6a0e2430a86cb9a46028474d46158712052418d809f0c2a348a12bcb6f04ad1ad604f861f0712042482b4389862e08bc7df41d5800200a40e981d51732020c06a83890d6a1b2a0eac02903a6020c0ea43ad864642fc0b341d582ee0eb45d982bb03aa188485085fd176d0eb61d6870c8d9705dc6918c0503c607443108f470d9638425dbcde3023635425d9cdbb02363a820e9c00103a63c2472c8b991766368c0908d1497672e646d180350d32046c7454baf817e09725d5c3a107252e161f485e085e3401418741d38052000417881d3016e08bc5c2825c974f187c7224b99816e08325c2c3171cc1074e05b81d30c3e2e1408e8e9a970b01c45c246158242059c0808db483a718540e98d23170b17cc106c03720bd074e0e98b85043e05dc60281e303a21884850820d1c212e16099813b1bc518560a4822f170a384410f8177009604ec691806500d2301404e81e307c642da178c001016e00a400082f11cce376c5cc8cef0c2a39145d381271ac52e9e1428b9919de18547228137174e39340b581051cc12e9e10f817703d2074431090a101e12e6630a8b979c8a087c0bb8c0503c6074431090a11bb6012c14281531ac6148473046158c9e33bc6ed82850282185434f8d628c2b087c0bb80c301d617c485181d103d21852178c02905e20eb435ac21f02ee047475082bb03aa188485085fd1bc5188e118825a875b04841c4c3891b7600dc1d64389843e)))) (q (q (q (ReplayFast.packedGroup 6 0x119e0a784669fe716fc6744fef806a40d27f4c2ab19550eb60a783ac9fcf0f141e18433067e11227edc09b07852ece031806517653f66203809c9fa7102c11b809c9fa3133c278871c9f97066c0f94fc98e3e144c3ee4fbf81aa09fa7dec6d90b0d3ee627985909f6f09ac14d4749833212ba399c7330e92145412587068e931d243a7851b1f6e1c1c033806100ca07c431486970a1a1d3a7dbc5130e861d245cb86b91f6b1b1429a4fb1832e2fb27d3c22d037d3dfe0108015034d3dc60bd81bc9ed72e9c2c44f678a6e31842c54f558abe0a7a5cac0391729087e0a8848682ef05dc10f4f518086039a761cf591ec6141c7864cfb99f639a264bcec3192e39227a6c57f093e13aa7a3c0b704b91ade7f581f70d6d3cce38a853488cf034423340c5815a0312795cba501e13c5e01a83b12069185605686149e2710cc2364f0f829e03a2785c56106863c2625380269dbf15ac76f4f03866e0ed2780c309060e0b647f54d7189b235c25b9c18316e514a62be84ea8a4f149c04d85289dff147c2dc86ef0c821a8c144853d09a52f0624c8bed0a3e2f0277dc22d037517461ce802d07ce0cd46cc85d10ce13be619a83e704ae177c627837e9def00ec1d780569dc705a467a81669a7315b424c8d390b0d3b7e80985b69dab03545fc45d38ba6162a760c4690225324609a8ec08c4b41143128c909da33f841c24d1380c2019c6894ec3824e046c6794ec1814e314275fc1351d77030c0764eb1828603b2756c4c31d53156c2244ea783d601ca750c49f09853a7636e858a9d3711d434985f89d27147c2684e8b8a3e0b9c6424e87833609fc73fc753096939d663b90c4863f0c7c5d74e7381f604d40ad4e6fa15217ea3aac75520dd39ae36b90150bf5399e33a8c4f1fbe319400380ec9cc3127c2624e5d8ab6153c22a4e598a0a140c24f84c89c8712642564cffa02a09fa676cced1c86048467f4ced824e046c6764e558ad616da726c285044a310a71fc2e50b7538ee19d83b49c7304ec8364e2f8c6a1b5a715c199208d0c9e193858a9c3f066c25a47138af60a9c3894b9184c62e42708d0150cb6382612783129bf72fb46fbc75304ed37c621884548ba317441a845e38bc606c25e3c59d178d378e28f85b69bb70b9c8048dd9861e373633186f29b97030c6284dc985b20cba672c5ad19c9371600b81b88c9f04dc3274dbb9f7216041024db5827604f48034dad84d6368e16d82d09b330cd41cc837e9aef00d405680569ae310241c947758a0e1dd26b6c3d11abb0cfc1e0446788ce40b26acd01f03711b4e09d86d286430c6419082ce9aaf10ec1a68560843f087c0d84d51877a120a6a4c3730086132220cc419091930e616c8c389a8f254c06c88629a7b06ec00e809c9a731b5c35384ac9a6f167416c85b09a6b15b42c24d1d886234062c0856099eb170c7f34cd7806e016a61ec57b09fe164261bc49b095909f661b86a1095e14e429e827d0b0d30de31c86dd04f614ec2c347f3829231723f6c50920a616da3ebc5d9047a14a23cbc49f0f2d1f062c0844e8f7f146c24d8c370a111ece0138fa1088e03740b347ad8a321274284476586b60dac013475d85ce0c4203fc04100fd1cd612085348e4b3b7477585071de91c5634886c68e2717042c94325864a1d743b247039e1a34a40f38f2e864b0c9438985c319d21cd4381809501260244036872506121fcc29587150fd91c4e38187130fad1e5e27a84c28e270c9438987ac8e73065c25a47138b822df2381c7350e2615bc3d987030e6e1ce403780690f360f7c1a7836d187a1f02381c3250f661cdc3df8cd702c61c0c39b8cf51a02116c3cb843120461e6a67ac09301220c2266bc5af0b4e33d261ec19b18e11eee0b183328f671c4c04980910f660c243dd82e90f760254049806d0a5630f266ac41b09291f267d485b88e2b0ba461e470f9ade356c08e8cc0864f1b5c80a906e864b34e4193870f064a1c4e38a87128eaf09e43aac63d0dc2162238ac7370e290c9619287358eaa1cdc3ab43258f92024c00e81b906460c5c1928cd50a2a1cd468e87370f35335616e8069002601b400e81a704210c963e4832519370b745c1c5650a2616c239ac7f119360aec39a47c985ba1dbe034806d041e08242898d228ea71a8431c470f9a6a1f243a9856f0e1e1b5c2c3470f864e1c3c5c18d350f921d4c16e856f012601a4036801d00d61a9c0dc85870dba186c2ea8cd5031e1dbc1078241062e0c8c0e28c9b0e6a0a1469b811b0242335a698c26301b209e23b7c5130eea32843b74cd580de01a4036820904820c5c19187f10e6a1dd42f985070a692e0e68e875d8e6e1da2193cd350f920c9c3ae87528f8b15f45c1475d8ade1cb40ca875984c642aa3a2c2e91f591cd6034806b19aa326a193cd351a721d74193816305610c9e19083270632024c00e81b90eb21f140f18013003a06840368d310e8a15942d885110e691f160e687c50e6e1eca69dc6d7202a411a3aec75d011208323a2c195032e1d1239ac1950e691d763f881cd0eb933d604980910112096c184832e8ebb024c04883090eba326a3f8c06d0fe233d408e81211ad933d63f8806900da32f408d8cf49a73024c048806f0612038a698cec11bd60a1475d473780de01ac69847018e02036439b4d379a8e32cc08e8d489a6b0aac044801300a9) (ReplayFast.packedGroup 6 0x263c2dc51fb85c620fa8fcc275068547de4fa82e9132d47d6173898f85ca263a8f9c0cb019a15828f8c26504c626228f7c48508d934ee69d90c4a36f46dc85e51ed849e376a8f5c2e5204145be67f86c49cab161c862916e926f093c49b46b5a05239521ddc3dd0d6a0eec7ee512d886244b28f4c51b05ce3eb28f3c6ed0d4e30da8f2c57d09d9468636b86a7234230da8f1c5051ebd0c1e046808b060d478624d8508a38310148e051df88e62f628eec2e7061d476e28d8c69201942a635390a8a3b3065c8e351d7832e224280ecdcd0b7110762bb85bf2039105e20e84170139475624e850aa3a70d742225139a27212ba8e8c57d0ac23c262528f08a39f0d742244e9da052456a6c7c49b1b1d31de2b58c769bef3a7425744b3869e37dc25951cd8a36142a8e5c24b039147262ae85289d3b1a8474e4625842e18927ccc6ad0c3a3e623e4c7c90d854446173851b222144ce13591331f6d471e1278f33194147166208b1ea387273c1738b24a38301bc04e51bf833646f2852c51b0b6e429465051bd8332226a893c081224e2fe28ddc24f0a6946e6832867d1f8d46de80190f6a36b126c28551af833246ba8d8d1b1194146ce1548594a36318c435651afa1ee1d4c65051ad833646ae6fb8ca0a353466c18751a7987e09e28d2c49d0aea14648d1c1af09a546861a78080a33f02d402e519d8332098c6fd4b899712114a6acc23b1ab12dee2ce8b7aa337175432f5199849e22ea818c3b32061463e29a86c5231e1b0a8cbc24b0a69465621d8560a327146c8a7519187660d3c1ec518f8d723ea4620518d8eca130a8c5c51b217946265b9918785260b3a3b8cfeb0ee20b42263c24d0a690dae1b584c68caf195c36151858a4e3cc28c1c51b0ae616da8c0c4390ac145fe20183c2a2f7127c8bd517d893e131a8bdc38d0a5145e628d8532a2ef005c01283749a5715946954c6d98da161a8bac5730b7145ce125914ea2e3092c0f74eff8ae63bfa8b7c56d12f13456034806f0112025468a516da2ca0b3a4f4c56b0ade15b44f4516b893a1464285516985a20b4c0369164a2cf01ac03682d2a2cb09c41398026a2c7128c0c650d7a1ae0f7a8b0c24d061d2dee1678b7b0ac14576130915ca2bf0cfc1e1515d8ad61d5a8adc51b1ca9456628d845b1dbd455e2b2859d04e2128c2b05155877210a2620c49d0a463104642501189e6165a29fc42d0a7e40428a9cdd90b7145460ca8276a29f31a4862514d8a3e14ca85bc511216d40468088448a29706040d051498a36142429c85b8a28f065487b4f0b8b3a009c1388f0aa28b170469b513b833615ac89d5143886645061b68444878f0cfc1e350938862424a89fc56b0ade27b289ec36d010144ee86286359f661b5c29e8634a27314ec6fb5137a10a162a7dfcfbf184144be2ce912ea26b15fc2538560a2672dcc167513186de0f8211acfeb05a208d40ed512f84d63472896c445069e31ba895c33f008a0dda894c0d50bf5449e1a780d5222612ca892c433008e010c22450538a4643d48298c84a247158c2ce826b0af615825c8c2e7172131be6378c36a24306645c8511d862605542474d8f832e3eca6c4cd811b1e133c6c446118226184416951198dae036467f49eb802e27aa14dc57b054e0a6a88bc6570da9445624c856d1f652f8e26584c506e22f8a889c75304fd44466ec90bca21709ac2bf829e8f8310e43e04d2b8b0234aa884c0c3192138be7178fa2a20b30fc13f425f84be16e2881c57d071a113a87fc157101d43f60b18490a1f7066c87bc26304ed43d624e85230a1143ce16c826b05ea0b42877c3f9091942c617390b0a1db1104087846ca1d706645f64c4b8b3a09ac62550e9868a10041e145258a4a1bca308c1130c21439e4e082e715fd38be1318e2ea1cb127c871c57d0ac143861e583f9088a10d421983c8a1bb0fe421450db811e0f2286cd0850b11435e1e483f907c1435604c8306a1a70b743f450d18192038218ac3150921433e72c84ca845708ac0f050cd81720162863c5630b7e16c285fc43b004d42f62b982e70b710d361a683c8a0b3170c82c50bb8afa13c27b5c56d1ed61eb285ccde3205340a437750b786ca1e5a859c18f099142c631b85fa9aaf355c1e44ea189e63a82855c6b921531b142994de38ae2378a84fc49b0e91426e5f685352133070c26950938af2113a848c57709d52c4628f8b10a1133ffc13f508782ba0aac196508599fe1b5a840c02704e641e621e8560a0eb0b8473a40d38ab6034a836c43d01a541ae61f8312a0d300640d3427d833209f23f4c5630fd1418628c8b1498ef31dc2c4505f85ca28e282cc41b0919320628d8c80a0ab18f413c4e6b9cd63e8a828c50d0a361abc37885b8a0932ef47d1503586e240ae0cf84c8a0531b6486250058ae60b9c80250218a3e3212621c0491885406e2b58fb2a0332e9c28650138af21712803c18304660782802c1af1dfd3ff60a3816c9ff705f40d34ff78a3e1d127fac56b0ade2452619c5731865075609e81d499cb16ac6724e938ae23a4a062c06901893a9e0158ea69fa304fc0864d1d8ace34720e7c221039d3f1e1f28f0297cb053c7604bdb84623f1a5ecc2e720112f46059807a8d03052c34041538092054a576c0b715d92f3e031859b00ce2f6c7f88bd900ca2f445ce8bcf21e62f942aa854d1fa1)) (q (ReplayFast.packedGroup 6 0x2ea62d685ab07522bb47f7820e97033fbc0938b6a8833169424a85650ac610645d48fef0a0a049c5c04ba981fa03d41ca83b10e03117434790951d7e2f0a20cc5650ac62ff41d8850481fb4b7407c80fd17524b7438085650b5a159c2d590570dc602d402e8c1125be351c967841902ce026c8eb82530425475e2b380d923ad4b7e2b285671602304e0cc8950982302d402e8c13182130661c684fc98230154371803b1821304e82b86e316d630741d883a91832174460952dda5ba158c2b38868a5bb159c40592bb0aca159c431442f8cce0d5219cc5430a9212142294011867210bc00844198b4a106404e52db8cde199a96cc3d50d954b5e0a08ebaa5ab1694969c15f090212425dec56f17791b6e01d86daa5a315942b386daa59f150c2a4814b08a5106623f8418a59b205c0cd887ca597256406c88688e03159c38047b78ac6159c3db526d806249b2964c57f05450b0e13281cd058547968f290bb071a14128d1c57523454b1e7798e17050a3d2a636c49d0a3231b25bdc91324210b3616683ad16f54b160648be4a36346c40f7525b8482496a232c19719410d2e1a5846507914b0e8f98026a58311bc787846aa57f066c31a52bd83ae0b522f2c0170bc94aee0cc8634a573144c2624169816a05a2921d243004d345e0a78d169c6b04ec09f8e349e730f9c1f58f38a56f10c491d52b58ace27ee2cd85b083ab07a446c415985760fc428381d513f6056441d52b3a4420cfc07152b188622faa957c56b18dd38f65fc804508890af61748269057937362058bb499f3373471e8cf89cb714442654e41819203342364dcd824e33e26bac06500c6396a2f5c137015217aa67ec23703c10a262ba81af05112f266e6875c96cf123405e849096c72d9c5e4812716c52d9e090811b16cd33ae6758121023633f2675cceb024e39026b0cd61198d35ce6668d67023a35ea6afcd5f023a35ca6b0cd75023a358267cccf90236339a71ec1211c794ab609381211c954aae0ca819712e93186630853692234aac488819511514aae0cc8197110d4aa601080e09cff39fc13d52a7803e0dda952c1810d394a8e0c184db03754a8614280f0a53f08942f0529d81160264212515f87f2457a94dc3b308d54a662e18494a52f0444949c01525250afe13482bea52b053c088529380460dda8fcc025004647e25c3c135170e03aa948c039034e068428984c2a51f16fc24a528d893e13cc262528b830608cc0dc5289a07a00e404680549f8702dc7e15287817e2dda942c43108a53766810824f1bb121e653f815710f144e61cd8414a1df0cfc8bf428d8092012c146447d88fa43bc23546358c6a14e489c46358c6a161a941c56d0a4616da92cc55f0aa6114a822cfad229e0b8492c4bcb9f42111217dc15d05f60ca2367c6ab0de1134621e84548573146c2b5849d218a3eb435a914f0dae1b740a2824504a21ae43558bcb0f5a13441f7804d067617ac14183b482f30ae40bc86cf2089496e24d86a10d5e496c25752298a3648a41978241229d4a0685a82bea15742ac284527f808e347a93ec5bf0b2149ee2678f528b9b0cdc01985cca0e30524838527989be2eaa93bc1431d7549d61f98d98a4e70f9c6cc527180da08cc04e526f87da0cec1bf40f3828603ca936c33507320d42935c0b307f20f3403d80190781419e833865a9bf706646fd526986ce144c3cb526797e20afa801d00320dd49965ec92639b9a485a833c64520cd31866308586a4c309942a0525fa02a099429f8540851309a41718288a4bb1a9c35c8bed24b746d40c781cb04154966120832aa137126437686ef0de21a9c35185d52135495e75484c8a4ab0d9c5ee525389ce4812843c5c1210d2f062b88bc09d7f03dc75f50358a2a40d25fac51117e903160a880c49d4f028c753522f8a2648ba8d9c57b0b7e46ca647c59b191e17647f880e29c9b012c72650978092425a6dac1331b69399e0248e669f7315dc7dc4e3980c638e2835d06b20dd094e12a82530139494601b8056977b2ef42c3524f81b21d5a8d3d1a7242d4936109821104a607820fbcc3905ea07dc197524b8076016a924c2e522a5491e034806f07bd4916035806f08dd40968128454a487481c904524197d617fe2af8bee8b97172c2ff523f89420d84261523d85ca246291dc58108a941ce83980e2a47315742a7829c89cb13942b0523788e6124291ac2e5103548ce0a88304a46315fc277522f8946067426249ef93de2a328cac581232907be0e681eea45b11ec5e6522584ca48aa83cc361086a1122782c57d20f13b16035806d1fd5347e03792249a2f05441684d0b9a163c1468f81e91d95342e68581e503d6345a685cd0b03ce3b1244ec2e705ca2272915c2e5057d340621c8d00a4530b847d65227808e130a386c0210e19489619f8026a44703b400385e0a443285407146378c6e09da90fd1fd17de487611c81baa437397c1868e48a433101c1c94c018ae630024f7ca4505c627ba90bc2e5062148561df83d8a42745fc2374c91818e3242884c06707e244228fac57f240e15824fed1f513f948460ca81c4a41f06548234a1d94ce0b9450e520d82a2115a905c08d01160c12904c58120f1481e136826f004d481611d81baa4073c8c7bb82bb1cf127f64fe82e9134548063b291ff8b0210f41378560a3fb160414f498fa17a) (ReplayFast.packedGroup 6 0x32cc6668381000e332c1cd83e70152061c2fc831f8d161052003c00719a1061e07d80f119764c6c0c38c42800f003465b80f119762d7c5ae831f197e08640538006863f0ec404c808b012e096c5d78429083e4a72003c3b10116001c0b9c0f500b9001e1d880f1197617f4667831f2542018c0038cb5029a32cc6619273050a05ca2feccb3029e32d40a88cc301e232ec14285fd02e72e940b9431f87e6423c663417381e232ec3b58cb902e60ec404580970362070c2668cc100ba32fc18f8baf210e140a950c0f11976012c0988b2f1fbe32cc0068cb701e232ec9398c55029a39346615273826203b2847c3f707de334c66483451ae13b460c581e098870a146614bdb814e0e060068cb6830f04c40a6818719650dee26f81ba830f315407640f1996603c404580970372005c8478097037200940c3932f19a1061e04b81bf2542331c04b81b9002e022c02c928b197a01940c381bf0262334c1fa82230a520e540068cb70762332c054931081e3310c266800d196e334426d84df19a6331c07880f381f63332078c3f501160dec6628281001a32dc04b80f319960ec402e80f119862f6c0538cc1197e0a945d740f387ea0cd4054839717b60e046618675029a05447ef8c5501e6333a621c08b012e06ec0df8017004a0a0402a805901ea33440068cb706f64cbc1d88ccd198a331c665931b1fc249ca617c5f90cf20e0a5edc13104520fd4375ce67188601940058cbd070a133464a46778282313208cc0b70231178e1f28337076d03c611c80b9001a32dc09a88cd00b2331400b83350376133476880f0801b33440068cc70cee334c37585e2801b0ea400645e399822f6c65f400d816a4cc2004c14100920a140048c65213a30bc00681b08013001c00485e2a543136c6685223996604d404183b119a1020e4668cc5017201645458f2b1972331c0e18cf9198232fc33a80831fbe4a846614f2b807232e40e18cbf1966330405b805d020e32dc09a80f519a205cc025803b198a00646b88cd3044e488c665808300fa330c26682851e5606c2911ccb3026a017407a8ccd01520e741f584150d121a148509222a65f0ea426f8c4507254cb6009806f0112332466880590762332c1d492a3198d4cae05b809ca5ff04dc10d85e0989b01941108c6486870d0c62652a3a6564a8a864d0c902b54a8e05483e5199a44e497f8688a003085410b8219043a32f465d92a319a5366604780588dd71bac65d8cc11242070c65c46eb8cee334c11d84db0376005c9964677996619dc65f932f266d19de9978389198a0fd46668d990cee173c0b58cb90dd608b480046eb9976089c26781730362330414283230dd6330a99bc0b500ba0ec499ac53119954cce1d8805ca00340041918cc0a6630174997c10719814cb634c8cc0a6570e6c6664dc59b8a01624f5c9eb00b10d2e201834aa2bf0f2c8af532988d23fc28fdc1351965417e627838299f3133c19a83f50709262e27a85131cb1231e1d08d708e1f33e438748b9a0be2a12457c2e705ca262a44ec89d113e22bc17488c6913b227445682e31171213e91a91fb109d48d691a882893df27f44f753279f46279216ac2db05a9336666c81e903ca337266cccd903ce37b2992d20717dd4c8e3fd80d911214c862b289bea63f00641c9531d8186425a982c0652609428e2f890a3039d4c6e09a80f0a63300f4073531781fa329298ac2b517dd4c4e2b182af18cd4c466288e67001e0dfa16ac2d5029a0b3a0afc15f092148d691a881c93130b941738988a61f033c088530d81724942985c9cd143e0b8c5345309816e438e01d80589c8b02dc02e4d738862438a6b1c06f00da01ac16b855f08dd33be2889308992f325c6b945f380de01a403585f31ac639140938cee9ac701bc034806b0be6358a984c36d248d2f265e48bd8a60f0d9c04053058442425a6c2c1e903ce361231bc11f0c6d469e13291a6a60709743b753018aca144c67a52ff989e49ba68ac5111a2a0d9492352fd84d63b126b0c06d00d609ac16a4ced99da358297dc09100de01ac1c552f9989e0e0297bc06d00d60b6c1694be38a222f8a842c199210a43128b9c51b22e54bd628884c29d530db47548bf4a0ab30dc63786ad0a764152979c023087e4a56237929508d544c603a82db0a2a084410981d7017e44c401352f1a0460d8c21a90d6a5df0b6c97681d722d94bb6013810f22d14bae1ae83bf0a4140ae28983732055324e6498210a03b128c0ce8bf484cf0b9480e921681af099c06b8278a0cf0b948339216864b152c2d685ab00da01a4762820f064933960a48bee9833152c2d6801d00da004c0348ec519ca0c9207ec5430a924bac07e908318cd10662b285430ac6152460c845481fb106408380fca5d7106407e810725c94ba688384eca5cf030c07752e58aca158c2828c66a5c70f9c1c147598ade1d62970c975032e226296fc969032e22525f3c199032a23ca5d6c53d04ed2ea619782ae8e03150c2a490831701106620c92df0e012e062b285630a091c0607e80f517ce1c045d68ebf0bf21a345c0839508b91c0607e80f525ba0e545d48700982317e4346845c9753159401c81a702fa068c5d48c10a5bb159401c81a702fa068c2d685ab1fde284410751d78cde1a3a608c5430a9211525f3c5650a8615245fe8be7034600e40d3817d08aa))) (q (q (ReplayFast.packedGroup 6 0x10419f83d106ed15462a88f54a49f16fc24652358a22106c1b283d8a45708e40df51d781be0da4224515f992a0b3a4b6c3ad08a924d649a896ca23b06d40c64935a3ae24d2634c40f251d25f62b8851f2136378a4bdc1d71fd5258e634858692af127c5fa493592ae25f42df897b0ad6170c49a824f0b0e1b7437085d50cc614dc207911c92af12344b1895717ba457c5e952238a2a2f1a1ffc49923450d1e1ff8346a41310c48b08444a3f72f7c90b51d788f6258a8eac4f30e2537ee5b3842509192d6e4668494962b2c546fd8b0e84f712bc3a9827a96ab146c28f8b5496b32d6428c8b5aa15315f422a4deb893a148c2694cc78496331a367c4991bc61b3c7494cdb8a3642a461b47c98f9214ca66ccdeb19b2336a8d4c43308f60c7419f8450a2c33f0424651458ac6451213dc26504f5444e8898beca21b06648898748801b0a7414f82390019441e127911aa17f10c45fc8445008a0ddc847c33d08a9421e17a826b17dd41ae47088e520834aec44850178a6e175431c500183363cae3539015175a12ba767c6ed0de64054322866320de485c08d922a9d8f299c67488449ccf148c8ea4ce9855233a2726c6a9055d37be75e8ecf050a37ba364c6c90b7903c61f880f09bd701c466c8deb03d637e2014c08d00512556010802522ee2f8c1bc486590ca03644aa4d3da3ce460a690c5c31a6d346628d91b49a1b0fcc1bf91d708b933e61f783b499a707348b54cd1819a42fa5e8c03d17a1333e0648147022533360578ccb807a01ea20fc5430a9a107a65ec199197a09fa664c03900b5331e28f8f331f6133164af88931f622582661c57b0b2d33062c39017038d0dae24f84f506d532fe0ab80d920d532f63a984b0997710ec1c78454997316a49694cb399662bfa1a1c291036a413c9599209068532de7a58f0d0576399265ac56b04fb259c57f8bf901aa32cc13e8b2c996744f456d4c83a35214d262fcb7325913156011801901c1313606c894e902b06b440a4c4580de100c63c417382e6348468681e51a31310e2d385af06552f6e20d83e0977337342ec4ba584c6493a5c2c5130991213e2a88bb88dd703543aa42bd839a0af2267c2e722c111c60598078870b159c2d8438187d205142f04347847a320a12ec0c90225061e91a884f05ce0ba4415417382e63c1c0f48ecc82e707ac0f38ec681e702a45c240f1866e317a041c08d0371015e0bd8342801b407c0dd4007800e3342004c059188a4c7a003c0090106334c0038cc7075203cc6b84007800e32fc80080091996061c0068cb719663334005c3e7026a03ec1cd805700164c42041c007197e002499a405781f60e6c6214007801a32dc996800700ae334a003c0091996003465b8007070211c466392a31991015e1c48cc5016e003465b932d010601640b9801900ae313466340578012332c666839d07d6061c0068cb7196604d41be92a3066a097402b845681070e240048ccb001a32dc1d48cc70d0a4a8c66784cf1991015e664840301e100260048083197d0026004834719a60ec405c817300b200649978056801340045ed834719a60ec4659800d196e02e40b98009199e0fdc09a8cc70006005c01d8e67198a33e419a8cbb070a13345d286ea989b4cbc7958cba88e310142384c43826a09721ebc3e7072e0f5a02bc05719750d1e05c8cd1188632fc1ff8007189a0d1c65d4c4d8476136c69e48c7867a231a621c08319a12ebe06780d1171d2e9614081bc971f138c274856089cb13842724b5f9b462dcc16b4b5d87d608a4632468588e6115a267ccc5198e0cd41f3804d00de0e540c3800708061a14669800d196e02dc9959107221a08bc65d8cbd1986133c09b92f918991a16201800708e308c499543818812001c118932b00262bb46684083801a32dc1d880bf00ba001c996838119a611c465d800d196e03d40048ccf0272020a238c0bf076201747e189eb054a33021c0c231171d0d1e0e18cb90ed63342113c4cd070500266668cd101720ff40068cb7000e002465f932d013a441c2f382311976330c66981370107020c6594009919a1dac05c83fd0012331c0038cc5066a0e641138cc900de0274800800d196e029c65c8cb3026a09741fa8cd30476070c65d425d9cce0dfa113c009198e33141cc9001001a32dc053806707da32cc09a93108013002400c8cd1000603ce00c8aed197e40040068cb7014e0d146648067067a331466583db07ca33341ce84150f221a148fd85e0801348640048cbb09be3342078c007042a087412e4009880e32cc2269219099a001c5af8b5d01e6332c078818719a2135c26c84dd19a6089c71c8009196a330c795806b059201648fa904084bb4cac65f40f181e6332c1f580f081e7015c078ccd31ae2334202bc00d244632da003c057072a001c665808b199a438c1ce8cc480af33340788cbb000e332c02b83e9199e05446618cb3050a052c65b814f18aa061c07d825d170d015e098800d196e015c661814d196631540798ccd182203b202bc0071996061c02b834719650976045809706160c3412e8cbe868f03c465d80071996061c1128008830f02a41c04057899a061c66380570752334202bc00d196e061c663800701e232ec04c808b07261d1c00c833d068e33241ed805700ce03d46598e4d198605340a88471152117f61cb8294830f) (ReplayFast.packedGroup 6 0x16b42d185a90b5e04c424a82bb816a3b8a0c3c0d91089056648d9347100904c616d86c9209a039416e8fbb192e01a493581ff040e080c059809d042a04c411d81871af6359c6de8d531baa36346e38da5009205d40ac41878306046c7518eaf1d1a3adc15d8507123620ea0c1ce491bba39c472f8e7b01ee4422098c1310306393c72f81c31cad060e08d8e811d2e070c74441319b1a36c40e18d9c821b039431d86c905b60b742d486e9091a12444cd802901320524086813100c6060c7118cfb0092031c300926b03fe081c9268fdf1eda3c4476b8f6502ea17320c1c2dd05b618ec37485a9091a1244014899b01320524364810d0262496422b80e5030e0a042c082a32196060c7ca8dd10242350493581ff1f163c842838814830716d46ea8e330242030c9738d430be207fc83f8f2505763f42098d25908ae39dc73485b5030e39ec2c090cb054504362d48491133605240aa80e5021a39dc7348d670b6616d406c891b04ce24aa086c5a90922266c92c8457029204c4072810d189a36f46e882e505d20aec2da89991b4a37542c082a30306494a086c91b1b7a354c06389f7021a0b9c2e5491b81b2246a31dc6c905ba18ec43a815714e918ee4fe86c913f221d406c906f0c76175c07f49fd8d920b6c51549f98d92259a4cdcb6702ce12424c4c581045a0a8a424c0b9266520d62188fc108891bae0aa92368dd316b42d185a90b5e2d9c24881471dc51b262d482db0d9211ec18e93430d9f43a422b4315862a2fe2364c84905ba0b6c36486cf0b021ba441a857d0dd6262453c89f91fee266a375c84905ba0b6c36486cf0b021ba441a857d0dd526268f88989087227f45178a0d088a45041a78d39145927f643c906f234e18cc08f928090f304a4091906690930b7416d86c90d9e160437488350ad225c451a8a7f13be47c41718a3702522ef241acb4b13fa25bc5198a7d13ba47c47678473179a2fe408580d524cd1bae4b5891f1fee243a374c2db14321b3c2c086c90afa2c245838b031fee270a367c6cf16121b3c21c935108da0b7416d86e910f210e461080d518aa4a84065845514fe25c451a906f202a196c571831107720b84171921923de277a374c2dd05b64d4468286cf17f203543758a7f12e20b6c51a89df20de0b8c3199015216a196c15f811f06211b3e21c935108da341436482dd05b61b3c3748a7d18420354239896f14663b3c4ee86eb269e21da375c439088a0cfc2d685a3248a0ee49a546e98d922c1a367c8350ad60b7416d89f9125e1b3c52f86eb17f11b3e16e883505b64d442d685a314be27e421c846d08e63414610844501aa0cfc374933b06fa2124983838d14ee1b3c53c4849949a491422d88488dd324bc132899b04f20ba43748632906b10e49a8846d08e60b7416d883520524c3241ac43926a211b423988351c7e0b941328bb10dda1bcc80a866304f2046c188483588724d44236847305b620d44c48e74906b0b6c21c935108da11cc5068a3114320ee450392d90b5a168c922915910694d4616d810b268a11cc787935126a60b7416d935726aa308452f5357984225429aad355176338fc5d89224a6ab308450c535385b64d147878c2116114d4616d93451e1e1b246108b06a68b10e4229534197c20822546c24f151901ce0508072a65b16b42d1934096ff0b8c15f46c98d922d0e2bc8b15887211ec22946c985b61b242d48ac50af210e40408bf90d524cb499e92c1217e10041c68baa8d9315e42d486c90b2129ee9aa8a5e8d930b7416d86c891b7157400646c991b616a458a84f325b22d249a1847314f624d449789710d92247a53dcb4314f629dc0cc912714bd2d0e5a18b7f167a28b4364c24f0a360b9436451ab84ca35460cc91aa96ff2dfc5188901833218de13282e50c6e24025bfc199224e46ac1328a1896872d0c5a04b4988724d125a1cb49161206648934b1591b6354496c857908720e4c22a48db8af210e42d4934311b62dfc3e883b926a24d4c1278b431432099458a4b43a6ae147c28d8b42a6af1b249aac2e514314d4e49a824f12e2146c36482e512354d461dc8a5ea69f055c8d3518d8aba09bc8c6534d85ca37629a5c58121d211529a4ca630a4629928f7c5ad0b462e3c1514ffd87ee108a0b6c4391ffa47bc0b651fba3f640329a3c0d910614d16998846a9d9f09a47678bd8a6874b6418e847b091a106c9985341971e0a7a922c43917f2491495b92c11d761d1a99fc07701c14cf62bc8454a67710e491d5339844a088476e52458872491499bc34717f14cd63658208a66310e4228532da60e10e42bc808117f21aa41b092c109e6114490c8454851f0a3c1805003a00638fa98dc11b242d4c461728c76a61b247c4978e3f12e14a7694e8110892748b423d82a109250c56916847b06294be6150848e868f037406f8026817b02f41a34deb8ae237aa005c0a900154bce07d931a9ae7159c6b952d9877e4bca71dc3ed1c7543f62e190fc99870aa466145fd87ce17f24f5c0b713d541c61179070a4ef03e493b42fb854a0bea969c4311c79493605992d89df30e5c77c513585ba49320fbc2dd03ed34062cd8d009d7709b489a44239d363aea057c0af0d950e7e1cf8422a54710c42358112a017010c80540bb845a02ea950c0e101ca01145ee5273837a06ec1408215212d3d56082930c86ef)) (q (ReplayFast.packedGroup 6 0x20406e8bd5027d07fe0b08a23210a24720b0c925257628ea006c2dd056a0032099c2dd001a04cc0b082b481a7157406941cf8d6a147c512413385ba057c16d86c908fe01440b3809d0266285a0afc2db0d9216a42468835142d014600682dd0b5212040af82b4801b16a4006848109224964672400d80a216042d685a3039e10c49698bf90102315409f92071cba4cb400641cf80a2039416d86c9209a05646ad81cf03fe00d4003811d1add07fe2d484950172015209ec5810279073e2d685a30b5e0aea028c58105b60b742d685a3197208640e781ff0abe09bc92c8455047e11fc028809c847f042401b80e6843316a40b080b9092907fe5f791fd04720c120e7c58108624b4c5fc808101ba04fc78488da827f34740e79206800707fc2d485a30b5a0b7416d86c9000604fc5fc80d513ee09945398207996a28da101d2191cb907fe16e86c91259073e19e92b6830747cc805413f81020d3c5fc80d525a610c42bc87db1fe64cf446383a1067a114c90c8473090213cc26f84d70b9642fc8f98261051e0384674810304ea125400e818b081e105c11f8241202e09e449c8905126234f449a410d8af21f6c7f98205074a01f426f92c9055902f65ea819f0995021e16d86c9142d000e36482dd14b9000636482db05ba16a42d7810d19720004246849508fe05840018087030602f44fa813381264b4c5fc8081256e040c19e8132817b16bc16e82db0d92043465c80010b52123424a847f02c2000c043818308e6413407a80bd027e29d476381cf040e0eec76f851718ee0b842c086c90b5a168c0ff8203047e0a446ab42079dbe145c63b82e105ba16bc1ee81ff040608fc0db9348839f1b2416e8a548307264404e8c45223d021e0868cb9000216a4246847f092a05540018ce9010e0b7416d86c9209a02f457e91fb15fd04fe0868cb90b520004246849508fe058400182dd05b61b248268581027e014409ec4550bfe08e42a8405180a200641c3805880a30b6c16e813d0072014401a9219036e0a648389340827f16040b08305013a17fc14c806d003e11549979202817b05849698bf901024adc081833d027a0c1404e829900da49e49014087821a000c2d48ce90b02000424a8161091a11fc65c82db05ba021c06a8103017a4b4c04092b7067a04f4182809d053a1cb43bc915d0ef904f60498133a40e16ca05ec2dd05b6040c05e9071060a2f8411c91fd04de4c647a88208817b040c2d685a324720a648ff927101ce4c647a8801301760822043c6c905b601c65fc8a16800704342d48001092a0b6c36482dd03c6000c0838ff2800716a4180849502aa12342398003010e25fc48b8fd513fe098c2b7807118ed021e4c38bc9124a291413190490ade1d5c06a80bc80070554001808705c641249328b38810f000c04389d8817b2fe49854087a622275a001c003134a268c482856b18ee0994038c75701aa2fe48fb40038006040c5fc8a751866299a001cf4905d229d2000c2db0d92043465c904d0002398c16d86c9021a32e48268003040601c40828c9680e3041c086400385b61b240868cb9209a00040018ddd0502397c731808700e203d408381051c92359c05380c3170d021e10d82191cd20a4c72b407185b61b240868cb9209a00042d48107020a1244724921b1ace049c7348cf324d603140c14003821a0b6c3648cb9209a000473182dd0b5239340838003020a00d464b4001800204342d4807101ea1b2422b83fb1fe2021c10183a7119a14846fd40879e823cec0e78e0c800304342d4807102be12445b3810b026603d436482db05ba04f422b80bd07f63fc47c58e2d0fe604fc3008f190bee17e42e7869306020a041828239047a3bf400080871f1e05dc2918478817b1ba407a845707f61fcc10386c9027618042fc86930c7611d41f88f950f5602f223ac6010be219f410b8e39014635049268f031ef5081e7908dfd039f04fc310413d821a16a4038849101ea1b240f185cd24d607fc1038475027a1a6c3d981cf1e4218846fe47b39db637cc310c3ef1d3618020e7c0f502ea073c31090a10c021ba60838e148d373c6476c8e2d02ea428c30044759eea3db409f83ef08ea1a6c85086011c451736086807101ea1b242e68f75027e388c22b86011fe217e47b686930c770fbc23a45cd821a16a4038849101ea1734051863b0dd2385410d8e3907de3d72374c63b00e21b2422b8ff11ead18ee08685a900e2041c24845cd820e349a038c0710b9a349c24585a90dd11736086848b00e2173406a848b0b5218ec374c61519aa3fba2e6c0f50d921ba43008fdf0b9a041400381ff040e36940ba8d8c8b9b1ba40638049020a018c0858c9724d6081c9268dc71b1a17346e04071891604340388cac8dd304146a9407189160414038863b8216325a2d9c58120fa4c92099c10d05b616a49048bf91e1e0414731808117f204149268d270b522fe40829209091632b2086c10d17f24b4c070801b0042315436482dd0b5204cc2d9848d090202d43d945cb886235cc26b90a88b673eec41a4133810216a4098ca3d0929043616d86c9021a120482680e505ba16a4098830124160c145f0822f0502059c10a823d092a325c93581330306046c62688711d1a3adc2838eae826735ec6b38d531b6237546e380630266031c05383f1213904c6086848108fe) (ReplayFast.packedGroup 6 0x1948254621874605ec7b88fa50f8917fe79f800b1e85139634f84e5020a3a7a272c3a30d3e3aac4668eb307ce2ffc01c932102f605ac944805520ae3a641408089011a027c683903700c217dc060826f019203346f38e4b09ca04ec75c821d213917de3b281a68b97172c2e645f39b7e374c6e78dc31b66086c00545cd807226fa2e5cf4d07461e5a0c1ce61093e060a2decbb901c516ee2c386d70d72258c0f2850a8b6715b46364551807e069a16bc11305ad149601381bb037211046954521880a48146ae844109c9135e27a8f4c896310141e1400987524cbc26f8025001202340dd447980da3f4a164c14d05924c3a23ac499033212c2233cfa31f5642f222fcd35174e45aa0eacd291e1a3b4c76181d48407080c7eb40838106016222cc015009e02740db823905a609d220bc03725850fde2bc84fc874b065c8de43879b0a001a1bdc30122ca1dc2182cfe10c010bc65aa8b5885c738ec887926e8577244c0e4428f8a4a4082111c4671e1e111a103c18f208d00368a0855b17e900063648001001a2c8c10380010d920b6c2d685a30b52088c57a428b82ae3822144c4992219088e354828b19d215e42188081267a088c8fc8288851710c45fc8081267a088c62a82898742486211fc2e305e20a22111c5792509081e00680010d922c8c00086c905ba29ac00086c905b6257411f80d9144241bc31c82230c362c740cc820684d3384413f423f800216a416d86c912ba21b467486a909e628844e78b1d05c604ca111c5a91f71081e12781c88267093c89040718862111495b817125610036099807104ca003436482068363042411f8021087a032c3e2921e82e30cf490c413f88622fe495b8347067a1112099c6c900022572086c013254d040e27a8e6080fb036441640718d920b6c0008a20801b035400086c917f22bd2001c2af02110006364800300fa040c03882e3000203545fc800d02660432098c5a9091a12542398130821b003406a8bf9027e043436b90c0827f256c171813382e2191415f82690ade36d408d8c4d04ce2f247fe8cf0801b03545fc8afc8003040c001807105c609a416d8001001a01f4364813312ca09e431990151f5218fc85a865b1f3a0afc5d98b390ae6469c4c78bd918022fa41fb822301f63242099c103000601c436485a9026604fa0b8c5a90cb61bb418886eb1c7d04fe2b782e3177a161c0aa86d509223ea42398e3f12cd04ce134808784f218f437090c080e3040c36482db0b5201f400180710266021c51584310102458423982e71ce904ce5228923216217ec0aa863309223ea48ef407185b61b2406a80708207000c00682db0d9201f44c389d9020611cc48681332006275a081c5a909220554081813381aa2fe44e04103a34e243203ec00d0d9201f44ec807d00061b24081896705c6043432d90ae821b09a480a827901aa2fe457f410393fa01f63ed85790b06003400180010d920b6c16e85ad0b4616a40818473091a1244904810d08ae055407a83a508a610ec03e84f302660b9c188865b0cba19143208a170ae60b9c1348c63051618042fc868d08bd04ce50b92170cb64054485904703322712081c2db001a0b741808ff30fb615e42c18003000216b42d185a9026610c45fc80812412115406a8f0f069e0e848fc848108fe2eac26f84dd099a13cc0658275055a42fc952801d02e2062c07a810308be125434a924d082e173c10482150482376c0d8813f05ca22bc481898d0433126c65e413f9d0a394c08e8d108267000c8f682db001a000c3648133142e243483790150cb6057a099c98510f22432098c155179100362d481330102482495b833d08fe11640988133256e020419e8bf901ba4b4c21882db0d9232e4826800d05ba16b42d18ebb004e01b40498305119a16a424a810305320dec65b4133826216a4674800d00061b24099813f08e6057c32c8fa91c7e2bf209fc00d000604cc17281310b5233a4364849102aa04fc57e41ff860a490209fc31117be4312099c6c915fd02f605e84c28263003400186c9026604c409f8afe839f21ac06c895a827f1b24001800d026604c409f92cb039e11cc17285bb0de6198c0949216839f0b742d481ce827f003400182dd0d9204cc09885a9027e11cc0e7c4911336052492c9314827f04fc0e7880a827f400c9a78868826316042d4843117f2020406a845308e604fc0ff91a702aa04c20ffc80d039f0b940ab896524c616ea09fc96717f20354837863d0dc22ce465a8586826716b42d185a9027e4b4c5fc813302c3006c070413f8d922bfc364885f000616a42d185ad05ba0434239800d00a20b9409f815f849e2fa209fc6591f5216f428d893480a3093c65f400d8d920b6c2d685a30b52003467480510266285a086c48d021a1242099cce90fb6160421892d317f20204229933d18aa0e8423f920709b90436340925908ae266c0a4810c80a3000c16d85ad0b4616bc009801b0112024404980950e5a1bdc0708ee301b2055c2f987f10eea14ac6bf400d8d920b6c3b486c905b628a416d805102be16a4099849508fe11cc2d685a3001a2fe45ad80b9013a058409f855d1cba127c6dd413f85b61b242d4849502c216bc09f8b8482c3058474e8a1a827f02e42c0876b15164a4426183a70366058427781ce801b003406a86c905b6168c0ff8a1725a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd6c30983a7198608ec94880bd1242034c7eb80c1265203bc2f8867d02823ae47bc8f45061a0bca0a0c3830a623acc7c48f731e3e029c1f8814087073c1c79f8f3d1e6a141c2f1435b8b02115472e85570abe0a5a1aac17b02763dc401c81bb011a015490e8085054a08ec004813c86933e842244297a32a490a09dc17b0072416c0c140c7818e0464042817b02763dc490e8297020a08ea14bc0c7023204ec7b88cc302f6481490e8efb010a063c0d5823b12420a94948855b089238dc14b8de71c4a0c34707429794c60a5c28c8a88852f15b4660423ba4724a4209dc183018f046409d8f71007205ec11d81a709f212ac0dd82150502481490e8c951df600241d880f5010a0e540c781ab0692055408482a5018e0d541798e2106b60a5a179c0a7026e056c0e3860f0c2e187419890150dc2193c1799047218a24da1adc0a70cda18340ad8531026e389a063ce0b018e381c7018d4d1bf2381479c80a9026e00c403283350bc210ba1aac30d1c4214c47134349827605ec9028efb07620d244908de51bc214c46f443499c2638042988e18852f353c70e8e1b00620cd41aa423b82f604ec0dd8f7102320024082813c827700e409d420d8b3615840d2c441087e009a0c1c08502f6054e01c81a7093e4a4209dc17b20b5046601c8055011a40dc042817b0232136c2709290823304ec004811882774a2401c8055011a40dc0bd84d7034d046601c8055011a40dc042817b09c64a42042c3af0109031e024804d1c0d021601c817b034e0214063811900d601a46aa8ddf0242338208cc119047640f40bd80c700724c843b2920509c22f148ff411980724c840bd8119034a06ec90e809301364acc0d384bb240104660bd8f71074600e40d384bb0a5103ae1f28b2e818f02141d188cd072a05ec06380eb251617d40dc9289207e3dc411d80f502323aac4908f5282331334024815307ce04ec1c18c4f0306369c6d981191b7d060e96b8ea512423d2a0a9cdcf1ee63e4c96b83f5185d03ae04283a3119a0e5401c932102f60a040758dcf1f223e0464f80f925ce069c2fc835b09820d9433c926f1f1201bc68f918d0a423d347ed81ba81d70a041d1839502f600e40758efb192a06ec90e92050126023404d805501ea069c1ad83650eca0f0c06081531f0e3cdc78a8f6907d602ac0a0c1412609054e07783e7009217e4850867924de3c6c79e8f6f023302ac33b40eb872a13340758119027717e433c92e2823306942708281018e021401c932102f61b4c09d86e301ea069c9738ba3023235a209dcd7d1d6a030c07c80ee81d7069427081b7099a0a04063808507460e5401c932102f632347558f831b8602d449080f9034e0d6c260836501d60464736818302762e342fc86791efa0f940a9418380de10141e0918d0a49054e0618f8301f2054c7c2840b1b9a052c4c88349014a34ca0a9c0f9084504661ad806b0eca03448fa40eb86ca0d6c07c8c8d0afe01b4258918d0eca47d47be829d01a20f9425c8e6d1c6a108c7c240c7810a0e8c466839501d6083414080c7192a133408c81530bf219e40c181271a6607ec6024183899a4b8a08ccdd31b860f9c61792f2818f0e5446683a301d608340aa80850306031c0b581190211031e5ca8395119a0e8c075820d030640dc0d2857f099a0a04054813502aa021401c85cd06b613041b2829700aa03d4084904f0be6030c0a985f90cf20d2406384050b360f021a4d2e31e2a3da47be83e526090a5e0568053041e16a416e8591056a34a4113c1271b6d06962bf8085074600e47a685cb09d6069428a855b094a0d220c1c395119a0e8c075820d050202a409a8155010a00e4046809b042a08ec11c822d00aa4acc2ff85f301ea031c0c180c31f1a3e0c7918f7707da4c12106c0a9026a01240bd928b0bea06e481f8f71042a08ec26685ff03063e0c7918f771f2e0f9c032905f16b9060e05481350092002c78a8f691f0e019418683eb20c639ca075c135010a0e8c466817b1b9e3e0407b80c301d64a2c2fa81b91e3e3cfc10a823b00ca029c62883f51f2503ae466839507463e040428dcf1d7e17e433c926f1f12327c0aa8039018e415c0938d3e818f05ec68f826f2642069c08484bb06ca0a5c2b08441078d021646684e50c4218ec042801b0046033407580c7030604147ad4183993e0334137817b007201540468641206d03ae01c932102f603d407d80551ebe329c046869d0d6640dc14b85130305031e04280c909ca18ec31083a3072a05ec01c80c71cda047469980ad19960d940d340c7818204d414080eb0bf219e405480c902f60f9c1138c951aea49ca042c17b24fe18ec310828109ca0e8c466839500721a0402a80f50bee01ac0499037099a02147c08f8907da1a4a042c08500be01ac01c805501ea083431d8621050213941d180a9018e3d4a042c093206e1334034806b0072015407a863b0c420a0427283a3072a02143468693870619d47ef92f3171a39e2346cd33023a39b2063c13507ce002c84b80c71cf117fe2ff8f368d0300e40bd868c8c7718ec340468d811217da340ce0f1732385a320cd2b034d18ee31d8e25209e385a31dc4e5061a086c09b80a70c420e8c4668039264205ec5e28e311c520f9c0268e170c761a741069037052e0a4424f808923e6015a31dc039011a08cc02a8dff01ea) (ReplayFast.packedGroup 6 0x143423984408c43131c61046138a2a0e12307c49f0afa10c4969808106c20502306ced51cd5173624f85cc8783159c1e045ff8ad616e22fbc2e70fcd17d621c91d08be7116c43145e386be4bd20ddcc95037514a61b085288b9b0db497a443f863a43a421f44519f4211422e5d0f508e64a6a196c32d0922179c24a4551863a11f41e144bb89760a5a116c08d0d9506ee0dd822d041514a624f837305fd149648f82e5125d14862d4915e8a3b160481244eba40e3472265ccc92496132a274c4a1040510be610842f17b9139e0c5820a89cb325481b820a89c73c4c20184c689c3042401b90cc89af30a494b8f12898f10cc96044c18116023c24344b184d60bd462f8c38894b159c2cd84330ac10bfe2b38fa123e90bf617e82ff0139121623a8447088a0d741a34475886a3e841a3836f08951166253855b094a11461a38446888704a4837444187662f4a21fc47b0f8110be1ac83468853411c61f8be8884710ec8e8412b825607d220bd015082344a45fc42bf8bf6249a085c2e91f5242d48048473057e042c789412382462902202c5c30f750fd628d82d68303083c0c0855087e33e647d843e38d4a1a5c8da43c1886247421c1ce412541059e047809902cd02c6058820a86b7141465243558ea611d21a9c19b220a3f321a1c15706250ce60c78ca0866b0ecc18e42f38a2a434a16bc5d524b614d2169c50309890a767e6919b098d096e19a83508477098c06a8a36847309ac17a82a2846706bc77f421d81b228da0eac4f90fb5070628c84c6810f098c04341b78a3214ca0dac433142506161788f78830715742a985590abe13bc6ac91c882f714441b68eac82bb13e41b385910b4e1eba0a4d1a50cae14d20a1c51d082214ca0a0c5650b3a455c84041178ace47cc221900a81cf00dc02c40bd97ce4b7a051c0a3024204746bc40a3800e046c6814083810606dc05180b71f86096c02c8013006e045c1c8825302ba0422051c083036e0a047f7811709ce002405e80e7016a1a7c0a48059002602741f183fb080e028a09ec5a50919028e7b18f2f1a5236dc70b80a31ec2087403080c302864272073c4e7017a2de404181b5022e138c2748009027a319c073413d822e0422051c0a31a4a02ac68d40a38146029479640bd817a139c27484e3022e020c0da839117de04f42a580e70211046669481271d3d039e01b84170112016205ec083036e045c05a805900260e4463c92408107045c273800913d6020c05e832902c62da40bd40bd822e27ac08c84e7027a138c11c81b9002e00840c280591ae602d40738108810727ac7f78009010a4a2c05e811702e608240a08083006e3cbc225824f117905ee7ad8f630a623cba0a0c009010a02f408b81192626139c4f5813d1fde4a2c10484e9002e407c02c843901723fc41ed81d4827b2de491041198136023c6e2411789ce02f40048105020e3fbc09e8017002a013c84681170abe050494581b9012e026c2258439089a0b5c8168119055e1f6c57a4119823210a42e184908283041415282a902823fbc04280bd001245f47e1820902e6112c8354141828200045b94141822e04f400b82a5211a041c08280bd02822dcc2d38fef0305050680385490abe0b441d6849108962dcc9118ac4822f04f400a80170012045c0bd8141173a4a2c1488b8e82f713a42d785a90b4616445c7829104ea34dc1574141822e04f400b908d020e13a400481410b42169c5c78591052227ac5d44141822e04f400b8013028210047f88a1508a22e3c242932908b105067f78117027a005c8468015020a13a405e80e3171e114c14881b9012e11240a082d3022611ec1ef8ac482830a4413a4117827a005c846804f002a004c7f78107020a02f400485ad0a9605ec0e082cf022e05020e0cfef25160a945b985ad0b56060e0428fc3042505ee2a585ad0b5605ec1198183252a11ac68b8fd88307100419c927082f70b3c94a90e9266211ec7e783e0827b041400480590112023c09e8021087a020c846920724422e3c0a9d317174104f605e810500b2112c05c8009016e022c0448fef020e13a40138185027a114c0a9859b08f62e3c2d583e11589054e2738ff102a62e3c089814082a72de4071414196c62e8209ec44b09ce10e42268a130233123c58481190277146c58241199bae4ab46a240bd8012021401d83a3067a02f402c805b011e041408c8392817b0e8c01d833d0012021405e813b1f3648641c987470dce025404d8099038200840c2895525463c045af8cb71ec23d2c7b18ec30b6a290a09dc13b074602f44f5803b001202146cc833d01de13a427392d10862046406e813d203e009c68f806d00d208240b98ec30e4104f65bc92b282770e8c925411997f203be1bc83750a22398205ec03b0746016419e83a30b0200ec9688089011e481c1c9829d036a138c05e4085807205ec990808500b2020c044808d011e40dc2bf80ef0012138c0a9833d240e0d0c14b8c2b264903be0bd8039010a020c02c808926420d6a069c33507ae4b6c1a940bd98560a5a042c085007205ec82d817b023202147b880bd020a002409e81ba810b02f408c8105010a05ec0c18f71243a08ea063cfe125e5030616d82ce817b0d540bd813b240a32547b880390376023402a81a701ea08540498281243a3bec06380852642063c0d581a10a26)) (q (ReplayFast.packedGroup 6 0x44f42b785870dba1aac291856f0b0e1b547d486dd0baa1e143c18a691492146c8c187e70286258c29982ed05d602ac5b04523a16e148a263c69d0a2a00042b785870dba10dc2638a608d3b1f0434e856f0b0e1b547d486d7202a2fe406a85fb231625323e0ca5317f203542b78e6f12511dd68c58a1e8e6b16bc92b463b8b06140a2fbcfef0712084a22fc1cb08bd09c616d8ec504e20d1a291d1a514c511d6677901d08ea4502263c3f514d10b5616d827184e2075c7f582d504b90a2e2888e591cb5087621992131e25035e14580d7043a209c22d89b1139202043209307069e279c69c89e0843b035c10e852310cd087606b821d14ca055c5de82e716310876145845b01ae15bc10e85870dc2198c2fb84c7158117de040834f0ade161c37086630c824c1c3ba8d39098e2d4210ec0d7149e19040408a87260e0d3c10e452381ae08ee2b78431088e08ec49a421d9a722a0a06bc0d70a46208c06b8523043a44f4410421d81ae148c412843117f2111410e88028a47035c145845b0bee265c4e189a9138211ec21c89cd2206148c4e345f78516116c06b85f7227a4c1c4d345f78516116c06b8081069e17dc4d792af136517de040834f077219044f48c6f1375148e86286d70d72148c87a8fad07660c74873441198de41542b58914857f30845ee821d81aa0d3c82a40d78ade0afc10e80d70821087615f821d08230afc208856f117a161c36b9015228e24aa15fc2bf0bee10c489e8859260e11148d4885a8bef0afc2b785870dae1a9c80a843117f2111406a834f0bf61f0215fc56f0516116c2fb82bf0b0e1b5c36a90151f522fe406a85fb260e1cd215fc5f70516116c2b78bf9260e03542c386d7202a0afa2fbc56f086e161c36a8fa90dae4054353828b08b602045fc834f01aa30dc2fd894112ee190485e852312e510de2b785870dae4054353808117f20d3c06a8c370bf624c2208c411086e21142b780d78b0e1b547d485f6802315bc2c386d7202a17ec3ac802f0daa18fc131828d0d72126c5cb8c6f03261b4406b8010886f15bc2c386d70d4e1de44048081227a1fc2208c411086e08762b785870dc2198c10e81570eba256a10ec56f043910de2b7821d12551046208828b08b610dc0409307227a18ea21bc56f0b0e1b5c80a86a701022fe41a780d5186e17ec4a08437129510462b78411043a2542208c28b0ade161c36b90150822183a10ec263043917de2fb886a8fe30d3c3e0cc3710211de62b78417882e161a39ad18b1285104622d9307082224fa307c56f0b0e1b5c80a86a708622fe422280d5069e17ec61b896885170a2c30788271342162c36f85d702ae0c9c49a470b83ae1842371c4111269183e14589350c1e15bc2c286e10cc60a2c306824f23ba2c6234dc2b31615183e145856f0b0a1b5c80a860f126a17ec87b8a6501aa063c7548a5a8c1f15bc2c286d7202a2a0c49a82b3833243da145c28b0566207412791db10510c9e06c80fe85670c9c145858305661cd434d86e30e162294385860f0ef11c2e2c586dd0c361f02307c5830e16183a3e0c249032a072239ac905113e06542c586dd0c36472a34dc69b0b161b5c36e86a70c36244465088a90492072234dc9050d362672193c3270fe2162a193c28b120a036434d899d0a2644dc1938997031e25fc16d899512ae1cd2371c915049e476a34dc49b033237da233cfcd025217ea145c69b05161b8c233856f0b0a1b8433186d7202a093c18981290bf620623b2c1291c111b8e42286e3100d1a6e3f987c10ade161436b90150eca1a6a3e0c28b0ade161436e86ab0dae40543e0856f0b0a1b5c80a8d3112551f068d287c124d21eba3e0cd3112651eee24f8d728f670d845e5469b911645cc49c4417882e1b5a307d3070c1e140c7af428b8f761a6c431856f0b0a1b84331828b14c11a6e3dd856f0b0a1b547d4869b0fe615bc2c286dd0d561ecc8d28a808f7715bc2c286d70d4e32843dd87c10332202a3e0c7c10fe715bc2c287f18dc2198c14547c18f7615bc2c286d70d4e32840cc892a8f7715bc8d085848f67160c159864123c508ae108822b04251ebe66b8bf88ecb451c3b247ab8332065c4454735933e34d428c845f0dba072c2ea873504151e5e040834f186e26ec4e883b923511df60409307227a46a44db4779915a227464047759102131c5ab45258a4a25c23b4ca61117a43ec49547658bf603643fb47579216271495f88a4805300a44c846e5883611142d486e506961232371ce2f1cd61b8c0c780d51d52210a3a9c1291f991cb63cf92f089d3127c274422181520882390c4a117c5178e27a917a885f1cdc21744a18942178a37bc435239d0b3616582cc8dd7022489846e98b3a4202373c579217d1b8e2b78ba4814f029c97f40f3827203ca369cd6325d908861f3913882f308840bc46c9a5ee4bba308d16722d9138e036801b0122024c39b8610898f055c3ae40e9898e0f0c04c80e909c51ace86283f50db9135e04c84d68beb166c68485f48d3b26d45658a5323d22b3a34dc87b1096462c43f469385d21f9a233c51b08cd1a362d385a904151a0678484a48cef2f743cf843308fa18841ac83c28cdb170c63a4657887211ec881464f8b86058c66a443786c6145481187e50f3e10d421b933f21ad060e2a581828c8315f41c68df08c7746a45484441a2b6) (ReplayFast.packedGroup 6 0x1fc45485e306d6312402a407f854a058c0d8404180fe160c020851304aa438c86740bf88620d8428e40bb8c4230845ee833f01d1010605d804100fe10945cf818909d244ba05dc07f0b86109465880bf2202123424a80bb06360c8c14c407f808210942c1807f0a260b7410582130a9e39840368905093e262c81583610d9649340ef407f80fe1ebc02040af888e38f4868407f884a010417d807f0b0602bc0c4d2b705ea43a431040af85f60a942ce826b21e60b4c0da8d2a80832b14212804100fe10fc1a4407f8b860a940b184e10929010603f8903008101fe02082411596476c5674041884a249424f856500fe144c16e820b04262e143b786cb008202bc926818906c2077e903857f094a4a6426092b0831345dc1ba822d0682312a03fc07f0b061f2412588d482cb2314614407f80fe170c0b2873502c605ce270866c80ff109449284b102ca077c0c48081084a127c0d485a100fe12f429481730e6e234a0efc2a5093e492c2644165958a10940ef85c3092616bc20281650665077e5628425054a2494925917d03be10942e182a5109212520efc425054a05920d4c26d223906260d48b7303be062496444938b861094492849f096213247fc84931585153e28982dd0416245c48a854f0a064ae2492c42500e222a217ac4310b022e22169c2d905ea44cc621854f05a5245e28190cf245e08b248acc3903ae144c16c82f504d606ec1514405854a1012249d22d253a124a468c51b12e1109621289b5084a004448a856f04c6161c36b9015122e170c56191510b36326c46849238b86160c914851b1237058c1589044922f10945624915884a2512482c0af199a495a212c42513722414212856f0b0e1b5c80a85fb01aa30845684913848214da482c4251291240e05b805d21c6016406f844a884b4c1c21248db8a26084a212c01111b619b487e83fd0172109246dd3070022170c46d82dd1706155c925844491b700442e188db017e12540b2c16500b9236e00885c30b060ac439ad24b00ba335c05a87350665231662a80e88dd315f437441b3832a1d62058cc95036602c20f0c4fb199602340f0422da26a08b40f048c3992a461a457c5c313f515462e1855091532b2456782b91595227682b884907b5220603680690112024c697416ba0ae05ac107487f849e21fa1f1c3e3194121fe12588c490f7035401f4879a182445c8d2403f983e00fa438c24b12c5135e26b9293252921b66758d5f000d21ae6668bd1092911c66688452869b435c01e847100f20f64047834c90cf0e1c6c1485b892e2f5a425c3af088906de0db90311ed5211624c84d2908711c41ec483b8a661a76207869c83b7470c535414d812e076c167814d1fd520a61f090dd07bd209e008852713de061226bc3c721de135c7f348218136435240ec62f03dd205640a851b162114b6046808f0a5920568308b188fef146c58d44fb9926082a0c2c4fb03091fce23d8b488fe316fc2ca47c995be2b848ed8ae28f833b441044205840a11520e9c59b0b42038c95981d283070e3c0c147979fe211523c2c33d1fc9108e7828423004d1df60118378821304246bb43c58142412a0e9c3e1078902fe05f81d28eeb146c3e4475d8a220e123abc0b900b91b9604d90ac8dc7185c0e444eb8b022c521a4c85f08b62a7a059cbd509d500fe7548cef06da144483c90d7007e0d2480e8079011e02cc1e4842a8d3b1a9c35c8c3723224782095cfcd04920654095469b86c61b92271c433043a0cfc23740d784d64b64903401189c6004406b89c9227a26f2307d225263641ba271c01101ae278489f89ed126a431436b86a7139227546108bdd01aa0d3c6168a36898f125c85940d78022035c4cb89cd0823146c15f40d7802210443be80d68823035c008841113ca431436b86a70f2e2712208c0110822131c3ab851500021acc4e644c7802226d4208cbf9010203541a78410857f093c8a740d7857e035c00889c306da2f744e7431199de3aa45fa80dd01be2f5215fc011057e271495d890e857f276c48782bf139d035e4dc80118476035c008856f126a161c1318a370dae1b8406a90150cc643dc0c783111d52131c3a988e2898f004449a82630ade161c36b901501ae4544461446780da01a469640d7862200442b780d7126a098c11d8475098e119c51b44c781ae0044188823b08ea299211dc011126a15bc2c386d7202a08ec34d44678ade161c370866302521d7458c431180222b2c2b785870dae405400886e285d73fbc109411f9d520db480e819f06910046175811f00221a7489e856f0b0e1b8433186d51f521b5c80a918b11ce119c4ad40118d3a0bac263860f0ade161c36a8fa9231600444ad411f8d3a047c89e82eb0ade161c37086630daa3ea436b90152316256c3b285fa823f138c34e82eb098e15bc2c386e10cc61b547d486d70c8a183c3ba8b7f023e0c42307c56f0b0e1b5c80a84310772111c04080d5069e46a42fd8c6f12bd138e34e8515000215bc17585870dba035c26384e30022254c1fa895a802315bc2c386e10cc61b5c80a85fb025200443ae8b0e89c7000421883b9088e38f404084e306ba46a48b2827086230c443ae930a898f183c4a88011160110de00c83c885d71a7426382eb086d1da61dc8523a352020221bc56f086e161c36b90150ed1131e34e84c705d7))) (q (q (ReplayFast.packedGroup 6 0x1f5c19585d8847b021428b859b097e144c1ec8ff10aaa15342ab83028133168c1008513013201d43b5823d065e13c404285d98ab215342ce8fef054642dc27c80110a4e27bc63d44f1810a13c211ec4bf07b2080411e8b7909e2176211ec23d238113c62cd84bf07b23fc42aa854d0aae145c181c4f11fde212c40a40998a2612fc2cd80990606008c1e4876b07b10c0e28984bf248e216c3b584bf07b20d141814381870217ba1f0c76b07c1109616682db1b4610948b4490595d62d1459887691625240e27e8f6290cf159426485a10ac10e1e1c3886691af005c95448d5823a34a2462caeb1bc62bca2cac595255623e22cac19925c1074e00c81838b3a3fbc02c808f0172410c0e9401f803e060c211428b831e0a2a290c595202214822c9c5770b252306218857901020d8481248ad89e61f6a455c24b035e2dec8a340c184d60302329c24b0ca522a60cc91710c5a3ffc34891510a7a1d22452c24f1721194e0ca81ef0ca6483a447c24f0496230202bc05725192226331863d0c96183a443d23d124d216e0cf819d004d213e156857b05691eae3d58931032a2302260c45508ae10e42604843875e492a41dc4f325711c56470819512a501be034806f07b9113622684dc86e71c54232414188620d841b9814086ab0d54715481d8602038a3f9c5c30ce5073640081cd10791fc63f88e071c1633742e88e048fe303ec74a8cf71d1e174474847c9813643e23d9c05d109202d4947479fa5163e9c104477d802a1df211ac51f053905360a68113046912a613784a88eeb0db472d41b19d5206c239cd2cd10011cd677483f31de11c860e7851f10c9164e27985928353075c0d440a38146391c0518cdf1ac91c164368c97073233b237bc44506c20d1a368d22f004e067c390469d8a26005c0cf807722691a4e289819f06e6433a33bc55b20563e821edcfef07b5135e2c084d68ccb1ecc22845e384de41b22c2c57b0fe1153e5868b2b0f3e2b9a0dbc5850dba17540db44fb8866153a038c4fb00e116ee1b6828a8a9f166c2b391252295011e26184c5008e0a5a294c35f06e2481a1c5c4fd1d99058e12c85051d9901fe03f81630cd907fe8d9809501260244037806b19d2167c2d4838b25fa07fa28ec199032e223227dc4311d7604fa274c199032e224a1c3c007070e07ac6d044e1832e06643fa44d784de0a7a25ecc550ded0cce2d385af0665129e28d91e70b71124e0c584fa87bf210c1ef425ba5b6096a21ac0b907c110be1dc8070884b157c71e44178a3620ea1bcc013003e0de492343838a361f9c3ba869d0dd90bee805802520d108b60d18102836b4b6423d90590fe5042e008810b036a08b42b789de845b06d4212810b082e0bec24d8c6f069e161c36b90150a7e1b4413189de836b08b42128567082e042c2e183830a2a0b7491188af12ce28ac65a81b487070e0c17dc42505f6105e0858425126a27b489f8416884b4aec212438382160e0c8df8758884b042c4ad4383a57e22b2085d0c506ea042c16e86dd045a14541fa4375a57624d21b5c6650bdd042e86286d51f521b742ea86d70d721a9c2b5810b056e0dac1ba849b1942146c74e91930fce473429980ab028a05d41f48625213e1c121bac36b218a1b5c80a8935056622aa085d0c50daa3ea436b856b06d6042c24d8c6f069e0dd434988a524be221a1bad0c50dae1a9c84f8888821722dc47688ab0216238a1b5d0c50dae1a9c89d8935093632842b5851b0b750cfe0558fc4845b0cfc484856f03c2063c638834f045a251219fc1e1031e18d20f0c33f00822b740f08041067e0dac1ba84eb15a50dd65fc80d5067e010404389ba86d7010419f894a8457021c4ed403d807a08aa1a4c08110b634721a0c56708663aec217433f867e4aec4a6433f83be4aec2b58947126a31bc196c34f17b90c6e0cb81f2836b161c637849b036905ce28f83fe82c72334040407f82c601fc0b942d3888e38f4222929301c106a625381a8859b10d48e942c5909e057214cc59b1fe241cc0718407043e167c24a85a30b3a08bc9198317065a004c9434255858a0b320ddc383184106d636b86d5069e497a081c10325760b4a081c1b503760b4c02085c3067e040c18d825525762b4a12ac4330cee231426b816482070b4c081804104aa4aec86286d51f521b5c35c82dd15ca248c61c829915a5095616992bb04a90cfe2e190c50dba175408182dd02c643f43368473081e39d41708913065d0c6e95d8ac685a70b4c4a642fb9fea44b2169c10305a6252486286d70d721a9c16e85c3128a24d461b834f12460bec914894702c6059217dc9351872072c68c42d38082252a14cc1cb0881040e14c92bb129a0a64169829905f6040c86286d70d4e1ce41a7822c85f70a644a2913b20810b4e89d810285330104574804111ae095486286d7202a252c56981951f7d09560208ac6845b2f744a341e180822b1c0efd2bb128906ee0dd92bb129106ee0208adc836b01045744103a576223a020c1b10082127c5c2851302064ae400085f681d315942cd873708662f7475d8528808306c402080e9093e1094958912f017611cc5fc80d5141629544698947049a400c8378af10c72065440e40b1816206ea01ec03d03c106c607493071249062608784e281d31094562843f158501060209307158a01049838041084a) (ReplayFast.packedGroup 6 0x14541be80a51dce00ac0b78c25184e115c23d8481000209742448e51005a3bb212bc37d0056095c776845708f61204245825d05ae3a0a08ec11d1dd602947738eef04b70e64171411d8076332c68782571dda0df40158df504b61cd42458e83023a4b14728425b9dde0294773839902de0a5433a8fdf0cd218042308e5103c203247a842579dde02942e88ee6814b02944668eec814b095c7748eef07360f9c015816f08ba1a3c33d866f0d1249bc775845708f6100c6b68d0f014a105212bc0450076437a121c03b21c60e8477942179dda3bcc1fd84dc81db0f441798414814f181c121815a801f19bc84a837f001e03b2016c3050bf900ae09d802b0076039a015c02b1de6029c77483b9072a3bb401d8ccb1a1e00b41d78ee6805b17f4016825a814f0e84040402b810200ac01d80a707f2109a053c0a7072a00ac01d839f1dd23bbc77582171de20ff42134217867605bc68640a7884200ae01d802b1dd20fec8aa402b81020f2c77583ed07aa344c6878257009a00ec7798ef71d0637d409a80a102de00ec06e8b6d07123af4770802b1d4e07ac2ef85db081a428405382170c023b941958edc84af02041b18fe282df0c0c741816f0d3e364a12ac0e501c20334222416f9dde03e46fa40f39a460bea067c3e10ccd00ee0b780cf1b2602d4741803b011604741f840cf816a049c741403b807603cc2af846d019e05be0568d0e819f128407980cf011604441648ee500763bc40a2809f016a3a0c0b7830d024e056c6c980f5006e16320b7c03b1de204e405c8eed07d2181c0b784770b6a312477a403b865200ec77383d901723bb405b80ad016a3b846878e831dde049c2988d931dea09542ef867b08b90956079855301723bb46128257023a078c0f38e511dba09547874329816a3a0c181c44d1ddd00ee05c8eed00760fac1f383031de900ee19480f30aa6157c044803b08aa0cf48b2920720850ca61af8ee502aa02dc1948eef016e3b84186821b026e02b468783d9089a01841e2877f00a61be2179c3e51dd503ce07983d901723bb404f808b015a02d46878e8306e23b9c0938d9305e63bac1f2836b1f8d113607d8df486e30dc477480f3011e3094613833d07461134779437181723bb405a8e831dde03cc11086870cfa02b468780b506e23a0a1f8c25d1ca10dc604581271c760dc21f0c66f0bf903ce77883e11dd202b468780f306bf02d474140f380c2013405c8eed07d20f6404f835f01e617ba1afc35f01723bb41f480b71dc2086c10b8ee51dba0fc434385dd1d4e3af40be8cfd05960b5a1afcef506be12821f0c3e1094302dc77043f187b202e4776809f08290f8605c8eed0a623bd477984d90a590f6605c8eed1dde0e741cd8ee71dd23bcc05b88c706e73b842988ef486e3364c1798eea86bf02e42988eec868714c4770432b99123942181cef3118e3ba2179c11d1ca2032476042d7823a394215ec1271b2508f65d18ba10b6108062ba82e70a3e454a0fdc24b032e0fc20eec24b032e46c209dc1dd02762c220eec1dd03f62c040858b0715ea166c5628b050402297c17988df06e6465a100cb0903ba270c85e820111be00045628b0903ba270c85e820111be14540fd8b01160a0b5c37842018de6198c58481dd099e270a0fdc201158a14442b281fb160e170469b8a1915ea166c4a882f311be2c240ee89c3160a0af43238fff228d07ee584813b158a144458481dd138608f457a8b05060625443ac90c5031e1b5c26486b90ab6127c0fd8b0286072bd45628b0903ba270c18182e914320b842b9835f06e21b2443888de860707744e18b090ae608f43f38b04847b07744e186ef0db24302100c1dd04020044583420194be07744e1895116120b9c5628511114a37640c7928d160507ee2e5928283bb0774583823d03ba2c1c10081fb160108060ee8b07158a2bd42b28d15093e2c24100824b11be40d406b8d00847b2c2458182b9160908068c98b0483f74aec4a841dd83ba1c4c0fd8b0914be080458041dd83f62c042b181dd15ea166c562823d0b1e0a9c2d88a5f0a2a2c1446f91d90a362c2211ec23d201e237c12581fb1602065c12c81a31d9108f60fd8b0115ea166c56282f314be2c24100cb050a36304c8e341fb95ea166c0ee8ac50a222c243f48a5f1a2a07ec2508201160637641708a7b12a209ac168823d021e1b4446f42018a2215ec2b1859b1d42127c294918083f7158c57a859b03ba2b1428885b116121fa452f857b09e6163c5818dd905c229ec13585211f6d07764a881fb03ba2c0c11e820085bf065412482de847b0654124823d05bf1b14366862b202a198c0fa827f024e3f3211ec1c1160908060ee8a5f05ba0b644a88a1904ca237c58191510c721abc6698b0483bb077452f82dd05b225445848a1911be080458091d5160e065469d42019432099446f91ad160907760ee81fb8002237a0eec57f03c60c2c16f81dd03c60c2c16f826b0b5a2bd424f8d0083bb254458092bb160e092480086170cb64844187834303560b8443082a91f6d02662aa90350a26026426183651fde168c02c9309011a077410740998a26026410084bf03f60f82100c5a30ab215542a685570a26219c1b285f68133155481a85a30a2602641088c470712193204cc513097e0f843b580990402155481a85a3047a02147f78699216e)) (q (ReplayFast.packedGroup 6 0xa8a08dc8dd129e06cc4e0410985f23722078c56521c903b61d288fb032a25da052c4e10149036e2d8854b059d034e07e8c1a819f121425e403185b611bc2af897b034900ae01580311209033606c890a80ff0a9403f40c7a1ae01e486d83de818b203c405869b0a462032060cd8f126902862ff80a10a160b8440281cb018102861728fac809b1464127814880770924173915280670134050803b00664afc12580c50a7212bc356861d039103167d9849b1269028601d8033009a18d40d1803b0066013488a888b112e093c0b1889b205e453c1c681ab0a2e39748f2404d8f56093c01d8033009a1eac1d290c50dc2446c0aa840f017a123c23d84e8809b31842b583a4806700ec0d18259111e028427e8505099a013401980c7018a041c73e40c58076013444787ab0626196c32e86d9218a161c29d80c50e2a308459640c5a02a0312063c88f0346096476487ab0626196c32e90150db243142c3853b018e031606a80c4818f068c0f087e5161d00ce0d182b50065031613c897680670e541d78849075200ca026c0a10a0a223c0d18259009a0ad47648715075e0202052c7ff032a2042026c0a10a0a0e5427e84cd111e068c12c83af07620ea401982af05020132019cec91e4e3cb4794803301a501360508505075e223c0d18259020a01346f6844b0e29013612c80a10a0a0ea4447810507620ebc27e84cd009a04a46d48dab1b5e031c1eb40a1911e096479782b5014204140948db2814309644478f2f056a041c74c404d911e00ec02687ab04b202842828f4281430e542c586e10cc60c4c2e981370dba175430d86d70c563d9c29a83eb0452028461180a5009648443a040a581523f12050c0a90e321c6c7e2404d911e068c12c8eca807709640d1887f0b2a058c1c5803b10fe013444c806b9e561b8a026c87f04b23b2415782b51d960a0407a8395099a302423186950b9e01344ac834112c9013680088a90c2e05dc0e2403b90fe068c2ca854f02c500d600088da806349ec7b1402f82ba1f6c09d402d811a08c4974402b805e090c01782d71dce00d40168eed1dde0e7401583db151d00ae015844a805b23346fa8eef1dce00bc1d3803b15163af40158d930186012401a8eeb066e00c40168e8300ce01ac2e385f1009901ae01a8eeb066e00ac6c9803101420d5c061802d1d0605bc0c980db00d617b2050c02b1b2600b4741866700d74254026d277023900be01a8eeb1dd200bc2f8867d1c7500be01a8eeb1dd237d4052926f072a0cec1f6802b1b26030c026806702de00ec9738eb10c024b5c1408ef11ca23b945458ebd005e01ac1db867f0b9205d45b78edc80d700ec03584b9006a0282052c02b1b26030c01a8eeb06760fb40b7803b0ce219d433e8fdf076e4b9c758860125ae0a047788e511dca01ac25c80a196de1c92016c0a501423bb405480351dd600b41f7813900ce00ac6c9816f1b9637d2052cdf5042a02840168eed015204e40b7803b014a3b8406290a10c164322062c02b1d7e364a052c02b1b26030c01680a11dda02a409c816f048e056c30590a11d61028677780cd006a3bac0508ee7005a0cdc0b78395074e343477440a18056095c6c9402d806a3bac01683ed1dd20f9477683a7019900b60158d931de2033c77a803b018a3b940508127014a4ce423c814f0059029677880cf1dea102c0628ee5026e00d477580670056364c0b7803b0bc2181c0528d0f00d2046c728814f013a08c43418ee0819f033c0528d0e819f055406780f11dce0314772822902aa00ac0848ee9009a03b49268eec81db00d47758067007602a42f5868b01da1b2a084c3a3021103c60788127809237d2078c02b1b2603c409383951fdd03c60628ee501e2028605480a11dda343c78b8ef281e300d47758067026e08a419b802b1b2600c4632866b06a103160158d931de203c477a80c5024d03c601582951de2054401d822107fa31740aa80f10bce01ac034870e81e300d47758edd0a0e3b9c7708ef30ed63af40e88627050603c214ac02b1b26088412bd24d024f049c6874221814a343c7778eed1de200ac6c982571dd20a54773822124d90a5677983af019b02940664257807601a425c8ef502a2101c04e822f0685033e0158395021103367f78d0e81970e5c1f38eb10bf219e414a4035819a343c01a80cf1de23bbc0b7803b00f60f341e88eed1dce0e7422e802b1b26032c34740cf84ae033468783d11dce0f347768eef0056364c15e80cf1dd10af612b80cd1a1e0af403b83cd068a0b2216bc3a91de50b267768ef307522bb46b88372857b0334687803b2115095e12b801922fd095e0668d0f007601ea067c0cf24d9088633586890441085e1a284011fca085c5f293450225085e1a284011fca03449948452823b28fc77840e7a4ee3f8493a40cd805604b46c940cba12a49dc6fa40a580560af2016c11b1ca100ae6fa802b005a032408e402d819a032c011802d1dd202947738eef184a309c1ca839d042d00ae01d802b072a039a015c02b023b3944777816f18221802015c0a50056333c5ee810101c900ae08e802d1dd200ac01d848f006e2dda08ec06b009200b477480a51dce00ec203814f17ca0eb404e8eeb088a085403380e502023a0c09a803700b20e9c77683e5015246e2016c02d014a0202016cdf5023a00ec12b8d0f2066) (ReplayFast.packedGroup 6 0x10e41f82a70086107441c8207201e206c0d782b309f220dc1718bc085671f6c1534207854e010c20e8839040e20dc24c80a1105620fc28f8749049e3cca103c2a7026f16fc27c8591109e1662021c0a1105e20cc4188bdd18420d3c1b680d5106e3a1c09b400d86da00fc0068043040d0a9e4178831054e44f441b42a7907a4aec05040bb8866408c05d420784aa112a09bc1370a2a069209bc4e1040e0d3c09b4207896a1ab431e827f1daa1fea09bc0810ff504ae95d80ea803f214c095881f040e007c3fc91970d8a40548a380a08257081c00f87f9232e1b3433186c50c560b5c80788410256028200fc2d7026e170416e82b3040e007c15391d50a4e31ac5c1401f803e081e28d8856803f007c1798856803f207c09b82b301420b5c37f86ed0dde405435191a510a2007c121820710590bce40f81370566144c16b82c9228a20b200fc4f3003d0ace05082d701d6427c356863d201e0acc40f4137908204dc07582f310ad04de09b8841049e0b5c27988510a3214d436286cd202a198c0508e0905f20b6c221882c85f304dc16b84f310a2210412785190a6a1b1435c87ad0766320c17080e30a26431c15d813a826f2104127813710a2146429a86c50d4e028484f80eb0a26132a09bc841026e145c17c884110ae028416b8243031e093c37f8429003e20b209bc2d70aee093c2b186ff10ae146c17d84ed21220df464782f301d6144c91782431d4204dc0c780a1067a009c8db8429175e207c416826b1b5a0b6c35b904f1e610bce28d82f285f7215c28d849f05f303ac179d1c705c7066405042d790aa1bf437d88570443431428d91930dba3eb435a821b0baa088429942c985d245d215ed06f01410aee16288c0856b063c06a8ea900810a5600680408053051c01442919ee21e7a0ffc2a903fd0a0e421889c84af159c67a4243893e20ea08fccef023d06162938184817f0d9c05f423188721542102c43b040908a614888c2803f167424f85650a2648bc09b86e9084609ac00f40718b3e01c204cc59f0131056e8239261031e125c05240cfa18a1b742ea851f1f5a42e40ad80cf2299088605583e9070108564d380eb13520db45ee89aa8367431c09d415f9efe044a075cab5152a2a843b48aac819f05141f4821b067d011e49a8047019e03ac807896e81d703ac4b481d1008e0b744a485150d6625c2075c0cf0502011c185873b0e7a06cc8ea896f02be0adc61c81cb12e2146c8c98fad0d6a43141288245028a1b5c36e82ef0d721754328850d01d614ca0afc0cf008e06cc8ea896f02be07420d9c1d10a26033c023896b0a3206cc4b782a70a4e31ac86940cf827608a44b7890f10f225ac10a8969044213d486086d51f52127c2b781d1008e0b7439f8693014a252408f8971019e146c2dc874510b60b840ae80c922d10886487822912de08544b48879044225aa114c13b008e17040e8821512d2144c16e894901320e1210ac10b12de243c4a480470b82158c0e88515027634dc040897102ba0d3c1748573094d011e4a4892f12e2011c487824f03bb444449a404792e224d428d81d10a2a24bc0ee896b0e7e08548c98535190625bc36282e10a4a158c35c859d05b609ac16781cb03ae46d48e68969092e13cc0234215849e24ba0eec1dd12de004426681dd12de395436a8fa90dae1ae44b8892f03a247ac0ae82db04d6310449a41dd827625c44978215121e3a2c37786a303ba24fc162817312d107760ee8228842b0854114c969227a252210ac9710a3e15c449781d1049e376484d85350a4a1b1416d826b126a1ae462041dd8932147c37686ef0de21a9c35185d51c863a4c1cb8532807715d428f803a83a30774114892f05b216740e8896f0b82085444a824b126a14d436286a708ca04ec4b4875d1291077611881d112de08a44978895126a05740ee89690b823ee2118c96b03a225bc114892f042a24d444a900f121e469435186c7232d08a610a8895049624d40e8896f06160964114896b093a070414e86c70d46468c87f890f05524612114c935112a08548ec896903a225bc2798221827617344a4421591a224d20e8c93512e245cc44a40cf9292009439f80cf12a1057e0ae8971218a1b8433181d102be24ba0e8c49f0e7e25244ae813b0d3a166c96c901d05fd06ce4b58971057224d2018c03100ea0ef417e41a59aee017492584348327092c0ca82bb22a105de0cc8e7e82bb0574516891f0332247c09d9127146105d60cc824f00d505be0cc824902c74004371415d827610c48a08a0c82b7147c8a740c5886611bc1e784e281832a6450088c90ca624ea052cbf50081028640480a5102e0284408913d1015029640588190af2203c2df8081069e031440880c1081e493c24a847302aa25f4409841d217e0b340ad80a50a7215cc25688030d5a403c3318e09100d056e23d8fdc814b24d4405880f018a15e440c88110182103c927847312fa204c20e90bf0b7e0292062c80b227a2022052c51b018a42942de86130149054633b9140818302041a78cdb126902862c189350142126c40c80c120360b740c786b30a2a040a050c819102e201c49a849b0216030486286d70daa1ae47d4851b0141030640b856b01821fd20a7c3ff176e390a0a4c367182a010c12a4139803a004c3b781a0826f489c26241279cca235474f411d84d6)))) (q (q (q (ReplayFast.packedGroup 6 0x20400e836707720da41ac801701c2032410e802b1655016e18e847b0d9d00ae35e81e0803b020400b8045086200d42bc845507420ab42cb401781020ee401581e1002e00d400e80bb15b1007600e83590862475c00091670c22075c2284017803a0d6421891d7000201b43858bf9077200ac0f08367069e016c00084310ace1f1403f845508a6005c1d084730b4e1aa4159407f877202ec0f0857915b101b6015835911024cda015c01d06b20d9c21891d7000200ac7fd86108057016c1b3843123ae159c45a8579077202ec022836715b2042c5694027804e459495e401d877201141d1920d00560074372807e803b0e8c906802b17f20ee40f08367008a0004077801d00da024c04a8ec501e214ac2ae803518b242ec482875f0fc246743a640ef81ba0d6421891d700b601141a3916503ae0f0407740f1860e314c99a40ef9cba48ac0c6402b88621f145fc80ef00560eac1d1920d06ce10c48eb804501e203cc37283010cda121a079c2d5034d03c606e802b06b20d9c02d84310ace1cdc1fb900a81df00ac1d18367212613f2015cbf901de1b041d1920d06b20d9c21891d700b60ee402280010ace037407985532076069c691817d0202014c30a845722fe07e4078822f041e0ccc008802a81e30114184809d090609c2077c10517f101fe8218bf30d963174104405b810215341d18df0808b4adc04083a3008a024405785e5021a04fa022c091256e016c2c0843107720204223842f06ba0414041829e807b011403f4017802e00f2057c0af260e02642cd859f08622fe42228361078e038c077923b07222fac14c821f10d641da077c431204e48ea057c08100b610c407880be814700d402d85810862159c0488ce903fe0aa414f859f203e04fa048cbf9011310c471e808100ff006c0704017802e124a02dc08125a609bc136800100b62fe4070813f0112024c03f930280b7160421892d304da09bc02d908f004d016e39b809105e9006e2c080f90036005402d401b8046006c0108347015e03ec7fc877d0146041421e826f0042303407740a3802a006c01080a301321c3207dc58101f30e8c26840af820a063c05740ef81e2487a057c26f09ae008c00a802100360d1c2c084d108e2101c93c921f071a03ba051c5650a5212ea04dc57d197502361d680ae80ab075428881a4806b170401a85770b2213dc02a804719560aac2e087b30b2101ee26f90a880ab00d42e085770b2213cc27b8cab0556403c02a80eb00f63914925805d19ae016c6648757011a005c18181b90656070c6d88da9073a36ba03dc5c10aee16442798cab055603545fc8d4680ab403c65582ab006a15dc2e0859109ee066417180550136098c0c993231c8a35dc664820903960a1c1f1851b039d015665582ab006a15dc2e0859109ee0b8c0728199249633243ab919f1b1a0c0c6b580fb003d00d601a85c10af21aa418280548097012c94f405580aa32ac15580e500f6170401a86a90af2028a02ac10919560aac072807b006a17043e886a90af2403c191814f20ae210c1d883a912421a6405a845708aa005c0a58439037a05a423f805501f2078c10483290a5e06bc6c48909033226ea07cc0e501f205641328193065206bc45141599306283c0fd88b2829f15e40a78455087232ac22b82ab0b821aa41a5828315a9042603d81090069053e2e083a90d51042665582ab01ca1704354857902120c64051d05710860ec41d48007029e33b464b886d0ba2028a084c5c105b21aa42bc810905a20ea40a7c96d08ad04262af908281f3068c44880f91b02042428f80ec8213367c29686230496364207cc1af121501ee2e080350fa232ac155900f01aa01ec22588650136351c0d7919d03f64c8c00080f9056e073c3908233178205cc4be82ed03221ac435186b90d8e14cc29a83e904820944143925d236a1454398862481f332ac155900f013605640e780cd85d208ca03dc5c1006a1f4465582ab201e0d3c76a88650136351c390814e806b32ac155807b199200d204dc0cd104500d665582ab20ae32ac1558e450b8215e42c8809b006a13fa04dccab0556026c02e805b233e023400b81d90b3a32ac1558579013617042c885631b920b1c102805d011e0e4c3d984c0813703542bc8cab0556026c9918d0b19b203e40508171040e04242af925908aa486400c805a821315e465585c10ac6167416c832102123fac10282030ac210e4509417184ca064a04dc431089611540b8845280f715e465582ab201e0bcc7cd81bd1ee206fc7d38017004a235c046809b072611545fc843900f20a441c388dc80f301e403d80010c990bce2bc8cab05560cec197833d1c8a492c6bb805d19921d5c04580b508aa10e450982f30e0a007a179c2f3038635ac6c680fb81f6352a197ccab05560cba19dccab0556492c65582ab065e0cea19ecdf101c90cee7228d7719ae33243ab8d91000e0ca40f58d80865f017402d808f263d0cae6cd8d9d073a3652194cd9b000e365c77c8d94860b02041d08df08607361c6c6839d1b150bfe8b7919683a712e419740c783a6488201fc475059a00fc1b6851101be2f7406342fda0de057217dc4bd06990156141843700a90be6125919885e71fc474b8e0d01ee36c2171c84319ae112a16bcca112690ace4828ae71c861a947d488c48053059c014420782ba) (ReplayFast.packedGroup 6 0x21ca021c05f00c6217428a92cb0086159c04a82a6808702841328031109a170c02f82dd10ba3ebc03180d51106010c43e818f259612cc224406390ba018c153859d0062213402f82dd0b86184c43440638142063c441804310fa126c13d405f8346010e0c78031109a017c02186390c6618bc85a80650aca00c442685c300c60b74289806680c7028415b888310020734161812103e5010e0c780a1008600c4031884c812b00c4690884c80bf063c05090890062213402f82dd0a261594018884d0b86019e4fd887280bf00c4426805f00cb0a9c031c59d05b21fcc42e405f900218b4441818f049607ba021d047040d00ee06a8bf9259500c6439888510d2217401882a7014200ec43e816f10020b6c2cd830b0c261da42e2403b90d244f442e403185ca028442e86371bb224040c7890510fa255c434401b8076006c0188b970d761b6434890c5186e0d3c04087b880631fbc01d801b00620c2c00890c50dae1ec4353806300ca1914160877304d602ec1a4403b803600c4185801100761fbc86286d70c5603e438f80450f6100ee00d803b0d761b6486287e30f4e44f43dc403b803600c40338065012a143c29c853d0b0e1b5c37090150cc61d3c3b282788063006c01d8587003615ac3a7801b0ad615bc3b08043003615b438e856b00be167413580310fc61eec3dc4061808a04ea02fc01b0ad61dea021c0c9003603542b58bf90f7100c63f78199006100ee021803b0dae017c030801b02161f7402f86d700c202ec98087d280c30b7400d810b0d72019c032850d0fc601842e187d880c302ec5c1405f8dae017c35c806500ce143480a87270e9e451c3b0405f8036042c36b90150c560184032875b0fba1c7c49a85fb03e603540c780411d521ec201dc0430dae00ec35c8b9706ea006a01dc6d701de017c01d86d700be24d201dc6d701de159407882d900763f243e988af0f8500ee36b862b007503c63228bb30ee5017e35c8645202a006c02f806700ca16cc04a850f0e3a14f43a78bb322a21dec393859d04d630e40eb8d2b0cee1ee2077c7dd0fc6025600d806700ca4064862404380ce019404a86d70d72010a04ac01b218a1e3a018cca1186a2e5a00dc031012a019c032801b0c521a5c021c78f0a1a1e3200dc0950062006c388803b80c2019412581f08063006c0188707003600c438b80310036018c030803b0dea055c06c812f0c061984704403b81f616fc018801b23661c24393824f0062006c07d88a50402066438e8fb90e3500c607d80430062063c0ca8729032e1ccc3a1928d0e3a00ec3a7403180620924030806503da18bc32f80430e52133c3a74043803603ec0308065049a2eec317865f0626055c02180310045010e00d80fb032a008a018c24d00c201945dd862f0cbe0c4c3168fff025209fa011c1d12366028200dc01b0f96006c3de80fb0b7e008c35f864b003603ec2b1809500c601943c482c10ece488c3cc402380361f0c03380650a19006e00d80fb0fb216fc011801b0ef603ec2b192230f4d008e00d80231842035407840238f72006e00d802300ce019428686bf0c9600c404a80ee8063019c032850d0d5e1bc435f864b0c0a03ec03180610582462c0ae875123661cac02181570061008e07d8b430fa5006e00d80230f42019c032850d0a361ae403bc6c5237500c606c812e8047006c04a8780803710e4080807701f60b6c04a805f00c601840108015004609cc08786d31a2e1dc401885e319ce006c154825480ef040407d8563244602ec16d8515218e025402f806700ca04ec1668077004e1b2423482cb1b9a404c78e810901e61c72080c0bb05b603ec28a90c721da11ac1df805f020215a42b8871d0276042603b91650d01040623590ed01f602ec16d8515218e1f4c1df80fb01760b6c28a90c700ce019482882e10d9201dc07d80bb05b614540d9407780ee1454396912506de1bac41440fb8f8e1f543da87690f4503e6030806517761e32079c51f0a321fba078c0c90e9d03be3b18bb30e5d02ee3218bce812b00d43da80f30e461fac05d80ef0fbe1594078806300ce01840328d210e961ddc16186490c5e1abc04a81f3098e143a079c0ef0fbe159407880bb05ba22bc3e340ef81e21fac05d8b970d7e192c079872301de1ddc3da859d04ad03ce5cb86bf0c6203ca078c7eb0176170c2d085af0e961ed43d186130eba1c8c07887de81e70184032831a81e301840328b9717ee3f2a077cbb30e9503265f88bb2817700d43ea409580c201947e587df06da1e8a049c583006501fe95f804680d30bf4023402d805a011489e80170a46004456c402d812a1da428a8081002e00b41bb83cb07763fc422b402d808a005c04a876917f20324049848104ba000496982cd00d20dec212847f00ea027405d86130a2a00444f78185005a1164928402d8afa2fe400b856723e601fc7f6802c8127025404083d5059a1da45fc8017008a10c42478453012649642be8167104209c441340c9808a02ec04a85150002159c1ee8489106902ee2ce881c812b2fe400b8045010244ac04a8011063a2b6204ac04500222b82049c4570f0a114a03fc045000210c42b3857d1ae609d40bf84e680570604105401d8002184c00b8b830dcd005e320801d008a00ac085808106ce005c17885270562240a015c02b17f101b685382128057)) (q (ReplayFast.packedGroup 6 0x400455e865b0d8a3f3401b8f9e820701dc08785af022222ec0cd8a4f0a3646b465082610a760994348810313e1044603b816f1196146c0884113a3d6222437941118a3a471a03bc515153a14540878a471532146c03b86a7213d043e01a80f981f2043c075810b022224d449e91a10029044607c812b021f03e40878111154a44f454c4111816e1e5489e8790821f2a7455491430025043602289ac82131d6415a808682071aec377825f1a310406173813281f32a9c5588abb0ed22a6a037c379083601ba079c0d9008d02962888957014a0c440d8836d05f503be7bf810280ab015456940e781b221ba06bcbf90be5034635c8af918822bfa064c0e7093e09ac6b0859d0aca03bc14b409980be294a04ac1450191017e04a80d114c204042b2805f14c6127c04c91ff206a1e1c52e80d70be9034649580fb2576299a04ac09514c222f4125819702c624aa04ac8bd012a299c534917314c9025602f80f914c5015e24f826b09e615fc02b923109da10245da92c880af127c891826b0b3a15942bf829316be462406885af00ae3a8202fc05f0a3e29a202fc05f14c2025453380f3021204ec080857b24f9042608082a909f21ecc09d40f3899a149c080809514ce24ac09d91b301ca061c6dc40c981920bba04aca690572299202fca6909561334079809500bd03ce2b8851f2136321204ac51f012a03cc29940958a3e025429a80f3821a1b1204ac3e9028a04042b8851f05021e0c10d80ab012a0cc417781090c7203cc42286b1021b1a9c875892a81e7070c07941098ae2147c24c86a10d5642645f6410181f6004453340fb82762d0c52e40f9915a04ea079d047125503c691f83470946130c08b84c481d3146c57d40e7833a06a205fc0992601012e1358d610d92009410640158b0e15b486280e7008a020400a88fd12f24afc05f8b4c802b039c040834f17f2035402285870a7614e486280e9002a23ec25686ad0c7a011413c889a802b03a402590c509d600544b340e981ce431407480188097039c02290c5009644f457140ef833e40d402040e7a18a04ec067c4eb15fd0326198809480972d0403f88f68037006c02540bb8036033a05bc01b0441029e00d931c813f006c5b0409d80362cba04ac01b0bd1010e0cc8499221a2fb40948042810719dc37b844680e711ec87e406796fa00d415640638b0e1b5c80a806304fe21ec02e40638b0e1b5c80a9047142d01762c386d7202a411c50540558c262bda027c15f21e50126593841d163900be125824f117d004e592827d1672004c559841d166609f459c801315662bfc1628b2d12ce00648ce89d8803309f459c8019006a29d200cc96704fa2ce40098ab300322ccc0178b2d09322bfc3a4824f221a1ab435380d50cc61b143f283130a6e2b8c01bc15518d100be13e8b390af6004c55984f9005d00660098ab304fa2ce420e8b24802b4afc5964013802a2ce40098b2d2576259a009c0151672004c2c586d7202a006401b818f21ee259a01bc019002a2ce4009858b0dae405402089671a622bfc18888748033005459c89d9003200dc0208aff03620c44044403792ce006459989d9002a2ce4009858b0dae40540c79047145600dc61c845f166d00de00a8b390026162c36e861b031e07241278a74803327644b3857f002a2ce4009858b0dba186c36b90150032063c0e49047038e28ac0d5824f047229d200cc49f002a2ce40528afe802b005400c84f30fb604ec00a801909e6173456d4019965a00d401b4015802a2cb4599839509fe00645968713006f29d40ba8966803327648ce8966802b0054592805515b500565998b25236600d44ec801914e9004e009827d1671004e009801513b232cc5968aff12ce098c5fc808101aa0d3c0bb4019809a2cda00ad1b31649004e3e6887508b62bfc59c8b25006a16fc2bc87db010229d40098b2d1f7212dc5998141049e28ac11f80bf13b1004e7f98a75055a01144b3816f11e1003e87083c28017002c0f481eb1875002e60181e7180d00167f78d290026022c04f80b9016e02d47ad8f2f0016003c027801900363a7c70b813500923d7c6948127042e3d641f280050c1241941238e72800b19f42ee83b5000a01ca007c013016a3a7c7f78d2919ae089a005c013016a3fbc7a9800b19ae0052005c01301723d6c1f380b51d3e02dc797809f01ea3d7c1cd8e17001604d400780a68033078c0f5870320f63b4a009c05921c600dc7a78db700263d8400c8f531ebe039c70b401980263d8402c803721c63fbc7a78db71ebe34a400a8e1724ee17c433e81211cca051c10b8f59066e33e200ac1191b6d004e02c803721c6006400a801300ba3fbc6db8f4f1a520464090814b1cca3d7c088811317ca30a47ac806304b63d4a031c14b080e486404e831d02da020c88582f7258e270a02fca6114d225f45314043a20e1ab201dc877006321740218031109a170c050803b00be0a9c2ce82d90fe621f403392230c26039403140679106017c153859d0062213416c87f310fa00ec05088010e72019613f86390d42119202fc0431106028415b805f10020734434888500ca18e4319862f0d5e42d473382c3120a04944ab8fcb10f9019601d82bc80bf00ec0218031109a028416e851500be0394439859b115e4c0443e806383322e2a02fc5150062213416e85c3256a) (ReplayFast.packedGroup 6 0x2c2b281a30072187c0be816b020a008c03680ad1a46248404280070a86152c25c82a30005002e00f80fd0016007c3db80d5000e02a401185650b5a158c2d58c1b194a0ec41d483af1932321c63e85950426082c0568b6520ae08dc5fd80f5177e04d406180cb194612e403084db09c9007e00385430a92420c2b3803701ca16ac01185ad00a6084c00585650ac6007a029d057006f02a42d685a50b56041411e4007804616b42d592dd05d63fbc0548037020a002c029800701a6002c2b285630b29001e0118b8b172607ac00340538ac6159c4724037801602a401185650b5a158c2b385ab199235dc10992cb01d6007a005c00b015200dc0838057027a014c3ab4057801602a401b89210046150c2d685ab0a92015c967844f0426082c20482371321014e2a1854920ba04f2005c51708e61ad401185ad0b5602a401b8921016a052c23c820b0ace239c5b2800a806f159c28b803708e603b435a81cf006e102c01185ad00a604e403780a680a700dc07680d501ee000c05482a500a6145c23986b50ace12e453480fd004631cc62b830d17f5000e02980230b5a16942b18003064a074a07bc0ed01fa008c2b2856318ae329428092dd09b6306c0e18c3081db02a42b285ad0b4a158c2d580ed01ee0414282823c81ef16ac66481a503c103b605480eb0a8616b42d285ab0a92420c11e40eb8ace04140724037806e169424840db8aca159c36d40a9a5ca106463340a78a8a4bea005c02300162dd45b581e516e101f63fb8b1680f703f411e406f8aca158c2b385ab00de07843d24061977e2fec64c8c3118e6321c5cd8285015208941f380a6804701ec03e80610046150c2a5829f062e4b2203dc0230a9201ec03e81ab00c209042b285630ace319c19182a517fa2f0c06d803b0142005436e861b038a066443140db8b5a16942d580f7173208f203ec56501b6068c01185630ace01f42ca810b0e29036e0308c19004615942a385430ac6036c2828c67056203ac129839113d613ba075c56725aa04ea06dc0230a921f1203ec5650ac6152460e87c50a09018606d806100fa1f242d585ad08ce430c117932a81b701843e480230ac60abc62d85650a8e16b42a285a50b5600444f780db251643c48f2407da186158c15785650346302c3d5891118a603b41738c5a80c3152c7a3822f1311008e2b2856309fa008a02bc5650ace2c0403f88de806f159c09d40238ace149c40a8cae803f16545c5400f81f200d400f800f01f2040c03080230b7e015c7dc80eb0c6e46ac527401f806e0184007802301f227c402b80fb2366007c03e815704d103ee030800f00ae27c408188a5130100de0808061001e008c07c8057006e43dc13f899301b246cc00f40378202018407c800f004616fc01b85630c721a845e380fb149622ec5ee8fb9069e387c075410180c2003c07c8023020246cc00f80d902ae015c13441018206003c07c8061004616fc01b8563021e03ac5e3810102de2282087c023115a03e2007c00f154601840078aaf152e30842198bdd01aa45041a780eb04322afa081c02301f22d0c0094061928603e40308907006a249c49e80f9004616fc904847323d9018649e80f9004646cc0484057806e03e40c7928d00c1008e07c800f156e04ec01b802301d63a841b68a928047011c0118a4d157a066479586c52376146c55c402380ae0a040114057821e293402b8abc80c306640754057935a0b9c023813b15562a4c2199141026603aa011c0f9201e26b2007c0f9006a003c0118013128600dc07c8563157a16fc5e38a09153a2aa42198bdd22820d3c1aa80ea8047003c528800f1286233c56082df0381003e07c8035001e015c4838023111a249c28f8dd9049e221c16d826b231e24d202bc0cd001e008c44680611231003e02b80cd00ae098c011803701f2003c458914511760b9c745828f0dda40540948278801f015c0078061806e03e416d859d218e45148028a4c801f00dc07c8563140a281c2cd85bf13f628045018cf525b210cc4f881310c4211f40074057804603e40308057006a22ea02bc02300ae01849a688b080c3015c081803701f2158c0308111130226ac089859b19ea264a088c4cd02222d0c07c411181f22a4454f8c3d021b40746778150820703e42df8061821a04ea02bc023006e03e42b1914500ae22ec4c98bc70b7e018202bc51f0ae203e46ec824f0a6a0b8436286c70d9a1a9c80a86a30cc643ac70482150af609ac09482790a7a134c0d582a2804700dc07c8057228a008c28f81e305f2465c0ca86c505fe18ac060c12d03e9015e01180570182147c07c8cc7232e092c0ca82150d8a1b1c36190150c323ea49078277242240844f8826103560b8414d40c1804601de28f82df232d008e011851f0ae203e448c8077006a249a03bc24d2491008e01b80f9228a249c02b851f03c603e4011890680af15c40d7851f232e1b1c36186a31f5213546f1837d0d0900de03b80570182043c01b892701f2145449a888d0a36008e14e81570045030601b894280ef00dc49d4057806e24d401b8907021e00dc4938943222209344468515127500de01b80eb0a22043c52380770b5e169c2d0803701d62e0c07c8511153223243c9851b049a444410a80c104d6463c54b80570b2501de01b80eb0a222a7201bc0770206233c0878a5101f2))) (q (q (ReplayFast.packedGroup 6 0x274416f89c108ea229a024c02300260b9c00c85bf006e0c3c6ed865f08e61754246840f0a6d00de12780228063008c127800d0032007c4b291b3121a07740094023801600c40118a6c8063004c001800b001a006400f8a732366266449685bf1f7229bc45588bf0a2603345e389f68047002c496800d0032007c53991b31332098c6a88a70801b008c018886f10be003442c40318046002c423801f003200c400985bf014205bc48087fd040e018c42c401f803e00dc009841115f500de00f800b14b9007e00f80190b06002c016800b005f12ac049401f8046007c4af80a1007e251c00fc01f005e043401781e1033a008c42c879b010500be005913d03c2063c01780150dae1b8480a866304fe234c3a98a54805f44f401b401f8016160c0198045003d008e07a8023001e00bc024804d077207840c78149003e257c88c8014809b2b0c024802f0046004c0078af70f5242dc05d8af88093008c0078049009a0ee44a7404d928e0126017801301b24212017c04d005e0144005802f125a036402788bf0046003c00c804d083a29bc0cd9112805f0124255802302ae013c0078019009a107400584e9005e0c4c32d86a7202a12bc5d68cc48093008c0098157009e013400780190fb613e4024823511d5013e026800b0032008c007841d0026013c496896102ae15c428f828f04ce0b84173891d121a0b6c2bd858504520472027c00b003203d4011800f009e04dc06c80130b7e01440ab91a71446167416d805480a3008c007800b14da0b1452e404f80320364011800f083a004c027805102ae469c0218a2480a3002c1448a6e809f00642df800b00c6295400c85bf00c6008c007841d00862b52026cad90046003c1dc8afc804700640058023009a00b4011805100a62cac0058a7302ae013c06c835311dd014e011800b00a229cc0ab804f01b2014c0c7826880a7008c028804d15b20e542dd4051809e03640268cb508b6014402981570b121b7c2eb832680a732d40058a6d21b2063c0f0895706da144453781b714e1014622d8cb5009e0364005810b002a1d5436b86df200233fc2eb818f03c203fc0ab89f7117e0b6c28a80130d6629c2027c04d1daa008c4b28cb508b6002c49685890dbe175c0ab80fe809b253c005804d08b6004c80686df0bae02640ab8326809b2bf4011c019004616fc07a804d0112019a026cbf90047008c06c80190b7e002c04c815700a2382450b865b202a2b0c13f8063032a2372011c0f50032002c7f982ad01ea02444a740198046002c535804702ba006458e89010025008e011804f00a6011c0058a6b009a2c740ed8132809b002c535804700ae43dc8a3818f11d2090c590804d163d015e0058a6b202a196c0ed90ae80a7008c4e7404f8016008c0088b228047008c02788e91646028c09d404f8026011c0058b2314d604ec568816f163a14441b68ea100ee2c7a011c00b0032008c0308a6b11d205bc58e40238016160c2e2800324462b4200cc13b227a2b42005c02300a6006400a80130dae1b542b590150d723ea4005804f00ae23a489d8b1d15a204ec1b6853f02b6057413582d909624714590405780ba01a4027800b00da015c46e8653142d017602e80690b86002c01180530032005436a8fa90dae1ae4009859d04d60b6461c84b10ce6072c68c8c41164d0176027800b0046014c00c80150dae4054009856b03c2063c13b805d04c20b6461c817d0e1a0532034cad7000601a42888d21009e002c02b8afa80d3013c0058053003201a4009406d809e002c01180530032005436b901500da23ac9078a2280db013c0058053003213a431a406991da44ec594404f926a014c00c800b112645cc009400b80d2170c0058063009e251a031c0032445013e011800b00d2170c84382a5187243cc135859d05ba014c00c80150daa3ea436b901503c2063c0fb81fd04fe051c12b804f035a0324068400b80d2002c05f894700a6006403480bf03c2063c009856b00c5002e005806900de11cc02980190026257c5118a4121fa039a005c00300d2008c0298019002a1b742ea86d70d4e004c0058515082e33d449a8a270c86048c08a40698046014c00c80150dae40540238ad100f601a406a813b023e01b458e407b80a6008c00c801500262b4428a82dd0dba16741358c391642072c2d983f5163e04ec3dd8b1c80df008c02980190026005436a8fa922b6008c0228afa80db06647954061912601fc4af405780a60064009856b00c6063c05281e080a7403c01140198032008c0228afc8033008c00c88ef12ca2b6457e83b9032a014c4828503198e147c59582ff01aa05ea029c8ef12ca008c2588a290ca62cd2011c023006a014c59589d712ca46bc59a4053806a008c4b289d704c6014c0c988ee80a700d40118ad9006a008c05f8b22806f04244db40238006007c009856b004604ec4e08ac30a223ef469086ef142e03a41644023803e008c89e89b68047007c084913d128d007e08589d112be1de457b400b83c20ce456b4007850208ea001c0030b5a16942b385ab000e0394380807a800f001c2a18549210602a40828152800f2e0497280071eaa054a003c00f0006001c06d8b8118fe0e7464e4007801e000c5c08c8b07363272001c5650ac60d6c0018ca90046315c65283b10a623262001c5490a86114c05485ab0b5a) (ReplayFast.packedGroup 6 0x149654057800a0bc202ac0051439014e0028b22809f0014570404b800a299a022c00515dd010e002895880830014544403f800a272a01bc00511c900be00288fe805700144ee4023800a2d2a00bc005163500460058005168e0014008859b003e2bba008c011002a170c0058315002500560028b468027001458b4011800a2d1c16c859d00221fcc5774011800a24d447f81950066092c0354007849e227a002c011000e04ec0028ad0800f004409d913d000d00460118007227a005c00880130dae00542c3856f1399004e315901511ce092c014895a8023008c00380bf0022004c00b80ce8047002c21f800b000e166c0089301008240e41188010802f002c00b84eb0021005e86286d7202a18ac01f802b000e005c01f90c50dae4054017802311b2144401b402fa18a1b547d486dd0baa00ba01fd0c50daa3ea436e85d5126a00be8ad917908e6103c607402b849600a60ca80c104fd008e471804f116d005e0038513002e0b7401f800a802f005c2c18023005200b450d40298b0600a2011c583004600a6208802d0131008e86286e10cc61b5c3229015000e24d4027860f0131005e00380110192005c009805f102a0afa00bc041033e063c00880c90096358486286d7202a005c49a827f01aa2b2c56b86651852062401140178082063c20882b914b224a40648d3b13e500365ed847b245a123c6078028800b00340038013077200142c084fb0529004e1dc8012801b001c9838007001a004e0578004801b001c02091250e6e166c00680050e1a40e4059400da4aa001e006802f0016005c003805b15b9001e0068007005e1da4009401795d21da45a04013967a45cc479400d800e00bc4708b0f22e62c2a003c007001a00bc5874007805e001c585800d805e011400b800c800f010c16d859d056e00ac86286d51f521b742ea856b0b06456c8c991790a361f9c2088251048a0fa40a2801300a60bbc14080070b86246c9144053863e1952009d0c50daa3ea48ad856b0fce051436e85d522f20fa4017839500260a041778651013a1e2c00f879c808700ac86286d51f521b742ea856b005e010c00780130502014c3b6915b23261f9c208814304a2091404a4053a3260904017802b00860004009800b0b36014c2e1803f003e03bc9148405158e0a84062816480a7166c8c982410822431436a8fa90dae1ae4017805514ae017c69d851508820e140c781cb0d19010e1ca804305ba104402e404380860e54017879d016d010e1dc841b00a6010c02b405d805e1e2c05b40438b36195c23d8581245a10e402192f880af00bc57b40538a2a00442e1803f083e007c7d780110836303c3cb847320ea038a015c02f0f9e014c16e802b001a0e5405b402ba18a1b547d49193005e0ae459d82410dae1ae42bf800b15ba04ec2cd8515088210cc0e5802a80ab00bc49a84111261014e0178b3d082229da027d047031e0a52017c10b005e013c0ef402f808a00ba001c57f0005013e95d804e80a3348c440404f8216005436b8935005e1b7428a86a7186e0d3c2ea84170102256a017c02f0216005436a8fa90dae1ae435382810616013c1ba849b19420e942b5851b1d3a34643f391e108e605140bc83b30a8210b4235800a809f042c00a86d720021a9c0cb82d6809b17548cb403392ea013451c8033150a2cfc1328ae70016166c00f819311f10136005804d167d00ce019800a809b00cc54282d9007e2c34026866d17ba0f4c573404d961a00cc54282d9007e153c2198bdd03760b4c04683cf08dd00ce5a98b3f009e0c2c019804d05c20b9c02889e2809b0134857405184d6093c16d82cf03962d3c28d918f120a15fc7da86b9239a2c3424b84a4809f0c2c45c804d061622e4857404d969e19647d4865b0d720cd48a4404b8a260b6c135819d03ae458c61c80b0803f145400f40499686002a001c003009500ae001802a808f000c0384043800612a201fc003115d00e600187c0806f000c690403180064a92012c0031e1500860018bc6803f000c67a40198006062a002c0191992001400c8a110072004c00881a105ba1dbc04140058062006401c80130b060084012819d0306016404780b9006e10cc00f8bf9020a001201bc3c908562b42018c019007200c402c80b90cda0042018ccc90031008e0cf885b01c241e200fc00319c60684281817f23a1006600980410032255c31d87748033000c00980410a22004409d80bf1a4206d408d401382160036009800d0125004e0068013000e160c01689da8027003400389c4801b003c00f8013021617cc01186d7202a351c0064013803e004c085800f0032116c06b882501aa021a00cc0190026183408589d080474034993401f803e008c00cc10b0032004c61080d50ed208aa011c01f00e604ea00fc10b15ee042c0098bf901aa021c4e84019845a004c00c813b02161de44ed40198006004c16e80190a2a22bc0054019821607840c787591375004e08585830a0a004c4bb90c50daa3ea402390fd08e6456c49a40138b060ac4002400d92a617ec4e2400b8062004c00f800b0046006457e800d165605bc01688ee801b003400f801315fa00fc56c40138026003400c91b3009226dc00680192366012401185bf006200dc4e98fb913a224040b7898700c6229a01bc00d003246cc0248037004600c428f80430a6a)) (q (ReplayFast.packedGroup 5 0x443d740018022003c01a800d000e00042df86e72412018c00e847f0602031a000c431001242a401a800f000e002402880dd01be10c42bc838f08a60004111802501010006218857908a600d40078007001201441c783470722037406f8001002200340138301244200c400c800b000a43a4040851506ee0842005c0970116430c03c8038801310c4008857900120b3481240098022003c3734007800e16fc0059208800f003c00480bd000e041400781a304963b22004c03504b1001e00781a301be00442bc8035001a10c4082805908aa1b047648307001237bc0034011810200441d786c0802304142bc8035001a37c404083a1055a1b02007c2bb001e15e47dc84f3093e026c2d3859f17f2352426184c502c2045a007c579006a0aec7dc84f3093e169c2cf85a917f203c4262846719c500365fc8003010200f40068ce9256e330c1d08046801711ec005400d9fd207fa002cd05090d000e009800300b601b2001c00b00061da400940038022004c007803300be003424f800500ce166c00b8015003e40d4025824f2222320c01f82e10006015200ac005006e092c8cb86c50c5640540148042801f00440078197006e005c008851b00be004c033859b003e126c00a83b30a121ae436291bb00950056009831d00cd003e033859b002e017c009851b1942471c35386c5232e00dc00f8098801b003489e80570026019c0088527063a01c424e8503001e0ecc3a390ab1f0e0e6c7cb400d801a01c40098395246a193c1d9801100ae1eb435c86c50d761a8c24e90ab0a6a02ac03085710fda414c6f58e9307e6051400d85ee801b004c89e80670a2200541b2841b0019005689e850300ae149c072805d1bad004e009813b009e0ee40298433182e03541b6806f002a0a2c13f40158026014c027813b0022008c28d83b90866003c60b80d500de005401580af00d2013431c40158a36098c2b985fb0c7218cc2ea8fa90c7e050c8bc85350b7216dc146841304360bb404f4013804604ec029803300de0044009803b065a146c24d84ad0f7e1a9435683b301e63ea431e8bd304f211cc29d85b68027014c09d8c2100a604ec0278015002200cc011873701aa037406f802d00d2145400980210d92009c2e282e1191230e41c18573005500b6008806f0066066c0324015806601ac03791ab0021004e28a83b9077e4bac1ae8bd300ea3f3c90a4011802600bc008802d002900be0228013005e0044020893502de44f40194005800a01f2019c005006500ee002803a80e30014482406f800a25ba036c00515b101ae0028a3280d3001447a4067800a2bf2030c0051519017e0028acc80bb) (ReplayFast.packedGroup 0 0x409d8049000500060018bf90002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28840 : (runProg 6 (evenMask 217) (s28840,get4 s28840 0) p28840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h46 h52 h56 h64 h68 h75 h78 h84 h90 h107 h108 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u45 := (R u62 (R u46 (R u14 Z2358 14) 46) 62)
  have u48 := (R u62 (R u46 (R u14 Z2364 14) 46) 62)
  have u42 := (R u62 (R u46 (R u14 Z2367 14) 46) 62)
  have u38 := (R u62 (R u46 (R u14 Z2368 14) 46) 62)
  have good : Claims4 f s28840 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4782,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1114,(R Z5521 u38 38),Z1114,Z1114⟩,⟨(R u71 Z2016 71),Z6348,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3447,(R (R Z7238 u28 28) u75 75),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z304 7),(R Z4894 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1341,Z5638,Z1341,Z1341⟩,⟨(R u107 Z2434 107),Z6628,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3668,(R Z7407 u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u68 Z583 68),(R Z5312 u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1601 u127 127),(R (R Z5768 u42 42) u48 48),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2716 u84 84),Z6940,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨(R Z4012 u42 42),Z7622,(R Z4012 u42 42),(R Z4012 u42 42)⟩⟩,⟨⟨(R u65 Z847 65),Z5419,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,(R Z6094 u52 52),Z1788,Z1788⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7082,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,⟨(R Z4427 u38 38),(R Z7825 u52 52),(R Z4427 u38 38),(R Z4427 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4802 u38 38),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1143 7),(R (R Z5559 u45 45) u48 48),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2077 u120 120),Z6404,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3521,(R Z7260 u75 75),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z336 7),Z5210,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1392 u75 75),(R Z5666 u42 42),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u121 Z2541 121),Z6688,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3757,Z7455,Z3757,Z3757⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z5336 u90 90) u117 117),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1644,(R (R (R Z5819 u45 45) u48 48) u117 117),Z1644,Z1644⟩,⟨(R u56 Z2833 56),(R Z6990 u52 52),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨(R Z4240 u117 117),(R Z7682 u108 108),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5439 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1847,(R Z6162 u52 52),Z1847,Z1847⟩,⟨(R u126 Z3197 126),Z7107,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4539 u38 38) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4826,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,(R Z5582 u117 117),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z6460,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3575,Z7299,Z3575,Z3575⟩⟩,⟨⟨Z387,Z5241,Z387,Z387⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5704 u117 117) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2605,(R Z6891 u28 28),Z2605,Z2605⟩,⟨Z3823,Z7503,Z3823,Z3823⟩⟩,⟨⟨(R u7 Z722 7),(R Z5357 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),(R (R Z5842 u48 48) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7031 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4289 u90 90),(R Z7727 u108 108),(R Z4289 u90 90),(R Z4289 u90 90)⟩⟩,⟨⟨(R Z969 u67 67),(R (R Z5465 u42 42) u45 45),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1919,(R Z6224 u75 75),Z1919,Z1919⟩,⟨(R u126 Z3303 126),(R Z7148 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4628 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4861 u42 42) u48 48),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,(R Z5611 u42 42),Z1235,Z1235⟩,⟨(R (R Z2267 u43 43) u48 48),(R Z6548 u28 28),(R (R Z2267 u43 43) u48 48),(R (R Z2267 u43 43) u48 48)⟩,⟨Z3618,(R Z7356 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5271 u42 42),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1553,(R (R Z5736 u38 38) u48 48),Z1553,Z1553⟩,⟨Z2652,(R (R Z6915 u52 52) u75 75),Z2652,Z2652⟩,⟨Z3864,(R Z7578 u28 28),Z3864,Z3864⟩⟩,⟨⟨Z802,(R (R Z5392 u45 45) u90 90),Z802,Z802⟩,⟨Z1746,(R Z6036 u75 75),Z1746,Z1746⟩,⟨(R u121 Z2964 121),Z7061,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4367 u127 127),(R (R Z7766 u28 28) u52 52),(R Z4367 u127 127),(R Z4367 u127 127)⟩⟩,⟨⟨(R Z1075 u117 117),(R Z5495 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1976 u110 110),Z6284,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3382,(R Z7191 u75 75),Z3382,Z3382⟩,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4788 u38 38) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1123,(R Z5531 u127 127),Z1123,Z1123⟩,⟨(R u71 Z2022 71),Z6360,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3470,(R Z7242 u75 75),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z318 71),(R Z5194 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1363 u28 28),(R Z5648 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2488,Z6644,Z2488,Z2488⟩,⟨Z3691,(R Z7419 u108 108),Z3691,Z3691⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R (R Z5316 u38 38) u90 90),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨(R Z1605 u127 127),(R (R (R Z5773 u42 42) u48 48) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6953,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4195,(R Z7646 u28 28),Z4195,Z4195⟩⟩,⟨⟨(R u65 Z854 65),(R Z5424 u48 48),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1796 107),Z6112,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7088,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R Z4439 u45 45),(R Z7835 u52 52),(R Z4439 u45 45),(R Z4439 u45 45)⟩⟩⟩,⟨⟨⟨Z35,(R Z4812 u127 127),Z35,Z35⟩,⟨(R u7 Z1149 7),(R Z5564 u45 45),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2081 u120 120),Z6416,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3527,(R (R Z7276 u52 52) u75 75),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z343 7),Z5216,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1430,(R (R Z5671 u42 42) u127 127),Z1430,Z1430⟩,⟨(R Z2556 u117 117),(R Z6698 u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3778,Z7468,Z3778,Z3778⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R (R Z5341 u38 38) u90 90),(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1653,(R (R Z5824 u45 45) u117 117),Z1653,Z1653⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6999 u28 28) u52 52),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨(R Z4255 u90 90),(R Z7690 u28 28),(R Z4255 u90 90),(R Z4255 u90 90)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5444 u42 42),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u68 Z1854 68),(R Z6174 u75 75),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u126 Z3203 126),Z7120,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R Z4557 u42 42) u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4831 u48 48),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z1193 20),(R Z5588 u42 42),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2187 u110 110),Z6484,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3594,(R Z7303 u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z418 65),(R Z5247 u38 38),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1485,(R (R Z5712 u38 38) u42 42),Z1485,Z1485⟩,⟨Z2611,Z6895,Z2611,Z2611⟩,⟨Z3829,(R Z7512 u28 28),Z3829,Z3829⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5366 u38 38) u48 48) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),(R (R (R Z5849 u48 48) u117 117) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2952 121),(R Z7038 u75 75),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4299 u90 90) u117 117),(R (R Z7737 u28 28) u108 108),(R (R Z4299 u90 90) u117 117),(R (R Z4299 u90 90) u117 117)⟩⟩,⟨⟨(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R Z5469 u42 42) u117 117),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52)⟩,⟨(R Z1923 u117 117),Z6234,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3321,Z7160,Z3321,Z3321⟩,(R Z4644 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4866 u42 42),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z5616 u42 42) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2336,(R (R Z6564 u28 28) u52 52),Z2336,Z2336⟩,⟨Z3633,(R Z7366 u108 108),Z3633,Z3633⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z5285 u45 45) u48 48),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1566,(R (R Z5742 u38 38) u127 127),Z1566,Z1566⟩,⟨Z2659,Z6923,Z2659,Z2659⟩,⟨Z3880,(R Z7590 u28 28),Z3880,Z3880⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z5397 u48 48) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1753,Z6044,Z1753,Z1753⟩,⟨Z3018,(R Z7066 u52 52),Z3018,Z3018⟩,⟨(R Z4392 u45 45),(R Z7780 u52 52),(R Z4392 u45 45),(R Z4392 u45 45)⟩⟩,⟨⟨Z1082,(R Z5502 u127 127),Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z6296,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3388,(R Z7201 u75 75),Z3388,Z3388⟩,(R Z4707 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4793 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1127,(R Z5537 u38 38),Z1127,Z1127⟩,⟨(R u56 Z2036 56),Z6370,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3501,(R (R Z7251 u28 28) u75 75),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5198 u42 42) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1369,(R (R Z5655 u38 38) u45 45),Z1369,Z1369⟩,⟨(R (R Z2503 u108 108) u110 110),Z6656,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3727,Z7437,Z3727,Z3727⟩⟩,⟨⟨(R Z646 u78 78),(R Z5321 u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5779 u42 42) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2815 126),Z6962,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4203,(R Z7656 u108 108),Z4203,Z4203⟩⟩,⟨⟨(R u20 Z868 20),(R Z5430 u127 127),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u107 Z1808 107),Z6124,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z3118 u108 108),Z7096,(R Z3118 u108 108),(R Z3118 u108 108)⟩,⟨(R Z4469 u38 38),(R (R Z7844 u52 52) u108 108),(R Z4469 u38 38),(R Z4469 u38 38)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4816 u42 42),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1165 71),(R (R Z5568 u48 48) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6434 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3534,(R (R Z7285 u52 52) u75 75),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z363 71),Z5223,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5685 u45 45),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6712 u52 52),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3786,(R Z7477 u52 52),Z3786,Z3786⟩⟩,⟨⟨Z705,(R Z5346 u90 90),Z705,Z705⟩,⟨Z1657,(R Z5830 u45 45),Z1657,Z1657⟩,⟨(R u56 Z2888 56),Z7016,(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨(R (R Z4269 u38 38) u90 90),(R Z7696 u28 28),(R (R Z4269 u38 38) u90 90),(R (R Z4269 u38 38) u90 90)⟩⟩,⟨⟨Z943,(R Z5450 u117 117),Z943,Z943⟩,⟨(R u68 Z1863 68),(R Z6184 u75 75),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7124 u108 108),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,(R (R Z4575 u42 42) u117 117)⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4844,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5597 u127 127),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),Z6500,(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨Z3610,(R Z7322 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5258 u38 38) u42 42),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1496,(R (R (R Z5725 u38 38) u45 45) u48 48),Z1496,Z1496⟩,⟨(R Z2634 u52 52),(R Z6899 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3835,(R Z7525 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5375 u42 42) u48 48) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5859 u117 117) u127 127),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u121 Z2956 121),(R Z7047 u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4315,(R Z7748 u28 28),Z4315,Z4315⟩⟩,⟨⟨Z1046,(R Z5482 u45 45),Z1046,Z1046⟩,⟨Z1957,Z6248,Z1957,Z1957⟩,⟨Z3327,(R Z7167 u108 108),Z3327,Z3327⟩,(R Z4655 u48 48)⟩⟩,⟨⟨⟨Z247,(R (R Z4879 u45 45) u117 117),Z247,Z247⟩,⟨(R u121 Z1279 121),(R (R Z5628 u45 45) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2347,Z6584,Z2347,Z2347⟩,⟨Z3644,(R Z7384 u108 108),Z3644,Z3644⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z5291 u45 45) u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1577,(R (R (R Z5749 u38 38) u117 117) u127 127),Z1577,Z1577⟩,⟨Z2665,Z6927,Z2665,Z2665⟩,⟨Z3884,(R Z7594 u28 28),Z3884,Z3884⟩⟩,⟨⟨Z811,(R (R (R Z5402 u48 48) u90 90) u127 127),Z811,Z811⟩,⟨Z1757,Z6054,Z1757,Z1757⟩,⟨(R u57 Z3029 57),Z7073,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4403,Z7786,Z4403,Z4403⟩⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5509,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z6312 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3424,(R Z7209 u75 75),Z3424,Z3424⟩,(R (R Z4720 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4798 u90 90) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1135 7),(R (R Z5544 u42 42) u48 48),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2061,Z6382,Z2061,Z2061⟩,⟨Z3510,(R (R Z7256 u28 28) u75 75),Z3510,Z3510⟩⟩,⟨⟨(R u71 Z331 71),(R Z5206 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1388 u75 75),(R (R Z5659 u38 38) u117 117),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u57 Z2509 57),(R Z6674 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3750,(R Z7442 u52 52),Z3750,Z3750⟩⟩,⟨⟨Z651,(R Z5328 u90 90),Z651,Z651⟩,⟨Z1638,(R (R (R Z5785 u42 42) u117 117) u127 127),Z1638,Z1638⟩,⟨(R u56 Z2826 56),(R Z6980 u52 52),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z4229,(R Z7674 u108 108),Z4229,Z4229⟩⟩,⟨⟨(R u20 Z879 20),(R Z5435 u45 45),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1820,Z6148,Z1820,Z1820⟩,⟨(R Z3123 u108 108),Z7101,(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R (R Z4523 u38 38) u45 45)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4821,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u71 Z1172 71),Z5575,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6448,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3568,Z7294,Z3568,Z3568⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z5234 u127 127),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1458,(R (R Z5689 u48 48) u117 117),Z1458,Z1458⟩,⟨Z2590,Z6887,Z2590,Z2590⟩,⟨Z3803,(R Z7488 u52 52),Z3803,Z3803⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5351 u90 90) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1668 1),(R (R Z5837 u45 45) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2939 57),Z7024,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4284 u45 45) u90 90),Z7717,(R (R Z4284 u45 45) u90 90),(R (R Z4284 u45 45) u90 90)⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5457 u38 38) u48 48),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z1897 u45 45),(R Z6200 u75 75),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7136 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4587 u42 42) u127 127)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R Z4851 u38 38) u45 45),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5603 u38 38),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z6532,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3614,Z7337,Z3614,Z3614⟩⟩,⟨⟨(R u14 Z452 14),(R (R Z5264 u38 38) u117 117),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u126 Z1530 126),(R (R Z5730 u38 38) u45 45),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2645,(R Z6903 u75 75),Z2645,Z2645⟩,⟨Z3860,(R Z7553 u108 108),Z3860,Z3860⟩⟩,⟨⟨Z775,(R (R Z5380 u42 42) u90 90),Z775,Z775⟩,⟨Z1740,(R Z5868 u127 127),Z1740,Z1740⟩,⟨(R u121 Z2960 121),Z7056,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4344 u48 48),(R (R Z7757 u28 28) u52 52),(R Z4344 u48 48),(R Z4344 u48 48)⟩⟩,⟨⟨Z1070,(R (R Z5487 u45 45) u127 127),Z1070,Z1070⟩,⟨(R Z1971 u110 110),Z6268,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3341,(R Z7173 u75 75),Z3341,Z3341⟩,(R (R Z4671 u48 48) u127 127)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R (R Z4888 u48 48) u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5633 u48 48),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2426 u43 43) u48 48),(R Z6596 u52 52),(R (R Z2426 u43 43) u48 48),(R (R Z2426 u43 43) u48 48)⟩,⟨Z3651,(R (R Z7393 u52 52) u108 108),Z3651,Z3651⟩⟩,⟨⟨Z550,Z5301,Z550,Z550⟩,⟨Z1582,(R (R Z5763 u42 42) u45 45),Z1582,Z1582⟩,⟨Z2706,(R Z6936 u28 28),Z2706,Z2706⟩,⟨Z3997,Z7612,Z3997,Z3997⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5411 u90 90) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1762,(R Z6064 u28 28),Z1762,Z1762⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7077,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,⟨Z4416,(R Z7796 u52 52),Z4416,Z4416⟩⟩,⟨⟨Z1105,(R Z5514 u48 48),Z1105,Z1105⟩,⟨(R u71 Z2007 71),Z6332,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3430,(R Z7227 u75 75),Z3430,Z3430⟩,Z4772⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4784 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1116,(R Z5522 u42 42),Z1116,Z1116⟩,⟨(R u71 Z2018 71),Z6354,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3456,(R Z7239 u75 75),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z305 7),(R Z4899 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1353,(R Z5639 u117 117),Z1353,Z1353⟩,⟨(R u107 Z2438 107),Z6632,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3670,(R Z7413 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z584,(R Z5313 u90 90),Z584,Z584⟩,⟨(R Z1602 u127 127),(R (R Z5769 u42 42) u48 48),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6941,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨(R Z4020 u45 45),Z7637,(R Z4020 u45 45),(R Z4020 u45 45)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5420 u38 38),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u43 43),Z6100,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z3071,Z7083,Z3071,Z3071⟩,⟨(R Z4429 u42 42),(R (R Z7828 u52 52) u108 108),(R Z4429 u42 42),(R Z4429 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4803 u42 42),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1145 7),(R Z5560 u45 45),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2078,Z6408,Z2078,Z2078⟩,⟨Z3522,(R (R Z7261 u75 75) u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z337 7),(R Z5211 u38 38),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1393 u75 75),(R Z5667 u42 42),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u121 Z2542 121),(R Z6690 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3763,(R Z7457 u108 108),Z3763,Z3763⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R Z5338 u90 90),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1649,(R (R Z5821 u45 45) u48 48),Z1649,Z1649⟩,⟨Z2836,(R Z6995 u28 28),Z2836,Z2836⟩,⟨Z4247,(R (R Z7683 u52 52) u108 108),Z4247,Z4247⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5441,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u68 Z1848 68),(R Z6164 u52 52),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u126 Z3199 126),Z7112,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4547 u38 38)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4827 u38 38),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1187 20),(R (R Z5583 u117 117) u127 127),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2171,Z6468,Z2171,Z2171⟩,⟨Z3589,Z7300,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z389 1),(R Z5243 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5709 u38 38) u42 42) u45 45),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2607,Z6892,Z2607,Z2607⟩,⟨Z3826,Z7506,Z3826,Z3826⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5362 u90 90) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R (R Z5843 u48 48) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2949 121),(R Z7033 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4291 u90 90),(R (R Z7728 u52 52) u108 108),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩,⟨⟨(R u20 Z971 20),(R (R Z5466 u42 42) u48 48),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1920 u117 117),(R (R Z6226 u52 52) u75 75),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z3306 126),(R Z7156 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R (R Z4635 u45 45) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4862 u42 42),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5612 u42 42),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6552 u28 28),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3619,(R (R Z7358 u28 28) u108 108),Z3619,Z3619⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z5273 u42 42) u117 117),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1554,(R (R (R Z5737 u38 38) u48 48) u127 127),Z1554,Z1554⟩,⟨Z2655,Z6919,Z2655,Z2655⟩,⟨Z3866,Z7582,Z3866,Z3866⟩⟩,⟨⟨Z803,(R (R (R Z5393 u45 45) u90 90) u117 117),Z803,Z803⟩,⟨Z1749,Z6038,Z1749,Z1749⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7062,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4371,(R (R Z7768 u28 28) u52 52),Z4371,Z4371⟩⟩,⟨⟨Z1076,Z5497,Z1076,Z1076⟩,⟨Z1977,(R Z6288 u52 52),Z1977,Z1977⟩,⟨Z3384,(R Z7196 u75 75),Z3384,Z3384⟩,(R Z4691 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4789 u42 42) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1124,(R (R Z5534 u38 38) u45 45),Z1124,Z1124⟩,⟨(R u71 Z2023 71),(R Z6362 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3471,(R Z7243 u75 75),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z320 71),(R Z5195 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1364 u28 28),(R (R Z5649 u117 117) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2489,(R Z6646 u52 52),Z2489,Z2489⟩,⟨Z3696,Z7428,Z3696,Z3696⟩⟩,⟨⟨Z599,(R (R Z5317 u42 42) u90 90),Z599,Z599⟩,⟨Z1606,(R (R Z5775 u42 42) u117 117),Z1606,Z1606⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6955 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4196,(R (R Z7648 u28 28) u108 108),Z4196,Z4196⟩⟩,⟨⟨(R u65 Z856 65),Z5425,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1797,Z6114,Z1797,Z1797⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7090,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨Z4445,(R Z7837 u108 108),Z4445,Z4445⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4813,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1158 71),(R (R Z5565 u45 45) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2082 u120 120),Z6424,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3528,(R Z7278 u75 75),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z344 7),(R Z5218 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1439,(R (R Z5680 u45 45) u48 48),Z1439,Z1439⟩,⟨Z2560,(R Z6700 u108 108),Z2560,Z2560⟩,⟨Z3780,(R Z7472 u52 52),Z3780,Z3780⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R (R Z5342 u42 42) u90 90),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨Z1654,(R Z5826 u45 45),Z1654,Z1654⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7003,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨(R Z4259 u90 90),(R Z7691 u28 28),(R Z4259 u90 90),(R Z4259 u90 90)⟩⟩,⟨⟨Z917,(R Z5446 u45 45),Z917,Z917⟩,⟨Z1856,(R Z6176 u75 75),Z1856,Z1856⟩,⟨(R u126 Z3204 126),Z7121,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4560 u42 42) u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4832,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5590 u45 45),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z6488 u52 52),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3596,(R Z7305 u52 52),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z421 65),(R Z5254 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1487,(R (R (R Z5713 u38 38) u42 42) u117 117),Z1487,Z1487⟩,⟨Z2612,Z6896,Z2612,Z2612⟩,⟨Z3830,(R Z7518 u108 108),Z3830,Z3830⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5367 u38 38) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),(R (R Z5852 u48 48) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2953 121),(R Z7039 u75 75),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4307 u90 90),(R (R Z7739 u28 28) u52 52),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩,⟨⟨Z1023,(R Z5471 u42 42),Z1023,Z1023⟩,⟨Z1951,Z6236,Z1951,Z1951⟩,⟨Z3322,(R Z7161 u52 52),Z3322,Z3322⟩,(R (R Z4647 u45 45) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4867 u42 42) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1274 121),(R (R Z5625 u45 45) u48 48),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2342 u110 110),(R Z6568 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3635,Z7377,Z3635,Z3635⟩⟩,⟨⟨Z514,(R Z5286 u45 45),Z514,Z514⟩,⟨Z1571,(R Z5745 u38 38),Z1571,Z1571⟩,⟨Z2660,Z6924,Z2660,Z2660⟩,⟨Z3881,(R Z7591 u28 28),Z3881,Z3881⟩⟩,⟨⟨(R Z807 u78 78),(R (R Z5398 u48 48) u90 90),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1754,Z6046,Z1754,Z1754⟩,⟨(R u57 Z3019 57),Z7068,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4393 u48 48),Z7782,(R Z4393 u48 48),(R Z4393 u48 48)⟩⟩,⟨⟨Z1088,(R Z5504 u117 117),Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z6300,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3390,(R Z7203 u75 75),Z3390,Z3390⟩,(R Z4715 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4794 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1128,(R (R Z5538 u38 38) u117 117),Z1128,Z1128⟩,⟨(R u56 Z2049 56),Z6374,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3503,(R (R Z7252 u28 28) u75 75),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5200 u45 45) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,(R (R Z5656 u38 38) u48 48),Z1372,Z1372⟩,⟨(R Z2504 u110 110),Z6664,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3729,Z7438,Z3729,Z3729⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z5323 u90 90) u117 117),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5781 u42 42),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2816 126),Z6965,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4216 u42 42),Z7659,(R Z4216 u42 42),(R Z4216 u42 42)⟩⟩,⟨⟨Z873,Z5431,Z873,Z873⟩,⟨(R Z1814 u67 67),Z6126,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z3119,(R Z7097 u28 28),Z3119,Z3119⟩,⟨(R Z4472 u38 38),(R Z7848 u52 52),(R Z4472 u38 38),(R Z4472 u38 38)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4818 u45 45),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1167 71),(R Z5570 u48 48),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),(R Z6436 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3563,(R (R Z7289 u75 75) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z364 71),(R Z5224 u38 38),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1445 u84 84),(R (R Z5686 u45 45) u127 127),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6884 u75 75),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3787,(R Z7481 u52 52),Z3787,Z3787⟩⟩,⟨⟨(R u7 Z707 7),(R Z5347 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1658,(R (R Z5831 u45 45) u127 127),Z1658,Z1658⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z7020 u52 52),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,⟨(R (R Z4271 u38 38) u90 90),Z7699,(R (R Z4271 u38 38) u90 90),(R (R Z4271 u38 38) u90 90)⟩⟩,⟨⟨Z954,(R Z5453 u127 127),Z954,Z954⟩,⟨Z1871,(R Z6188 u75 75),Z1871,Z1871⟩,⟨Z3230,(R Z7126 u52 52),Z3230,Z3230⟩,(R (R Z4576 u42 42) u117 117)⟩⟩,⟨⟨⟨(R u68 Z185 68),(R Z4845 u117 117),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1210,(R (R Z5598 u38 38) u42 42),Z1210,Z1210⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),Z6512,(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3611,Z7323,Z3611,Z3611⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z5260 u38 38) u45 45),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1497,(R (R Z5726 u38 38) u45 45),Z1497,Z1497⟩,⟨(R Z2635 u52 52),Z6900,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3854,(R (R Z7529 u28 28) u52 52),Z3854,Z3854⟩⟩,⟨⟨(R Z754 u75 75),(R (R Z5376 u42 42) u90 90),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R Z1735 u38 38),(R Z5862 u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2957 121),(R (R Z7049 u75 75) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4316,(R (R Z7752 u28 28) u52 52),Z4316,Z4316⟩⟩,⟨⟨Z1047,(R Z5483 u45 45),Z1047,Z1047⟩,⟨Z1962,Z6252,Z1962,Z1962⟩,⟨Z3333,(R (R Z7168 u52 52) u108 108),Z3333,Z3333⟩,(R (R Z4659 u48 48) u117 117)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4881 u45 45),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u121 Z1280 121),(R Z5630 u45 45),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2401,(R Z6586 u108 108),Z2401,Z2401⟩,⟨Z3645,(R Z7386 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R Z519 u43 43),(R Z5292 u48 48),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1578,(R (R Z5752 u38 38) u127 127),Z1578,Z1578⟩,⟨Z2694,(R Z6928 u108 108),Z2694,Z2694⟩,⟨Z3886,(R (R Z7595 u28 28) u52 52),Z3886,Z3886⟩⟩,⟨⟨(R u1 Z814 1),(R Z5403 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,Z6056,Z1758,Z1758⟩,⟨(R u57 Z3031 57),Z7074,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4407 u117 117),(R Z7789 u52 52),(R Z4407 u117 117),(R Z4407 u117 117)⟩⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5510 u38 38),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z6316,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3425,(R (R Z7211 u75 75) u108 108),Z3425,Z3425⟩,(R Z4732 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4799,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1137 7),(R (R Z5547 u42 42) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2067,(R Z6386 u108 108),Z2067,Z2067⟩,⟨Z3512,(R Z7257 u75 75),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5207 u90 90) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1389,(R Z5661 u38 38),Z1389,Z1389⟩,⟨(R u57 Z2512 57),Z6680,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3753,(R Z7447 u28 28),Z3753,Z3753⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z5330 u42 42) u90 90),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1640,(R (R Z5788 u42 42) u127 127),Z1640,Z1640⟩,⟨(R u56 Z2827 56),(R Z6982 u28 28),(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z4231,(R Z7676 u52 52),Z4231,Z4231⟩⟩,⟨⟨Z882,(R Z5436 u48 48),Z882,Z882⟩,⟨Z1823,(R Z6154 u108 108),Z1823,Z1823⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7102,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4524 u38 38) u45 45)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4822 u117 117),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u71 Z1174 71),(R Z5576 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6450,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3569,Z7295,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z368 71),Z5235,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1461,(R Z5691 u48 48),Z1461,Z1461⟩,⟨Z2596,Z6888,Z2596,Z2596⟩,⟨Z3805,Z7489,Z3805,Z3805⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5352 u38 38) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z5838 u48 48),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2941 57),(R Z7025 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4285 u48 48) u90 90),(R Z7719 u108 108),(R (R Z4285 u48 48) u90 90),(R (R Z4285 u48 48) u90 90)⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5458 u38 38),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1898,(R Z6208 u75 75),Z1898,Z1898⟩,⟨(R (R Z3234 u61 61) u64 64),Z7139,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R Z4588 u42 42) u127 127)⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R Z4852 u38 38) u48 48),(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R u68 (R Z191 u67 67) 68) u84 84)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5604 u38 38) u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2262,(R Z6534 u28 28),Z2262,Z2262⟩,⟨Z3615,(R Z7341 u52 52),Z3615,Z3615⟩⟩,⟨⟨(R Z464 u42 42),(R Z5266 u38 38),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u126 Z1535 126),(R (R (R Z5731 u38 38) u45 45) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2646,(R Z6905 u75 75),Z2646,Z2646⟩,⟨Z3861,(R Z7561 u108 108),Z3861,Z3861⟩⟩,⟨⟨(R Z783 u48 48),(R (R (R Z5381 u42 42) u90 90) u127 127),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1741,(R (R Z5871 u117 117) u127 127),Z1741,Z1741⟩,⟨(R u121 Z2961 121),(R Z7058 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4355 u117 117),(R (R Z7761 u28 28) u52 52),(R Z4355 u117 117),(R Z4355 u117 117)⟩⟩,⟨⟨(R Z1072 u117 117),(R Z5488 u48 48),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1972 u110 110),Z6272,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3372,(R Z7182 u75 75),Z3372,Z3372⟩,Z4675⟩⟩,⟨⟨⟨(R Z295 u78 78),(R Z4890 u117 117),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5634 u48 48) u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u107 Z2428 107),Z6600,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3661,(R Z7394 u108 108),Z3661,Z3661⟩⟩,⟨⟨Z553,(R Z5302 u127 127),Z553,Z553⟩,⟨Z1585,(R (R (R Z5764 u42 42) u45 45) u117 117),Z1585,Z1585⟩,⟨(R Z2713 u120 120),Z6937,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z4001,Z7618,Z4001,Z4001⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5413 u90 90) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,Z6068,Z1763,Z1763⟩,⟨(R u121 Z3048 121),(R Z7078 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4419 u127 127),(R Z7812 u108 108),(R Z4419 u127 127),(R Z4419 u127 127)⟩⟩,⟨⟨Z1108,(R Z5517 u117 117),Z1108,Z1108⟩,⟨(R u71 Z2010 71),(R Z6334 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3437,(R Z7232 u75 75),Z3437,Z3437⟩,(R Z4774 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4785 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1118,(R Z5524 u45 45),Z1118,Z1118⟩,⟨(R u71 Z2019 71),Z6356,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3458,(R Z7240 u75 75),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z316 7),(R Z4903 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1358,Z5641,Z1358,Z1358⟩,⟨(R u107 Z2440 107),Z6636,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3689,Z7414,Z3689,Z3689⟩⟩,⟨⟨(R u68 Z586 68),(R Z5314 u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1603 u127 127),(R (R (R Z5770 u42 42) u48 48) u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6942 u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨(R Z4189 u90 90),(R Z7639 u108 108),(R Z4189 u90 90),(R Z4189 u90 90)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5421 u42 42),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1791 u43 43),(R Z6104 u75 75),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7084,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨(R Z4431 u42 42),(R Z7830 u52 52),(R Z4431 u42 42),(R Z4431 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4807,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),(R Z5561 u45 45),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2079 u120 120),(R Z6410 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3524,(R (R Z7263 u52 52) u75 75),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z338 7),(R Z5212 u42 42),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1426,(R (R Z5668 u42 42) u117 117),Z1426,Z1426⟩,⟨(R u121 Z2547 121),(R (R Z6694 u52 52) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3775,(R Z7459 u52 52),Z3775,Z3775⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R (R Z5339 u90 90) u127 127),(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1650,(R (R (R Z5822 u45 45) u48 48) u127 127),Z1650,Z1650⟩,⟨Z2842,(R Z6996 u28 28),Z2842,Z2842⟩,⟨Z4248,(R Z7684 u108 108),Z4248,Z4248⟩⟩,⟨⟨(R Z913 u84 84),(R Z5442 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1850,Z6168,Z1850,Z1850⟩,⟨(R u126 Z3200 126),(R Z7114 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4548 u38 38)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4828 u42 42),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5586 u127 127),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6472,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3591,Z7301,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z392 1),Z5245,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1481,(R (R (R Z5710 u38 38) u42 42) u48 48),Z1481,Z1481⟩,⟨Z2608,Z6893,Z2608,Z2608⟩,⟨Z3827,(R Z7508 u108 108),Z3827,Z3827⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5363 u38 38) u42 42) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),(R Z5845 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2950 121),(R Z7036 u52 52),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4292 u90 90),(R Z7732 u52 52),(R Z4292 u90 90),(R Z4292 u90 90)⟩⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5467 u42 42),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R Z1921 u117 117),(R (R Z6228 u52 52) u75 75),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7158,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R (R Z4636 u45 45) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4863 u42 42),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1242 57),(R (R Z5613 u42 42) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2332,(R Z6560 u28 28),Z2332,Z2332⟩,⟨Z3620,(R (R Z7360 u28 28) u52 52),Z3620,Z3620⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5275 u42 42),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1557,(R (R Z5739 u38 38) u117 117),Z1557,Z1557⟩,⟨Z2657,Z6920,Z2657,Z2657⟩,⟨Z3868,(R Z7588 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z804,(R (R Z5395 u45 45) u90 90),Z804,Z804⟩,⟨Z1750,Z6040,Z1750,Z1750⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7063,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4384 u42 42),(R Z7772 u108 108),(R Z4384 u42 42),(R Z4384 u42 42)⟩⟩,⟨⟨Z1077,(R Z5498 u127 127),Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z6292,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3385,(R Z7197 u75 75),Z3385,Z3385⟩,(R Z4695 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4791 u45 45) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1125,(R (R Z5535 u38 38) u48 48),Z1125,Z1125⟩,⟨Z2024,(R Z6364 u28 28),Z2024,Z2024⟩,⟨Z3472,(R (R Z7244 u75 75) u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z321 71),(R Z5196 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1365 u28 28),(R Z5652 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6648 u52 52),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3706,(R Z7430 u108 108),Z3706,Z3706⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z5319 u45 45) u90 90),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1614,(R Z5777 u42 42),Z1614,Z1614⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6957 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z4197,(R (R Z7650 u28 28) u52 52),Z4197,Z4197⟩⟩,⟨⟨Z859,(R Z5427 u117 117),Z859,Z859⟩,⟨(R u107 Z1799 107),Z6116,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z3106,(R Z7091 u108 108),Z3106,Z3106⟩,⟨(R Z4455 u117 117),(R (R Z7838 u52 52) u108 108),(R Z4455 u117 117),(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4814,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1161 71),(R Z5566 u48 48),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z6428,Z2083,Z2083⟩,⟨Z3530,(R (R Z7279 u75 75) u108 108),Z3530,Z3530⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z5221 u127 127),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5681 u45 45),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6708,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3783,Z7474,Z3783,Z3783⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R (R Z5344 u45 45) u90 90),(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨Z1655,(R (R Z5827 u45 45) u127 127),Z1655,Z1655⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7005 u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨(R Z4260 u90 90),(R Z7692 u28 28),(R Z4260 u90 90),(R Z4260 u90 90)⟩⟩,⟨⟨(R u20 Z919 20),(R Z5447 u48 48),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u68 Z1857 68),(R Z6178 u75 75),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u126 Z3206 126),Z7122,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4564 u42 42) u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4836,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u56 Z1197 56),(R Z5591 u48 48),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u107 Z2226 107),Z6492,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3608,Z7314,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z422 65),Z5256,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1490,(R (R Z5715 u38 38) u42 42),Z1490,Z1490⟩,⟨Z2613,(R Z6897 u108 108),Z2613,Z2613⟩,⟨Z3832,(R Z7520 u52 52),Z3832,Z3832⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5372 u38 38) u90 90) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),(R Z5856 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2954 121),(R Z7042 u75 75),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4308 u90 90),(R Z7742 u28 28),(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩,⟨⟨Z1032,(R (R Z5472 u42 42) u127 127),Z1032,Z1032⟩,⟨Z1954,Z6240,Z1954,Z1954⟩,⟨Z3323,Z7162,Z3323,Z3323⟩,(R (R Z4648 u45 45) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4876 u45 45) u48 48),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5626 u45 45),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2344 u110 110),Z6576,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3637,(R Z7381 u52 52),Z3637,Z3637⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z5288 u45 45) u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1572,(R (R Z5746 u38 38) u127 127),Z1572,Z1572⟩,⟨Z2661,Z6925,Z2661,Z2661⟩,⟨Z3882,(R Z7592 u28 28),Z3882,Z3882⟩⟩,⟨⟨(R Z808 u78 78),(R (R (R Z5399 u48 48) u90 90) u117 117),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1755,Z6048,Z1755,Z1755⟩,⟨(R u57 Z3020 57),Z7070,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4397,(R Z7783 u108 108),Z4397,Z4397⟩⟩,⟨⟨(R Z1097 u30 30),(R (R Z5505 u117 117) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1990 7),Z6304,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3412,(R Z7204 u75 75),Z3412,Z3412⟩,(R Z4716 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4795 u90 90) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,(R (R Z5541 u38 38) u127 127),Z1129,Z1129⟩,⟨(R (R Z2052 u38 38) u48 48),Z6376,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3505,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5201 u48 48) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1374,(R Z5657 u38 38),Z1374,Z1374⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z6668 u52 52),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3730,Z7439,Z3730,Z3730⟩⟩,⟨⟨(R Z649 u78 78),(R (R Z5326 u90 90) u127 127),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1634,(R (R Z5782 u42 42) u127 127),Z1634,Z1634⟩,⟨(R u126 Z2818 126),Z6976,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4224 u45 45),(R Z7671 u52 52),(R Z4224 u45 45),(R Z4224 u45 45)⟩⟩,⟨⟨(R u20 Z875 20),(R Z5432 u38 38),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1818,(R Z6132 u28 28),Z1818,Z1818⟩,⟨(R Z3120 u108 108),Z7099,(R Z3120 u108 108),(R Z3120 u108 108)⟩,⟨(R Z4473 u42 42),(R Z7850 u108 108),(R Z4473 u42 42),(R Z4473 u42 42)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4819 u48 48),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u71 Z1169 71),(R (R Z5571 u48 48) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z6440,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3564,(R (R Z7290 u52 52) u75 75),Z3564,Z3564⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z5227 u45 45),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5687 u48 48),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6885,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3789,(R (R Z7484 u52 52) u108 108),Z3789,Z3789⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5348 u90 90) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),(R (R Z5833 u45 45) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7022,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,⟨(R (R Z4272 u38 38) u90 90),(R Z7710 u52 52),(R (R Z4272 u38 38) u90 90),(R (R Z4272 u38 38) u90 90)⟩⟩,⟨⟨Z958,(R (R Z5454 u38 38) u42 42),Z958,Z958⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z6192 u75 75),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨Z3231,(R Z7131 u28 28),Z3231,Z3231⟩,(R Z4583 u42 42)⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),Z4847,(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨Z1222,(R (R Z5600 u38 38) u45 45),Z1222,Z1222⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),Z6516,(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨Z3612,Z7326,Z3612,Z3612⟩⟩,⟨⟨Z440,(R (R Z5261 u38 38) u48 48),Z440,Z440⟩,⟨Z1498,(R (R Z5727 u38 38) u45 45),Z1498,Z1498⟩,⟨(R Z2638 u52 52),(R Z6901 u75 75),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3858,Z7533,Z3858,Z3858⟩⟩,⟨⟨Z758,(R (R Z5377 u42 42) u90 90),Z758,Z758⟩,⟨(R Z1736 u42 42),(R Z5864 u117 117),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 Z2958 121),(R (R Z7051 u52 52) u75 75),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4332 u42 42),(R Z7754 u28 28),(R Z4332 u42 42),(R Z4332 u42 42)⟩⟩,⟨⟨Z1049,(R (R Z5484 u45 45) u117 117),Z1049,Z1049⟩,⟨Z1963,(R Z6256 u28 28),Z1963,Z1963⟩,⟨Z3335,(R Z7169 u108 108),Z3335,Z3335⟩,(R Z4667 u48 48)⟩⟩,⟨⟨⟨Z289,(R (R Z4882 u45 45) u127 127),Z289,Z289⟩,⟨(R Z1282 u90 90),(R (R Z5631 u45 45) u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R Z2423 u43 43) u45 45) u48 48),(R Z6588 u108 108),(R (R (R Z2423 u43 43) u45 45) u48 48),(R (R (R Z2423 u43 43) u45 45) u48 48)⟩,⟨Z3647,Z7387,Z3647,Z3647⟩⟩,⟨⟨Z546,(R Z5296 u48 48),Z546,Z546⟩,⟨Z1580,(R (R (R Z5761 u42 42) u45 45) u48 48),Z1580,Z1580⟩,⟨Z2695,Z6934,Z2695,Z2695⟩,⟨Z3983,(R Z7596 u28 28),Z3983,Z3983⟩⟩,⟨⟨(R u1 Z817 1),(R Z5406 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1760,Z6058,Z1760,Z1760⟩,⟨(R u57 Z3033 57),Z7075,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4408 u117 117),(R Z7791 u108 108),(R Z4408 u117 117),(R Z4408 u117 117)⟩⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5511 u42 42),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z6326,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3427,(R (R Z7217 u28 28) u75 75),Z3427,Z3427⟩,(R Z4768 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4800,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1139 7),(R Z5549 u42 42),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2071,(R Z6394 u52 52),Z2071,Z2071⟩,⟨Z3515,(R Z7258 u75 75),Z3515,Z3515⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z5208,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1390 u75 75),(R (R Z5662 u38 38) u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u57 Z2518 57),(R Z6682 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3754,(R (R Z7449 u28 28) u108 108),Z3754,Z3754⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z5332 u45 45) u90 90),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1641,(R (R Z5817 u45 45) u48 48),Z1641,Z1641⟩,⟨(R u56 Z2828 56),Z6986,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z4235,Z7677,Z4235,Z4235⟩⟩,⟨⟨Z897,Z5437,Z897,Z897⟩,⟨Z1829,(R Z6156 u108 108),Z1829,Z1829⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7103 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4529 u38 38)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4824,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1175 71),(R Z5577 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6452,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3570,(R Z7297 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z369 71),(R Z5237 u42 42),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5692 u48 48) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2598,Z6889,Z2598,Z2598⟩,⟨Z3806,(R Z7491 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5353 u42 42) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),(R (R Z5839 u48 48) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2946 57),Z7026,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4287 u48 48) u90 90),(R Z7721 u52 52),(R (R Z4287 u48 48) u90 90),(R (R Z4287 u48 48) u90 90)⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5460 u38 38) u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1899,(R Z6212 u75 75),Z1899,Z1899⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7141 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R (R Z4623 u45 45) u48 48)⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u84 84),(R Z4857 u38 38),(R (R u68 (R Z192 u67 67) 68) u84 84),(R (R u68 (R Z192 u67 67) 68) u84 84)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5609 u42 42) u45 45),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R (R Z2264 u42 42) u43 43) u48 48),(R Z6536 u28 28),(R (R (R Z2264 u42 42) u43 43) u48 48),(R (R (R Z2264 u42 42) u43 43) u48 48)⟩,⟨Z3616,Z7347,Z3616,Z3616⟩⟩,⟨⟨Z470,(R (R Z5269 u42 42) u45 45),Z470,Z470⟩,⟨(R u126 Z1541 126),(R (R Z5732 u38 38) u48 48),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2647,(R Z6906 u75 75),Z2647,Z2647⟩,⟨Z3862,(R Z7568 u28 28),Z3862,Z3862⟩⟩,⟨⟨Z790,(R (R (R Z5390 u45 45) u48 48) u90 90),Z790,Z790⟩,⟨Z1743,Z6030,Z1743,Z1743⟩,⟨(R u121 Z2962 121),Z7059,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4356 u117 117),(R (R Z7763 u28 28) u108 108),(R Z4356 u117 117),(R Z4356 u117 117)⟩⟩,⟨⟨(R Z1073 u117 117),(R Z5492 u48 48),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1974 u110 110),Z6276,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3373,(R (R Z7184 u75 75) u108 108),Z3373,Z3373⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨Z296,Z4892,Z296,Z296⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5636 u48 48),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2429,(R Z6614 u108 108),Z2429,Z2429⟩,⟨Z3663,Z7400,Z3663,Z3663⟩⟩,⟨⟨Z559,(R Z5306 u127 127),Z559,Z559⟩,⟨Z1590,(R (R Z5766 u42 42) u45 45),Z1590,Z1590⟩,⟨(R (R Z2714 u84 84) u120 120),Z6938,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z4003,(R Z7619 u108 108),Z4003,Z4003⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z6080,Z1765,Z1765⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7080 u52 52),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,⟨(R Z4420 u127 127),(R Z7821 u52 52),(R Z4420 u127 127),(R Z4420 u127 127)⟩⟩,⟨⟨Z1109,Z5519,Z1109,Z1109⟩,⟨(R u71 Z2012 71),(R Z6342 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3443,(R (R Z7234 u75 75) u108 108),Z3443,Z3443⟩,(R Z4776 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4786 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1119,(R Z5525 u48 48),Z1119,Z1119⟩,⟨(R u71 Z2021 71),Z6358,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3469,(R Z7241 u75 75),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z317 7),(R Z5193 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1360,(R Z5643 u117 117),Z1360,Z1360⟩,⟨(R Z2451 u127 127),(R Z6638 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3690,Z7417,Z3690,Z3690⟩⟩,⟨⟨(R u68 Z589 68),(R Z5315 u90 90),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1604 u127 127),(R (R Z5772 u42 42) u48 48),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2735,(R Z6944 u52 52),Z2735,Z2735⟩,⟨(R Z4191 u90 90),(R Z7641 u52 52),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5423 u45 45),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1793 107),Z6108,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7087,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R Z4432 u42 42),(R Z7832 u52 52),(R Z4432 u42 42),(R Z4432 u42 42)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4809 u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1148 7),(R (R Z5562 u45 45) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2080 u120 120),(R Z6412 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3525,(R Z7264 u75 75),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z342 7),(R Z5214 u45 45),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1427,(R Z5670 u42 42),Z1427,Z1427⟩,⟨(R u121 Z2548 121),(R (R Z6696 u52 52) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3776,Z7462,Z3776,Z3776⟩⟩,⟨⟨(R u14 Z663 14),(R Z5340 u90 90),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1651,(R Z5823 u45 45),Z1651,Z1651⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6997 u28 28) u108 108),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R Z4251 u127 127),(R Z7689 u28 28),(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5443 u38 38),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u68 Z1851 68),(R Z6172 u75 75),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u126 Z3201 126),(R Z7116 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R Z4551 u38 38) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4830 u45 45),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u56 Z1191 56),(R Z5587 u38 38),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6476,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3593,Z7302,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z398 1),(R Z5246 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1484,(R (R Z5711 u38 38) u42 42),Z1484,Z1484⟩,⟨Z2610,Z6894,Z2610,Z2610⟩,⟨Z3828,(R Z7510 u52 52),Z3828,Z3828⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5365 u38 38) u45 45) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1700 65),(R (R Z5848 u48 48) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2951 121),(R Z7037 u75 75),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4295 u90 90),(R Z7735 u28 28),(R Z4295 u90 90),(R Z4295 u90 90)⟩⟩,⟨⟨(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R Z5468 u42 42),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52)⟩,⟨(R Z1922 u117 117),(R Z6232 u75 75),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3319,(R Z7159 u108 108),Z3319,Z3319⟩,(R Z4643 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4864 u42 42) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1245 57),(R Z5615 u42 42),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2334,(R (R Z6562 u28 28) u52 52),Z2334,Z2334⟩,⟨Z3632,Z7364,Z3632,Z3632⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5276 u42 42) u127 127),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1560,(R Z5741 u38 38),Z1560,Z1560⟩,⟨Z2658,(R Z6922 u28 28),Z2658,Z2658⟩,⟨Z3875,(R Z7589 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R Z805 u78 78),(R (R (R Z5396 u45 45) u90 90) u127 127),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1752,Z6042,Z1752,Z1752⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7064 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4391 u45 45),Z7776,(R Z4391 u45 45),(R Z4391 u45 45)⟩⟩,⟨⟨Z1079,(R Z5499 u117 117),Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z6294,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3386,(R (R Z7200 u52 52) u75 75),Z3386,Z3386⟩,Z4703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4792 u48 48) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1126,(R Z5536 u38 38),Z1126,Z1126⟩,⟨Z2030,Z6368,Z2030,Z2030⟩,⟨Z3473,(R (R Z7246 u52 52) u75 75),Z3473,Z3473⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5197 u38 38) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1368,(R (R Z5653 u38 38) u42 42),Z1368,Z1368⟩,⟨(R (R Z2502 u108 108) u110 110),Z6652,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3725,Z7436,Z3725,Z3725⟩⟩,⟨⟨Z644,(R (R Z5320 u48 48) u90 90),Z644,Z644⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5778 u42 42) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6961 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4200,Z7654,Z4200,Z4200⟩⟩,⟨⟨Z864,Z5429,Z864,Z864⟩,⟨(R u107 Z1805 107),Z6120,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z3115,Z7094,Z3115,Z3115⟩,⟨(R Z4467 u127 127),(R Z7839 u108 108),(R Z4467 u127 127),(R Z4467 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4815 u38 38),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1163 71),(R Z5567 u48 48),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2105 u42 42) u43 43) u45 45),Z6432,(R (R (R Z2105 u42 42) u43 43) u45 45),(R (R (R Z2105 u42 42) u43 43) u45 45)⟩,⟨Z3531,(R Z7282 u75 75),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z362 71),Z5222,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5682 u45 45),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6710 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3784,(R Z7475 u108 108),Z3784,Z3784⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),(R (R Z5345 u48 48) u90 90),(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨Z1656,(R (R Z5828 u45 45) u117 117),Z1656,Z1656⟩,⟨(R (R Z2877 u117 117) u127 127),Z7010,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4263 u90 90),(R (R Z7695 u28 28) u52 52),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩,⟨⟨(R u20 Z926 20),Z5448,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u68 Z1860 68),(R Z6180 u75 75),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u126 Z3208 126),Z7123,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4571 u42 42)⟩⟩,⟨⟨⟨(R u68 Z178 68),(R Z4837 u127 127),(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5594 u117 117),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6496 u28 28),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3609,(R Z7316 u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z430 65),(R Z5257 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1495,(R (R (R Z5716 u38 38) u42 42) u127 127),Z1495,Z1495⟩,⟨Z2632,Z6898,Z2632,Z2632⟩,⟨Z3833,(R Z7522 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5374 u42 42) u45 45) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,(R Z5858 u117 117),Z1712,Z1712⟩,⟨(R u121 Z2955 121),(R Z7044 u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4311 u90 90) u127 127),(R (R Z7746 u28 28) u52 52),(R (R Z4311 u90 90) u127 127),(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨Z1044,(R (R Z5481 u45 45) u48 48),Z1044,Z1044⟩,⟨Z1956,Z6244,Z1956,Z1956⟩,⟨Z3326,(R Z7165 u52 52),Z3326,Z3326⟩,(R Z4649 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4877 u45 45),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5627 u45 45),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2346 u110 110),Z6580,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3642,Z7383,Z3642,Z3642⟩⟩,⟨⟨(R Z517 u43 43),(R Z5290 u45 45),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1574,(R (R Z5748 u38 38) u117 117),Z1574,Z1574⟩,⟨Z2663,Z6926,Z2663,Z2663⟩,⟨Z3883,(R (R Z7593 u28 28) u108 108),Z3883,Z3883⟩⟩,⟨⟨(R Z810 u78 78),(R (R Z5401 u48 48) u90 90),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1756,Z6052,Z1756,Z1756⟩,⟨(R u57 Z3022 57),(R Z7072 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4400,(R Z7785 u52 52),Z4400,Z4400⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5508 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z6308,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3422,(R (R Z7205 u28 28) u75 75),Z3422,Z3422⟩,(R (R Z4719 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4797 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1132 7),(R (R Z5543 u42 42) u45 45),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2058,Z6380,Z2058,Z2058⟩,⟨Z3509,(R (R (R Z7255 u28 28) u52 52) u75 75),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z330 71),(R Z5203 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1376,(R Z5658 u38 38),Z1376,Z1376⟩,⟨Z2507,Z6672,Z2507,Z2507⟩,⟨Z3732,(R Z7440 u108 108),Z3732,Z3732⟩⟩,⟨⟨(R Z650 u78 78),(R Z5327 u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1637,(R (R Z5784 u42 42) u117 117),Z1637,Z1637⟩,⟨Z2825,(R Z6978 u108 108),Z2825,Z2825⟩,⟨(R Z4227 u48 48),Z7673,(R Z4227 u48 48),(R Z4227 u48 48)⟩⟩,⟨⟨(R u20 Z877 20),(R Z5433 u42 42),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1819,Z6136,Z1819,Z1819⟩,⟨(R Z3121 u108 108),Z7100,(R Z3121 u108 108),(R Z3121 u108 108)⟩,⟨(R Z4484 u45 45),(R (R Z7851 u52 52) u108 108),(R Z4484 u45 45),(R Z4484 u45 45)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4820,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u71 Z1171 71),(R Z5573 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),(R Z6444 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3566,(R (R Z7292 u52 52) u75 75),Z3566,Z3566⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z5231 u117 117),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1447,(R Z5688 u48 48),Z1447,Z1447⟩,⟨Z2589,Z6886,Z2589,Z2589⟩,⟨Z3801,(R Z7485 u108 108),Z3801,Z3801⟩⟩,⟨⟨(R u7 Z713 7),(R Z5350 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),(R (R (R Z5834 u45 45) u117 117) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7023 u108 108),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,⟨(R (R Z4276 u42 42) u90 90),(R Z7716 u52 52),(R (R Z4276 u42 42) u90 90),(R (R Z4276 u42 42) u90 90)⟩⟩,⟨⟨Z961,(R (R Z5456 u38 38) u45 45),Z961,Z961⟩,⟨(R Z1894 u38 38),(R (R Z6196 u28 28) u75 75),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7135 u28 28) u52 52),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4584 u42 42)⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),(R Z4848 u127 127),(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨(R Z1229 u84 84),(R Z5602 u38 38),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R Z6518 u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3613,(R Z7328 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u14 Z446 14),(R Z5262 u38 38),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1499,(R (R (R Z5728 u38 38) u45 45) u117 117),Z1499,Z1499⟩,⟨Z2642,(R Z6902 u75 75),Z2642,Z2642⟩,⟨Z3859,(R Z7535 u108 108),Z3859,Z3859⟩⟩,⟨⟨(R u14 Z770 14),(R (R (R Z5378 u42 42) u90 90) u117 117),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5865 u117 117) u127 127),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u121 Z2959 121),Z7055,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4340 u45 45),(R (R Z7755 u28 28) u108 108),(R Z4340 u45 45),(R Z4340 u45 45)⟩⟩,⟨⟨Z1054,(R Z5486 u45 45),Z1054,Z1054⟩,⟨Z1966,Z6260,Z1966,Z1966⟩,⟨Z3337,(R Z7172 u52 52),Z3337,Z3337⟩,(R Z4668 u48 48)⟩⟩,⟨⟨⟨Z292,(R Z4887 u48 48),Z292,Z292⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5632 u48 48),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2425 u45 45) u48 48),Z6592,(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3649,(R Z7392 u108 108),Z3649,Z3649⟩⟩,⟨⟨Z547,(R (R Z5297 u48 48) u127 127),Z547,Z547⟩,⟨Z1581,(R (R Z5762 u42 42) u45 45),Z1581,Z1581⟩,⟨Z2700,Z6935,Z2700,Z2700⟩,⟨Z3996,Z7599,Z3996,Z3996⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5407 u90 90) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,Z6060,Z1761,Z1761⟩,⟨(R u121 Z3046 121),Z7076,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4415,(R (R Z7792 u52 52) u108 108),Z4415,Z4415⟩⟩,⟨⟨Z1103,(R Z5513 u45 45),Z1103,Z1103⟩,⟨(R u7 Z1997 7),Z6328,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3428,(R Z7221 u75 75),Z3428,Z3428⟩,Z4771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4801,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1141 7),(R (R Z5550 u42 42) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2074,Z6400,Z2074,Z2074⟩,⟨Z3519,(R Z7259 u75 75),Z3519,Z3519⟩⟩,⟨⟨Z334,Z5209,Z334,Z334⟩,⟨(R Z1391 u75 75),(R (R Z5664 u42 42) u45 45),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u121 Z2535 121),(R Z6684 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3756,(R (R Z7451 u28 28) u52 52),Z3756,Z3756⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R (R Z5333 u48 48) u90 90),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1643,(R (R Z5818 u45 45) u48 48),Z1643,Z1643⟩,⟨(R u56 Z2830 56),(R Z6988 u108 108),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨(R Z4239 u117 117),(R Z7680 u52 52),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨Z909,Z5438,Z909,Z909⟩,⟨Z1845,Z6160,Z1845,Z1845⟩,⟨(R u126 Z3195 126),Z7106,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4535 u38 38)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4825 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1177,(R Z5580 u127 127),Z1177,Z1177⟩,⟨(R u121 Z2126 121),(R Z6456 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3572,Z7298,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z370 71),(R Z5239 u45 45),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5698 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2602,Z6890,Z2602,Z2602⟩,⟨Z3809,Z7495,Z3809,Z3809⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5356 u48 48) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),(R Z5841 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2947 57),(R Z7029 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4288 u48 48) u90 90),(R Z7725 u52 52),(R (R Z4288 u48 48) u90 90),(R (R Z4288 u48 48) u90 90)⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5463 u38 38) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1902,(R (R Z6218 u75 75) u108 108),Z1902,Z1902⟩,⟨(R u126 Z3302 126),(R Z7143 u52 52),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z4624 u45 45) u48 48)⟩⟩,⟨⟨⟨Z194,(R (R Z4860 u42 42) u45 45),Z194,Z194⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5610 u42 42) u48 48),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R (R Z2265 u42 42) u43 43) u48 48),(R Z6546 u28 28),(R (R (R Z2265 u42 42) u43 43) u48 48),(R (R (R Z2265 u42 42) u43 43) u48 48)⟩,⟨Z3617,(R Z7349 u108 108),Z3617,Z3617⟩⟩,⟨⟨Z481,(R (R Z5270 u42 42) u48 48),Z481,Z481⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R (R Z5734 u38 38) u48 48) u117 117),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2649,(R Z6911 u75 75),Z2649,Z2649⟩,⟨Z3863,Z7572,Z3863,Z3863⟩⟩,⟨⟨Z791,(R (R Z5391 u45 45) u90 90),Z791,Z791⟩,⟨Z1744,Z6032,Z1744,Z1744⟩,⟨(R u121 Z2963 121),Z7060,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4364,(R (R (R Z7764 u28 28) u52 52) u108 108),Z4364,Z4364⟩⟩,⟨⟨(R Z1074 u117 117),(R (R Z5493 u48 48) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1975 u110 110),(R Z6280 u108 108),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3375,(R (R Z7186 u52 52) u75 75),Z3375,Z3375⟩,Z4687⟩⟩,⟨⟨⟨(R Z298 u78 78),(R Z4893 u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5637 u48 48) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2432 107),(R Z6622 u52 52),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3665,Z7405,Z3665,Z3665⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z5308 u117 117),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1591,(R (R (R Z5767 u42 42) u45 45) u127 127),Z1591,Z1591⟩,⟨(R (R Z2715 u84 84) u120 120),Z6939,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z4004,Z7620,Z4004,Z4004⟩⟩,⟨⟨(R u65 Z845 65),Z5418,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1787 u43 43),Z6092,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z3059 121),Z7081,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4421,Z7822,Z4421,Z4421⟩⟩,⟨⟨Z1110,(R Z5520 u127 127),Z1110,Z1110⟩,⟨(R u71 Z2013 71),(R Z6344 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3445,(R (R Z7236 u52 52) u75 75),Z3445,Z3445⟩,Z4778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28840 ok28840)
