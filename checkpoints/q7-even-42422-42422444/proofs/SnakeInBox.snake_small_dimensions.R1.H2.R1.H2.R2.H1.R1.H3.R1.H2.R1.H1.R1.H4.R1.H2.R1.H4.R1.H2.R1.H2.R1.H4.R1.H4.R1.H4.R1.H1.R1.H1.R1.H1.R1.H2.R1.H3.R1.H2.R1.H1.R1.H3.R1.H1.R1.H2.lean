import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s30800 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12483387450) (lf 57349) (lf 57349)) (node (lf 26940786647049) (lf 136354072559706) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449747535) (lf 134700107235348) (lf 7449747535) (lf 7449747535)) (node (lf 8523817079) (lf 765696601867108374) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269899) (lf 116557561364532) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 8412616112101741101100) (lf 1450033) (lf 1450033)) (node (lf 66526426865689) (lf 666609712007053320) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211535) (lf 84668301574170) (lf 3211535) (lf 3211535))) (node (node (lf 46732801122323) (lf 116558433779736) (lf 46732801122323) (lf 46732801122323)) (node (lf 69823350956063) (lf 7822320309438543102010) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690018385) (lf 96762392346632) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277119) (lf 1071957877524906022) (lf 3277119) (lf 3277119))) (node (node (lf 14966579355) (lf 11543248940) (lf 14966579355) (lf 14966579355)) (node (lf 43435608825923) (lf 9371954907919625748556) (lf 43435608825923) (lf 43435608825923)) (node (lf 2040009) (lf 7010555458514021908492) (lf 2040009) (lf 2040009)) (node (lf 3359079) (lf 130849266401360) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597573) (lf 14630469643) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 1035922479140667432) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 134700509888538) (lf 53331750395977) (lf 53331750395977)) (node (lf 1711434936395595868) (lf 909820588183601174) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 385041) (lf 1116994971498381370) (lf 385041) (lf 385041)) (node (lf 1466515) (lf 9150611975841031946284) (lf 1466515) (lf 1466515)) (node (lf 122610379350171) (lf 909808493555515400) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522841) (lf 101165807829024) (lf 3522841) (lf 3522841))) (node (node (lf 1252017190627065862) (lf 8043555118842196099096) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 175926222913568) (lf 1008916274136809536) (lf 175926222913568) (lf 175926222913568)) (node (lf 140752589652128) (lf 108857557303304) (lf 140752589652128) (lf 140752589652128)) (node (lf 3227975) (lf 999900283755282474) (lf 3227975) (lf 3227975))) (node (node (lf 123156108132496) (lf 15033172020) (lf 123156108132496) (lf 123156108132496)) (node (lf 40136939708425) (lf 9372062998708729348180) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438291535) (lf 693635708220522516) (lf 69826438291535) (lf 69826438291535)) (lf 3375481))) (node (node (node (lf 2483134469) (lf 17046790270) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 1035937872303685672) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728659) (lf 134702523793446) (lf 1728659) (lf 1728659)) (node (lf 140754603065566) (lf 111056043720726) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 1433735) (lf 1144024264971190283) (lf 1433735) (lf 1433735)) (node (lf 12752142502) (lf 139646432968756) (lf 12752142502) (lf 12752142502)) (node (lf 15101305051) (lf 909811792090447880) (lf 15101305051) (lf 15101305051)) (node (lf 3309863) (lf 7453250307880231714852) (lf 3309863) (lf 3309863))) (node (node (lf 10738671764) (lf 954846689523925016) (lf 10738671764) (lf 10738671764)) (node (lf 42336097181763) (lf 8265060189303468556360) (lf 42336097181763) (lf 42336097181763)) (node (lf 59930162274341) (lf 7010429357724455305228) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375445) (lf 909823887121399856) (lf 3375445) (lf 3375445))) (node (node (lf 12013887651) (lf 13690830912) (lf 12013887651) (lf 12013887651)) (node (lf 13893214411) (lf 16441851912) (lf 13893214411) (lf 13893214411)) (node (lf 17114718415) (lf 828750302298767380) (lf 17114718415) (lf 17114718415)) (lf 3359103))) (node (node (node (lf 581639) (lf 136348502523944) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 918828887084269612) (lf 3154468903) (lf 3154468903)) (node (lf 1098999269653364932) (lf 16443179096) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3350935) (lf 828755800259641370) (lf 3350935) (lf 3350935))) (node (node (lf 5436219409) (lf 1026940568519524363) (lf 5436219409) (lf 5436219409)) (node (lf 105015911276715) (lf 1008922871206674484) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202833862875) (lf 891803990382395400) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211569) (lf 909817290051633188) (lf 3211569) (lf 3211569))) (node (node (lf 8043618172539877081226) (lf 9150593950447406153752) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 117111747322053) (lf 9150593976835685220424) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007367) (lf 7453178237092054122508) (lf 15504007367) (lf 15504007367)) (node (lf 3244383) (lf 891817185193279550) (lf 3244383) (lf 3244383))) (node (node (lf 125355399856260) (lf 116561923440716) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928820162573) (lf 134699569823756) (lf 59928820162573) (lf 59928820162573)) (node (lf 111830139851395718072385586) (lf 792714904183635988) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1035911486239457304)))) (node (node (node (node (lf 548869) (lf 13422362631) (lf 548869) (lf 548869)) (node (lf 90067113590792198824411146) (lf 136354475212896) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 134701314785302) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583256) (lf 891800691847462934) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 9887652990688889487364) (lf 126450682724359) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11215841098488869093392) (lf 8265060173910305767468) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426767385) (lf 891789696731021320) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326223) (lf 7453223284083444187168) (lf 3326223) (lf 3326223))) (node (node (lf 10182981044251920580612) (lf 126454038577176) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819325103) (lf 8486403096093294919738) (lf 12819325103) (lf 12819325103)) (node (lf 53332287299617) (lf 12348686344) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375425) (lf 882796792335859750) (lf 3375425) (lf 3375425))) (node (node (lf 35736342749209) (lf 119858310889516) (lf 35736342749209) (lf 35736342749209)) (node (lf 98531217785703672605851654) (lf 9371981929517390020684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040681643) (lf 882806691430170636) (lf 16040681643) (lf 16040681643)) (lf 3244397))) (node (node (node (lf 1204363) (lf 15033524320) (lf 1204363) (lf 1204363)) (node (lf 59926403964941) (lf 4295393320) (lf 59926403964941) (lf 59926403964941)) (node (lf 12396644407632502292496) (lf 1103490771094913056) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007261) (lf 855780690384781334) (lf 2007261) (lf 2007261))) (node (node (lf 647199) (lf 112159514787904) (lf 647199) (lf 647199)) (node (lf 1387172460461703204) (lf 900822184887795764) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 120410684874907) (lf 91262015422472) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 882793493264105504) (lf 3277083) (lf 3277083))) (node (node (lf 48929945346069) (lf 837753097467363352) (lf 48929945346069) (lf 48929945346069)) (node (lf 5033746499) (lf 954875276826345536) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 1071967769371164680) (lf 6913024035) (lf 6913024035)) (node (lf 3424585) (lf 909820589123387434) (lf 3424585) (lf 3424585))) (node (node (lf 2617548835) (lf 17046683700) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 9371954915616207143002) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503584176538181550126) (lf 855765297221779476) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3473785))) (node (node (node (lf 4630814725) (lf 102258474024971) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511117) (lf 1026937269984591912) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972369429) (lf 134701315194918) (lf 48933972369429) (lf 48933972369429)) (node (lf 17249067257) (lf 5906235414) (lf 17249067257) (lf 17249067257))) (node (node (lf 1695919) (lf 1008922873824018516) (lf 1695919) (lf 1695919)) (node (lf 34638576115739) (lf 1008916274136809524) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305037) (lf 909815090625380360) (lf 15101305037) (lf 15101305037)) (node (lf 3522857) (lf 7010555471708161441828) (lf 3522857) (lf 3522857))) (node (node (lf 1269787) (lf 8412616101106624823320) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 8043735289215570313288) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076771388835266596) (lf 666609716033650700) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490133) (lf 96762929479728) (lf 3490133) (lf 3490133))) (node (node (lf 55528894275619) (lf 15301640256) (lf 55528894275619) (lf 55528894275619)) (node (lf 14698537163) (lf 134701314785288) (lf 14698537163) (lf 14698537163)) (node (lf 2105521) (lf 828752501322055700) (lf 2105521) (lf 2105521)) (lf 3506559))) (node (node (node (lf 40134926016521) (lf 837764092583575563) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449468967) (lf 1116987273641361452) (lf 7449468967) (lf 7449468967)) (node (lf 1098999269653250196) (lf 134702925807678) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3178761) (lf 792718202718519322) (lf 3178761) (lf 3178761))) (node (node (lf 96767761850508) (lf 1035953267681312868) (lf 96767761850508) (lf 96767761850508)) (node (lf 855787295844221098) (lf 1144030862041055284) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 140202833862863) (lf 792726996127137800) (lf 140202833862863) (lf 140202833862863)) (node (lf 3391797) (lf 828755801064947750) (lf 3391797) (lf 3391797))) (node (node (lf 4228128799) (lf 524328) (lf 4228128799) (lf 4228128799)) (node (lf 117111478853765) (lf 9150620998433449492552) (lf 117111478853765) (lf 117111478853765)) (node (lf 15503777959) (lf 6272631652368769122316) (lf 15503777959) (lf 15503777959)) (node (lf 3375457) (lf 8191264200311683235902) (lf 3375457) (lf 3375457))) (node (node (lf 56628003282983) (lf 126457528238156) (lf 56628003282983) (lf 56628003282983)) (node (lf 112713566560397) (lf 134702523580428) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 101165002588180) (lf 1859795) (lf 1859795)) (lf 1105960)))) (node (node (node (node (lf 286739) (lf 13690830855) (lf 286739) (lf 286739)) (node (lf 102816082665643) (lf 139653278580836) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714443) (lf 134702925594646) (lf 16040714443) (lf 16040714443)) (node (lf 140754200461496) (lf 882795691481792534) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 112709673787525) (lf 139646432870411) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318457409680) (lf 8412670155297269645356) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232909905947) (lf 81365337014280) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162391) (lf 7453232291282698944544) (lf 3162391) (lf 3162391))) (node (node (lf 116558434312338) (lf 83566373699608) (lf 116558434312338) (lf 116558434312338)) (node (lf 140200551866527) (lf 9150503897146556252218) (lf 140200551866527) (lf 140200551866527)) (node (lf 12986944727638820388896) (lf 104458973855752) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522881) (lf 909818390100131878) (lf 3522881) (lf 3522881))) (node (node (lf 10625612834976808763408) (lf 136350985551916) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13893181639) (lf 9371927890719907987540) (lf 13893181639) (lf 13893181639)) (node (lf 15973564586) (lf 855760900383555596) (lf 15973564586) (lf 15973564586)) (lf 3309935))) (node (node (node (lf 1597603) (lf 15435874315) (lf 1597603) (lf 1597603)) (node (lf 11068532859376786292772) (lf 139646432870440) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107603027) (lf 134702523777060) (lf 6107603027) (lf 6107603027)) (node (lf 2089087) (lf 111063023042582) (lf 2089087) (lf 2089087))) (node (node (lf 1187975) (lf 954873081225707592) (lf 1187975) (lf 1187975)) (node (lf 12819308723) (lf 1008908577555300404) (lf 12819308723) (lf 12819308723)) (node (lf 990912328639266970) (lf 108856348950536) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277089) (lf 909815091565248544) (lf 3277089) (lf 3277089))) (node (node (lf 18143619751945) (lf 1008889885857579032) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235326147) (lf 1008922871206674496) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 666609712141336588) (lf 15369789603) (lf 15369789603)) (node (lf 3244363) (lf 7453340386469849055280) (lf 3244363) (lf 3244363))) (node (node (lf 3422871587) (lf 116560715481146) (lf 3422871587) (lf 3422871587)) (node (lf 12101460473106039095364) (lf 9371972933313251541088) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1958063) (lf 6125012668180596998164) (lf 1958063) (lf 1958063)) (lf 3219847))) (node (node (node (lf 11074183301) (lf 112155286634507) (lf 11074183301) (lf 11074183301)) (node (lf 846773498580123788) (lf 1144034160575987752) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 48933972254741) (lf 909823889604427824) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249018081) (lf 7453205266386399789082) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214731789) (lf 1035944471588290644) (lf 2214731789) (lf 2214731789)) (node (lf 11585104751532957909018) (lf 1144024264971190324) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690034767) (lf 101166075904008) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260715) (lf 909828290805055524) (lf 3260715) (lf 3260715))) (node (node (lf 10404369013426501148682) (lf 8265060162915189489688) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 97926090784102505085681668) (lf 9150539933640156676168) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 125909316706469) (lf 738667307118805004) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277145) (lf 107764488208452) (lf 3277145) (lf 3277145))) (node (node (lf 55528894341157) (lf 112163608428616) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921925) (lf 134702925594632) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 828753600833699860) (lf 974931) (lf 974931)) (lf 10200743947))) (node (node (node (lf 79791760605864921497911300) (lf 981879282806915083) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819243183) (lf 9150422824656682041388) (lf 12819243183) (lf 12819243183)) (node (lf 1720518) (lf 134703328460868) (lf 1720518) (lf 1720518)) (node (lf 3293449) (lf 7453340374375221149722) (lf 3293449) (lf 3293449))) (node (node (lf 1812127763) (lf 1144040758250029158) (lf 1812127763) (lf 1812127763)) (node (lf 855786745484361882) (lf 1144034160575987764) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967070879) (lf 93463857414152) (lf 14967070879) (lf 14967070879)) (node (lf 3522869) (lf 7453277330577507614758) (lf 3522869) (lf 3522869))) (node (node (lf 6375596059) (lf 14630469672) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 8486457149184428113996) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 738667310608580620) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 891820484265033796) (lf 3514795) (lf 3514795))) (node (node (lf 10847144907794660253702) (lf 123159530176596) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 112713499443340) (lf 1103512759985618956) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007157) (lf 882786896731209748) (lf 2007157) (lf 2007157)) (lf 11543085067)))) (node (node (node (node (lf 1106053) (lf 14228185172) (lf 1106053) (lf 1106053)) (node (lf 11745452195) (lf 837764092583575592) (lf 11745452195) (lf 11745452195)) (node (lf 1071978770998051014) (lf 134706147213334) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1007725) (lf 909818389160312854) (lf 1007725) (lf 1007725))) (node (node (lf 918813498284261508) (lf 981886979388424203) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3557187603) (lf 8412724198492798189612) (lf 3557187603) (lf 3557187603)) (node (lf 104576584825608357357895706) (lf 747678904554258440) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293463) (lf 7305703374689027883040) (lf 3293463) (lf 3293463))) (node (node (lf 10256524826167014998022) (lf 1116976278524985368) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35738356162593) (lf 8486484160886587736122) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709958095008) (lf 107757508788232) (lf 123709958095008) (lf 123709958095008)) (node (lf 3227973) (lf 792726998274670634) (lf 3227973) (lf 3227973))) (node (node (lf 123705863905425) (lf 13422362676) (lf 123705863905425) (lf 123705863905425)) (node (lf 8486430125394151096454) (lf 8486529211176512684116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693613) (lf 891789697939456012) (lf 7315693613) (lf 7315693613)) (lf 3391859))) (node (node (node (lf 1409359877) (lf 16643981323) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292645) (lf 1026922976333217832) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 134701180911652) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544902398014) (lf 909834881834975254) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302667) (lf 1008916274136809483) (lf 1302667) (lf 1302667)) (node (lf 104465954128038) (lf 116553870213172) (lf 104465954128038) (lf 104465954128038)) (node (lf 6241869901) (lf 122052099096584) (lf 6241869901) (lf 6241869901)) (node (lf 3162407) (lf 747687704002871332) (lf 3162407) (lf 3162407))) (node (node (lf 10330573015638421454868) (lf 1143997876691959832) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 14161633475) (lf 1117015860944044096) (lf 14161633475) (lf 14161633475)) (node (lf 1859779) (lf 6124985642184786214924) (lf 1859779) (lf 1859779)) (node (lf 3211601) (lf 882802289893998640) (lf 3211601) (lf 3211601))) (node (node (lf 15235063971) (lf 126456320278586) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 9371981942711529554020) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 7453178241490100633620) (lf 17114718383) (lf 17114718383)) (lf 3441021))) (node (node (node (lf 1105927) (lf 123154362794024) (lf 1105927) (lf 1105927)) (node (lf 3288719403) (lf 1144039658134208552) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726246480931749908) (lf 134701986283568) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3227907) (lf 7010510430214329516058) (lf 3227907) (lf 3227907))) (node (node (lf 3288473609) (lf 1144030862041055243) (lf 3288473609) (lf 3288473609)) (node (lf 105016045559979) (lf 1035940071326974004) (lf 105016045559979) (lf 105016045559979)) (node (lf 12913153249393756454942) (lf 90165322481672) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440941) (lf 7305793448880598712356) (lf 3440941) (lf 3440941))) (node (node (lf 837756402512576650) (lf 9150539907251877609496) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125907571876035) (lf 9150566955237920948296) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808136231) (lf 76971182833676) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440987) (lf 12348751952) (lf 3440987) (lf 3440987))) (node (node (lf 125905692565637) (lf 125357748158536) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 16442327048) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007667) (lf 7453250299084138692628) (lf 1007667) (lf 1007667)) (lf 900803497418096664))) (node (node (node (lf 221195) (lf 1144008871808172043) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 1144008871808335916) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 111058526797898) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244301) (lf 909811792493494298) (lf 3244301) (lf 3244301))) (node (node (lf 12013756563) (lf 102264782405656) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244527) (lf 1117018059967332404) (lf 35738356244527) (lf 35738356244527)) (node (lf 9371954918371161129118) (lf 855780690384781320) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3506491) (lf 909828290939273254) (lf 3506491) (lf 3506491))) (node (node (lf 10805829787) (lf 16643981352) (lf 10805829787) (lf 10805829787)) (node (lf 8412670170696942895236) (lf 9150566957436944203852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892553) (lf 747674509326467084) (lf 1892553) (lf 1892553)) (node (lf 3424613) (lf 909835981749305414) (lf 3424613) (lf 3424613))) (node (node (lf 1035923583015338118) (lf 139652204838996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 1103478675661520916) (lf 1695823) (lf 1695823)) (node (lf 958517) (lf 909808494495481876) (lf 958517) (lf 958517)) (lf 1138740))))) (node (node (node (node (node (lf 90117) (lf 1105984) (lf 90117) (lf 90117)) (node (lf 1333091880732508196) (lf 139652607492186) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5302214727) (lf 134700509380630) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 909811792090447894) (lf 8121147495) (lf 8121147495))) (node (node (lf 1400971) (lf 119852807651339) (lf 1400971) (lf 1400971)) (node (lf 35737416622121) (lf 9150485875051465343020) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526963769417) (lf 738667307118723080) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 1071941381092212762) (lf 3244303) (lf 3244303))) (node (node (lf 46732801155093) (lf 119856968712216) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823216705567) (lf 8043681238323460374586) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332689952801) (lf 96762929217544) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309887) (lf 7453340380972290916390) (lf 3309887) (lf 3309887))) (node (node (lf 14966841503) (lf 109962706092076) (lf 14966841503) (lf 14966841503)) (node (lf 56629748359235) (lf 8486529206778466173004) (lf 56629748359235) (lf 56629748359235)) (node (lf 136354878750920) (lf 7453277316283856453644) (lf 136354878750920) (lf 136354878750920)) (lf 3424615))) (node (node (node (lf 1204359) (lf 15033171975) (lf 1204359) (lf 1204359)) (node (lf 26941055131685) (lf 1116987273641295912) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750363153) (lf 1103472079396962336) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105589) (lf 93463857414166) (lf 2105589) (lf 2105589))) (node (node (lf 647185) (lf 1144016568389681163) (lf 647185) (lf 647185)) (node (lf 12550824099) (lf 9371972904725949218860) (lf 12550824099) (lf 12550824099)) (node (lf 121510733439179) (lf 81369229328392) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162395) (lf 101165807894560) (lf 3162395) (lf 3162395))) (node (node (lf 1253401) (lf 8264916047727113371672) (lf 1253401) (lf 1253401)) (node (lf 1597507) (lf 1026930672914726976) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 111056043720712) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 7453340383171314171946) (lf 3260743) (lf 3260743))) (node (node (lf 1008894837821472912) (lf 15301640244) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 48933703852103) (lf 8412724223781565628506) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438291503) (lf 720657306387398676) (lf 69826438291503) (lf 69826438291503)) (lf 3408249))) (node (node (node (lf 4630618117) (lf 9060122664) (lf 4630618117) (lf 4630618117)) (node (lf 103915460059277) (lf 954875276826345512) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569923) (lf 1103489671985922086) (lf 14698569923) (lf 14698569923)) (node (lf 140754603065534) (lf 111056580591638) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 1695879) (lf 981896874993221643) (lf 1695879) (lf 1695879)) (node (lf 16711622809) (lf 918844280247222324) (lf 16711622809) (lf 16711622809)) (node (lf 14832853205) (lf 84667764260872) (lf 14832853205) (lf 14832853205)) (node (lf 3375401) (lf 765702101975515172) (lf 3375401) (lf 3375401))) (node (node (lf 101165808427156) (lf 7527172385566955733016) (lf 101165808427156) (lf 101165808427156)) (node (lf 46734143692867) (lf 8412634141893413404744) (lf 46734143692867) (lf 46734143692867)) (node (lf 13134604257418382426180) (lf 7231790286609372577804) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3391829) (lf 909823887658270768) (lf 3391829) (lf 3391829))) (node (node (lf 15235113123) (lf 14227767360) (lf 15235113123) (lf 15235113123)) (node (lf 120410282221763) (lf 134700509380616) (lf 120410282221763) (lf 120410282221763)) (node (lf 2105583) (lf 7305631310497920057364) (lf 2105583) (lf 2105583)) (lf 3383707))) (node (node (node (lf 1368199) (lf 139647037456424) (lf 1368199) (lf 1368199)) (node (lf 4228243499) (lf 954857684640104492) (lf 4228243499) (lf 4228243499)) (node (lf 1098999269653364884) (lf 134706147819630) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3449251) (lf 7453250302382673575962) (lf 3449251) (lf 3449251))) (node (node (lf 10805715085) (lf 1026943867054456843) (lf 10805715085) (lf 10805715085)) (node (lf 105015911276699) (lf 1026937269984591924) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321423) (lf 909818389160312840) (lf 15101321423) (lf 15101321423)) (node (lf 3244337) (lf 909817290588504100) (lf 3244337) (lf 3244337))) (node (node (lf 1302559) (lf 11543085096) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 9371954905720602493000) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007335) (lf 693631314334793740) (lf 15504007335) (lf 15504007335)) (node (lf 3277151) (lf 891817185730150462) (lf 3277151) (lf 3277151))) (node (node (lf 1026915284114751620) (lf 119860458373196) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947140) (lf 1103469879031496716) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007267) (lf 891813891221798932) (lf 2007267) (lf 2007267)) (lf 1116976279532273688)))) (node (node (node (node (lf 155659) (lf 13422878792) (lf 155659) (lf 155659)) (node (lf 10994466657705893576714) (lf 139653010145376) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449862223) (lf 134701583253526) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161204) (lf 909815090625380374) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 9887797105876965343236) (lf 126452897726516) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11215908654132681310224) (lf 9150503889449974857772) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12691792317210304249880) (lf 909804095508938760) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3178773) (lf 738678305724858400) (lf 3178773) (lf 3178773))) (node (node (lf 117108257235091) (lf 136349643374616) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819325087) (lf 9150485882748046737466) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738600517712) (lf 12348751880) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408193) (lf 891803991053746214) (lf 3408193) (lf 3408193))) (node (node (lf 53330676293663) (lf 123156845821996) (lf 53330676293663) (lf 53330676293663)) (node (lf 12027736546106405347334) (lf 9372062994310682837068) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15235375275) (lf 909828289194442764) (lf 15235375275) (lf 15235375275)) (lf 3342701))) (node (node (node (lf 1335435) (lf 15301640199) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 116553870114856) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502259728) (lf 134700912476192) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007229) (lf 909823886718533654) (lf 2007229) (lf 2007229))) (node (node (lf 647215) (lf 116557292929088) (lf 647215) (lf 647215)) (node (lf 1387172460461703188) (lf 918836583665713204) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 999920078253867210) (lf 93461307113480) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178785) (lf 891800692518862880) (lf 3178785) (lf 3178785))) (node (node (lf 18143619768329) (lf 900803493190074392) (lf 18143619768329) (lf 18143619768329)) (node (lf 13356277955) (lf 1008918473160097856) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 5906235400) (lf 15504023779) (lf 15504023779)) (node (lf 3457353) (lf 93464394596394) (lf 3457353) (lf 3457353))) (node (node (lf 2885984291) (lf 12482773050) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 9371972930014716657754) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958119) (lf 909808493555531796) (lf 1958119) (lf 1958119)) (lf 3506553))) (node (node (node (lf 10000375941) (lf 9060220968) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 1117009263874179112) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132995625029) (lf 134701583630378) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105599) (lf 122052099637270) (lf 2105599) (lf 2105599))) (node (node (lf 7600842271574581133446) (lf 1026937272333533268) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638576050203) (lf 1026930672914726964) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832804045) (lf 87966836064264) (lf 14832804045) (lf 14832804045)) (node (lf 3162411) (lf 7453277329477995986980) (lf 3162411) (lf 3162411))) (node (node (lf 50031738740763) (lf 8486403077401597247512) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042054213) (lf 8265096218100487585864) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604257418382180388) (lf 666609716570521612) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3539285) (lf 909831590682116158) (lf 3539285) (lf 3539285))) (node (node (lf 29140078370853) (lf 15435874368) (lf 29140078370853) (lf 29140078370853)) (node (lf 14698504387) (lf 134701583253512) (lf 14698504387) (lf 14698504387)) (node (lf 17181819056) (lf 7305649324896429572116) (lf 17181819056) (lf 17181819056)) (lf 3539327))) (node (node (node (lf 40134926082057) (lf 900814488306286603) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449600047) (lf 1144008871808237612) (lf 7449600047) (lf 7449600047)) (node (lf 14967005383) (lf 1103490773510832196) (lf 14967005383) (lf 14967005383)) (node (lf 3211529) (lf 909828290133966874) (lf 3211529) (lf 3211529))) (node (node (lf 1204243) (lf 1144039658738401380) (lf 1204243) (lf 1204243)) (node (lf 855787295844221082) (lf 1008926169741606964) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862815) (lf 855777391849848840) (lf 140202833862815) (lf 140202833862815)) (node (lf 3424565) (lf 7453250308979743342630) (lf 3424565) (lf 3424565))) (node (node (lf 6375612447) (lf 13422362664) (lf 6375612447) (lf 6375612447)) (node (lf 125908377247941) (lf 9371981927318366765128) (lf 125908377247941) (lf 125908377247941)) (node (lf 127008828350631) (lf 7010501415318493364236) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408225) (lf 8781560010671462629438) (lf 3408225) (lf 3408225))) (node (node (lf 10846892702916925472774) (lf 136353133035596) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 121509793849485) (lf 1103490769752735756) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859763) (lf 999900282278887444) (lf 1859763) (lf 1859763)) (lf 327691)))) (node (node (node (node (lf 548883) (lf 13690830859) (lf 548883) (lf 548883)) (node (lf 11745468587) (lf 136354877866086) (lf 11745468587) (lf 11745468587)) (node (lf 14966972615) (lf 134703328296982) (lf 14966972615) (lf 14966972615)) (node (lf 1040507) (lf 909817289648668694) (lf 1040507) (lf 1040507))) (node (node (lf 112711552868493) (lf 918836583665713163) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 8486457131592242069548) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 693635708220506120) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 747685504442744864) (lf 3211543) (lf 3211543))) (node (node (lf 954846693886673028) (lf 900803493189976088) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 17114325167) (lf 8265096210403906191418) (lf 17114325167) (lf 17114325167)) (node (lf 123710025212065) (lf 104459510726664) (lf 123710025212065) (lf 123710025212065)) (node (lf 3547567) (lf 8781559997477323096102) (lf 3547567) (lf 3547567))) (node (node (lf 10625756950164884619280) (lf 139649520484396) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15503794375) (lf 8412724220483030745172) (lf 15503794375) (lf 15503794375)) (node (lf 15168258218) (lf 855760900920426508) (lf 15168258218) (lf 15168258218)) (lf 3342703))) (node (node (node (lf 7158066364012550996100) (lf 15436177510) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532859376786292748) (lf 900822184887795752) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6107586579) (lf 1103489671851704356) (lf 6107586579) (lf 6107586579)) (node (lf 69826438225983) (lf 12348751894) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302673) (lf 954873077803057163) (lf 1302673) (lf 1302673)) (node (lf 12416606375) (lf 1026922976333217844) (lf 12416606375) (lf 12416606375)) (node (lf 1810525) (lf 111055640641544) (lf 1810525) (lf 1810525)) (node (lf 3326241) (lf 8781559994178788212768) (lf 3326241) (lf 3326241))) (node (node (lf 48930482233365) (lf 1026904284635496472) (lf 48930482233365) (lf 48930482233365)) (node (lf 13624729795) (lf 1026937269984591936) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 5682263784414951669772) (lf 1892579) (lf 1892579)) (node (lf 3391821) (lf 855780692129726512) (lf 3391821) (lf 3391821))) (node (node (lf 11208532131) (lf 119859250413626) (lf 11208532131) (lf 11208532131)) (node (lf 12101460473106039078920) (lf 9371981940512506298464) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 17114718439) (lf 6493947549655459119124) (lf 17114718439) (lf 17114718439)) (lf 3375485))) (node (node (node (lf 13221666949) (lf 116553870016523) (lf 13221666949) (lf 13221666949)) (node (lf 846771849111306380) (lf 1026943867054456872) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974726248130400632900) (lf 1103492971191943216) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105569) (lf 7453223280784909303834) (lf 2105569) (lf 2105569))) (node (node (lf 3288473613) (lf 1035944471856726100) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751532957843482) (lf 954875276826345524) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825498701915) (lf 882795691481792520) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309867) (lf 101166076330020) (lf 3309867) (lf 3309867))) (node (node (lf 85232590957989897410068490) (lf 8265096191712208519192) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 97926681079912863791333380) (lf 9371900862525073948744) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 792710503452557324) (lf 15369543845) (lf 15369543845)) (node (lf 3342681) (lf 108863999836230) (lf 3342681) (lf 3342681))) (node (node (lf 55528894275589) (lf 116561655005256) (lf 55528894275589) (lf 55528894275589)) (node (lf 59928820162635) (lf 134703328296968) (lf 59928820162635) (lf 59928820162635)) (node (lf 974899) (lf 7453232284685629177876) (lf 974899) (lf 974899)) (lf 10201686040))) (node (node (node (lf 79791760605869320014209030) (lf 1008900880973791243) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 16040468655) (lf 954857684640202796) (lf 16040468655) (lf 16040468655)) (node (lf 1818822) (lf 1103512763743715396) (lf 1818822) (lf 1818822)) (node (lf 3326217) (lf 855768596964950042) (lf 3326217) (lf 3326217))) (node (node (lf 10403094675) (lf 10200875032) (lf 10403094675) (lf 10403094675)) (node (lf 12685107373) (lf 1026943867054456884) (lf 12685107373) (lf 12685107373)) (node (lf 140202699612367) (lf 93464394285064) (lf 140202699612367) (lf 140202699612367)) (node (lf 3359035) (lf 855785095410728998) (lf 3359035) (lf 3359035))) (node (node (lf 4228112407) (lf 15033172008) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172896167502018) (lf 9150539935839179931724) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16711999717) (lf 8781388846397831544844) (lf 16711999717) (lf 16711999717)) (node (lf 3539297) (lf 909834882237677636) (lf 3539297) (lf 3539297))) (node (node (lf 10847144907794593103878) (lf 125358553464916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120960038027404) (lf 134700106694676) (lf 120960038027404) (lf 120960038027404)) (node (lf 991349) (lf 891794095449096212) (lf 991349) (lf 991349)) (lf 425991)))) (node (node (node (node (lf 1138821) (lf 14227767307) (lf 1138821) (lf 1138821)) (node (lf 12550791339) (lf 94562295316520) (lf 12550791339) (lf 12550791339)) (node (lf 44535523156041) (lf 1103472078994309146) (lf 44535523156041) (lf 44535523156041)) (node (lf 1007709) (lf 91265370996758) (lf 1007709) (lf 1007709))) (node (node (lf 918828891648401546) (lf 1026922976333217803) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3959840803) (lf 8486511174787770613804) (lf 3959840803) (lf 3959840803)) (node (lf 104576584816600607743361050) (lf 101165002031112) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326231) (lf 7453277327278972731424) (lf 3326231) (lf 3326231))) (node (node (lf 10256524826167014998022) (lf 774702702281457688) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1441187619047604256) (lf 9150620990736868098106) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1153045214564941984) (lf 107758045659144) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3342661) (lf 792726998811541546) (lf 3342661) (lf 3342661))) (node (node (lf 88521290481808) (lf 13690830900) (lf 88521290481808) (lf 88521290481808)) (node (lf 1646665) (lf 9150611997831264501844) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 909804095912099852) (lf 7315497005) (lf 7315497005)) (lf 3424627))) (node (node (node (lf 2483101701) (lf 16644137080) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511147) (lf 116553870213160) (lf 103915728511147) (lf 103915728511147)) (node (lf 14295916691) (lf 134701180977188) (lf 14295916691) (lf 14295916691)) (node (lf 14093884496544365527102) (lf 107757508788246) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1433739) (lf 1008916277022687304) (lf 1433739) (lf 1433739)) (node (lf 12752191666) (lf 119852807749684) (lf 12752191666) (lf 12752191666)) (node (lf 6510321749) (lf 765696601867108360) (lf 6510321749) (lf 6510321749)) (node (lf 3211559) (lf 6494019616045590200356) (lf 3211559) (lf 3211559))) (node (node (lf 10330573015638421454856) (lf 7379535382582227583000) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 15235375299) (lf 1117019159478976576) (lf 15235375299) (lf 15235375299)) (node (lf 1859747) (lf 6272559594774731063308) (lf 1859747) (lf 1859747)) (node (lf 3244369) (lf 7453376415266868084784) (lf 3244369) (lf 3244369))) (node (node (lf 11476983971) (lf 136351925076026) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 134703328747588) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114718439) (lf 693635711844433940) (lf 17114718439) (lf 17114718439)) (lf 3473789))) (node (node (node (lf 73735) (lf 125353386082344) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 837764092583641132) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400518164) (lf 134703329247300) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3252619) (lf 7453232287984164061210) (lf 3252619) (lf 3252619))) (node (node (lf 5435957257) (lf 1144030862913814612) (lf 5435957257) (lf 5435957257)) (node (lf 105016045559963) (lf 1117004865827602484) (lf 105016045559963) (lf 105016045559963)) (node (lf 12913288357932668928030) (lf 90165859352584) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3457325) (lf 882795692287361060) (lf 3457325) (lf 3457325))) (node (node (lf 981871590588432522) (lf 9371900836136794882072) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747289283) (lf 9371927884122838220872) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400242012121219142) (lf 76971719704588) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490139) (lf 122058139484248) (lf 3490139) (lf 3490139))) (node (node (lf 94569074278532) (lf 126457259802696) (lf 94569074278532) (lf 94569074278532)) (node (lf 59928551710733) (lf 16442392584) (lf 59928551710733) (lf 59928551710733)) (node (lf 811091) (lf 765693306419363860) (lf 811091) (lf 811091)) (lf 954846692946640920))) (node (node (node (lf 352267) (lf 102258474123275) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 7527172396562072010796) (lf 12819226791) (lf 12819226791)) (node (lf 53332287332377) (lf 134703731114058) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293453) (lf 909811793030365210) (lf 3293453) (lf 3293453))) (node (node (lf 14161240211) (lf 10201071640) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244511) (lf 1144039658134208564) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843297) (lf 882802288551657480) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 101166210482214) (lf 3522875) (lf 3522875))) (node (node (lf 12819112095) (lf 17046683688) (lf 12819112095) (lf 12819112095)) (node (lf 8412670172895966150788) (lf 9371927886321861476428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16711999689) (lf 7453250294686092181516) (lf 16711999689) (lf 16711999689)) (node (lf 3457381) (lf 108857557385286) (lf 3457381) (lf 3457381))) (node (node (lf 26940786663461) (lf 123159932829786) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465227) (lf 134702523645972) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 81369766690836) (lf 2040053) (lf 2040053)) (lf 12482723847))))) (node (node (node (node (node (lf 155653) (lf 524299) (lf 155653) (lf 155653)) (node (lf 1333091880732491784) (lf 125359358771296) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449731147) (lf 134700912082966) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 84668301131798) (lf 8523800679) (lf 8523800679))) (node (node (lf 1663115) (lf 119856096297012) (lf 1663115) (lf 1663115)) (node (lf 35737416605737) (lf 9371846803936382615596) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287234073) (lf 792710503452475400) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260687) (lf 828752502127362080) (lf 3260687) (lf 3260687))) (node (node (lf 46732801122309) (lf 123155503644696) (lf 46732801122309) (lf 46732801122309)) (node (lf 11732417495893935505438) (lf 8265042167208377647162) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332555800609) (lf 108863999754248) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326271) (lf 855775194571587622) (lf 3326271) (lf 3326271))) (node (node (lf 999903581619609754) (lf 112161729380396) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 56630151028807) (lf 9150611993433217990732) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040878283) (lf 792710505600253964) (lf 16040878283) (lf 16040878283)) (lf 3457383))) (node (node (node (lf 1335431) (lf 15033491552) (lf 1335431) (lf 1335431)) (node (lf 26941055131661) (lf 1144008871808172072) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553310987325458780586000) (lf 134702523744288) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105565) (lf 93464394285078) (lf 2105565) (lf 2105565))) (node (node (lf 253963) (lf 1144016569262653498) (lf 253963) (lf 253963)) (node (lf 12550824083) (lf 9371981911925203976236) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066955) (lf 81369766199304) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195163) (lf 7453340377673756033056) (lf 3195163) (lf 3195163))) (node (node (lf 18143619768341) (lf 8412490000317058220056) (lf 18143619768341) (lf 18143619768341)) (node (lf 4765294659) (lf 1117002666804314176) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 111056580591624) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 7453367404769078444074) (lf 3293511) (lf 3293511))) (node (node (lf 123156108083344) (lf 15435874356) (lf 123156108083344) (lf 123156108083344)) (node (lf 44535120453641) (lf 8486511200076538052698) (lf 44535120453641) (lf 44535120453641)) (node (lf 1648378493358686254) (lf 747678904554274836) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3424633))) (node (node (node (lf 2483200005) (lf 3489988619) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511141) (lf 1117004865827602472) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569875) (lf 1103492970520854566) (lf 14698569875) (lf 14698569875)) (node (lf 140754602934462) (lf 999910174259494934) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 1433759) (lf 1026932871938015243) (lf 1433759) (lf 1433759)) (node (lf 16644513944) (lf 954873077803057204) (lf 16644513944) (lf 16644513944)) (node (lf 14832853197) (lf 84668301131784) (lf 14832853197) (lf 14832853197)) (node (lf 3408169) (lf 765702102512386084) (lf 3408169) (lf 3408169))) (node (node (lf 12349284500) (lf 7822320290746845429784) (lf 12349284500) (lf 12349284500)) (node (lf 55531042021443) (lf 8486421118188385828936) (lf 55531042021443) (lf 55531042021443)) (node (lf 13134604257418382426148) (lf 7305577262904345001996) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3424597) (lf 8191264192615101841456) (lf 3424597) (lf 3424597))) (node (node (lf 8338730055520019054755) (lf 14630469696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758980291) (lf 134700912082952) (lf 13758980291) (lf 13758980291)) (node (lf 1958065) (lf 7453205263087864905748) (lf 1958065) (lf 1958065)) (lf 3408255))) (node (node (node (lf 1630343) (lf 139646432772107) (lf 1630343) (lf 1630343)) (node (lf 7449468971) (lf 981879282806980652) (lf 7449468971) (lf 7449468971)) (node (lf 1098995421161226388) (lf 909831586185822270) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3514795) (lf 7010555466210603302938) (lf 3514795) (lf 3514795))) (node (node (lf 11879456909) (lf 1035951068926492768) (lf 11879456909) (lf 11879456909)) (node (lf 105015911211163) (lf 1035944469373550644) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114603743) (lf 91264834125832) (lf 17114603743) (lf 17114603743)) (node (lf 3309873) (lf 8781559996377811468324) (lf 3309873) (lf 3309873))) (node (node (lf 2214846491) (lf 426024) (lf 2214846491) (lf 2214846491)) (node (lf 112713432342661) (lf 8486529204579442917448) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911047) (lf 828750301761896460) (lf 16040911047) (lf 16040911047)) (node (lf 3318163) (lf 909831583702794302) (lf 3318163) (lf 3318163))) (node (node (lf 125355869642884) (lf 123158993305676) (lf 125355869642884) (lf 125355869642884)) (node (lf 100344827939107644646129676) (lf 1103472078054785036) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007251) (lf 909828289731313684) (lf 2007251) (lf 2007251)) (lf 1143997877296545816)))) (node (node (node (node (lf 286731) (lf 13422362635) (lf 286731) (lf 286731)) (node (lf 10994520702001000833034) (lf 126459138850916) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 13893198023) (lf 134701985955862) (lf 13893198023) (lf 13893198023)) (node (lf 1693419988264583256) (lf 87966836064278) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 81000834017446539126980612) (lf 136348502523956) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702701) (lf 9371864818334892130348) (lf 11879702701) (lf 11879702701)) (node (lf 12691900407449987383320) (lf 76971182751752) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3195157) (lf 828753601639006240) (lf 3195157) (lf 3195157))) (node (node (lf 117108257235077) (lf 139648178307096) (lf 117108257235077) (lf 117108257235077)) (node (lf 17114325179) (lf 7822338323837052616762) (lf 17114325179) (lf 17114325179)) (node (lf 12986944728738600517664) (lf 891817184522125320) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3440961) (lf 891803991590617126) (lf 3440961) (lf 3440961))) (node (node (lf 53330676293657) (lf 125355869110316) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027736546106338197510) (lf 8412697198885266473044) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15973761226) (lf 101164465651724) (lf 15973761226) (lf 15973761226)) (lf 3244399))) (node (node (node (lf 1335443) (lf 15301640203) (lf 1335443) (lf 1335443)) (node (lf 59926672416805) (lf 123151745187880) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396644407632368042000) (lf 1103473179177041956) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1810621) (lf 96762392346646) (lf 1810621) (lf 1810621))) (node (node (lf 81605370723245044590002182) (lf 918844280247222279) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11363716796102272647188) (lf 954865381221548084) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 999920078253867162) (lf 96760244649992) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211553) (lf 891800693055733792) (lf 3211553) (lf 3211553))) (node (node (lf 48930482233367) (lf 954846689523826712) (lf 48930482233367) (lf 48930482233367)) (node (lf 13624713411) (lf 1035940071326974016) (lf 13624713411) (lf 13624713411)) (node (lf 1876195) (lf 122052099637256) (lf 1876195) (lf 1876195)) (node (lf 3162443) (lf 909828291610361904) (lf 3162443) (lf 3162443))) (node (node (lf 6644080675) (lf 109963645616186) (lf 6644080675) (lf 6644080675)) (node (lf 48933166948361) (lf 9371981937213971415130) (lf 48933166948361) (lf 48933166948361)) (node (lf 2089199) (lf 81369229344788) (lf 2089199) (lf 2089199)) (lf 3539321))) (node (node (node (lf 11074117765) (lf 109960223064104) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580123812) (lf 1144030862041055272) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 51132995624981) (lf 1103512761998884906) (lf 51132995624981) (lf 51132995624981)) (node (lf 17249067233) (lf 130849266401302) (lf 17249067233) (lf 17249067233))) (node (node (lf 1187857) (lf 1026937269984591883) (lf 1187857) (lf 1187857)) (node (lf 32439015923739) (lf 1035937872303685684) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008927827197329612) (lf 747687700647411720) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3195179) (lf 792723699739787300) (lf 3195179) (lf 3195179))) (node (node (lf 10404224882845061103626) (lf 9150485864056349065240) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 55531042086981) (lf 8412670170690432434248) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789637) (lf 8191020978444014092300) (lf 15369789637) (lf 15369789637)) (node (lf 3178841) (lf 104465953390654) (lf 3178841) (lf 3178841))) (node (node (lf 55528357437477) (lf 16643981376) (lf 55528357437477) (lf 55528357437477)) (node (lf 8043708269824413548682) (lf 134701985955848) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007735) (lf 7453223277486374420500) (lf 1007735) (lf 1007735)) (lf 9060024331))) (node (node (node (lf 79790579942186610048679940) (lf 918828887084204043) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879702699) (lf 8043618180232095678508) (lf 11879702699) (lf 11879702699)) (node (lf 14899888326) (lf 1103492972534120516) (lf 14899888326) (lf 14899888326)) (node (lf 3227913) (lf 101165405241370) (lf 3227913) (lf 3227913))) (node (node (lf 1543675923) (lf 1144039658134208523) (lf 1543675923) (lf 1543675923)) (node (lf 855787295844155546) (lf 1026940568519524404) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967070927) (lf 891806189405683720) (lf 14967070927) (lf 14967070927)) (node (lf 3473717) (lf 765703202024013862) (lf 3473717) (lf 3473717))) (node (node (lf 2080595991) (lf 13690830888) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 9372062992111659581512) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143297191) (lf 7453223273088327909388) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440993) (lf 104459510874174) (lf 3440993) (lf 3440993))) (node (node (lf 88859811084653856798556166) (lf 139651667968076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793800333) (lf 134699570298892) (lf 121509793800333) (lf 121509793800333)) (node (lf 1728691) (lf 7453340371076686266388) (lf 1728691) (lf 1728691)) (lf 1138728)))) (node (node (node (node (lf 548899) (lf 13691347020) (lf 548899) (lf 548899)) (node (lf 11611234467) (lf 139653412798566) (lf 11611234467) (lf 11611234467)) (node (lf 16040714439) (lf 16442327062) (lf 16040714439) (lf 16040714439)) (node (lf 1007707) (lf 90165859352598) (lf 1007707) (lf 1007707))) (node (node (lf 112711552835717) (lf 954865381221548043) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959857203) (lf 9150539918246993887276) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357961290) (lf 720657306387382280) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227927) (lf 747685504979615776) (lf 3227927) (lf 3227927))) (node (node (lf 116558232961156) (lf 954846689523728408) (lf 116558232961156) (lf 116558232961156)) (node (lf 17114325151) (lf 8412670162993851039802) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490593) (lf 891820483057057800) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178821) (lf 91265371340838) (lf 3178821) (lf 3178821))) (node (node (lf 87046201075363972919787536) (lf 12482723892) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15503777987) (lf 9150593983432754987092) (lf 15503777987) (lf 15503777987)) (node (lf 130857051963562) (lf 7453367388276404027404) (lf 130857051963562) (lf 130857051963562)) (lf 3482023))) (node (node (node (lf 1089541) (lf 16643981319) (lf 1089541) (lf 1089541)) (node (lf 11068532857727317475340) (lf 954865381221548072) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1745107) (lf 1103490771363348516) (lf 1745107) (lf 1745107)) (node (lf 14093884496544902529118) (lf 909831583300042774) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1433745) (lf 954873081494143048) (lf 1433745) (lf 1433745)) (node (lf 12819308711) (lf 109955995140148) (lf 12819308711) (lf 12819308711)) (node (lf 6510321755) (lf 5368889352) (lf 6510321755) (lf 6510321755)) (node (lf 3195173) (lf 828753601907441700) (lf 3195173) (lf 3195173))) (node (node (lf 48929945329673) (lf 1035911484024455192) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161600707) (lf 1117009263874179136) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 5903624713299868942348) (lf 15504007363) (lf 15504007363)) (node (lf 3490125) (lf 7453367408067613327408) (lf 3490125) (lf 3490125))) (node (node (lf 11476967587) (lf 123157785346106) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 9372063005305799114848) (lf 13490512069) (lf 13490512069)) (node (lf 16040911023) (lf 7010456383720266088468) (lf 16040911023) (lf 16040911023)) (lf 3391869))) (node (node (node (lf 13221798021) (lf 116557561364520) (lf 13221798021) (lf 13221798021)) (node (lf 846773498580074636) (lf 1117015860944044072) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 102762974726248130400632852) (lf 909823890007081008) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3187075) (lf 6272640667264605274138) (lf 3187075) (lf 3187075))) (node (node (lf 5435957261) (lf 1117009264881107028) (lf 5435957261) (lf 5435957261)) (node (lf 11585104749883086422042) (lf 981896874993221684) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825498701903) (lf 891802890870751240) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326251) (lf 7453340379872779288612) (lf 3326251) (lf 3326251))) (node (node (lf 120409073901723) (lf 8412670144302153367576) (lf 120409073901723) (lf 120409073901723)) (node (lf 112713432342723) (lf 8265123239698251857992) (lf 112713432342723) (lf 112713432342723)) (node (lf 1099004218327990436) (lf 882782497342144524) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359067) (lf 111063023091786) (lf 3359067) (lf 3359067))) (node (node (lf 88255274378863047984037892) (lf 119860189937736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921869) (lf 134703462531080) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007715) (lf 747678907909849108) (lf 1007715) (lf 1007715)) (lf 83571943735320))) (node (node (node (lf 1138699) (lf 1026915279751708683) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 1008900880973955116) (lf 11745452199) (lf 11745452199)) (node (lf 14899888326) (lf 134703462613062) (lf 14899888326) (lf 14899888326)) (node (lf 3178765) (lf 855768597501820954) (lf 3178765) (lf 3178765))) (node (node (lf 12013707411) (lf 94568200896536) (lf 12013707411) (lf 12013707411)) (node (lf 12685099180) (lf 1117015860944044084) (lf 12685099180) (lf 12685099180)) (node (lf 17114587343) (lf 999892582073188360) (lf 17114587343) (lf 17114587343)) (node (lf 3391803) (lf 882806693175001126) (lf 3391803) (lf 3391803))) (node (node (lf 6375596055) (lf 15301640232) (lf 6375596055) (lf 6375596055)) (node (lf 7822338331541218279556) (lf 9371900864724097204300) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504023753) (lf 828753600296828940) (lf 15504023753) (lf 15504023753)) (node (lf 3375461) (lf 909834882774548548) (lf 3375461) (lf 3375461))) (node (node (lf 15503515811) (lf 126458065109076) (lf 15503515811) (lf 15503515811)) (node (lf 990904631520952460) (lf 1103472078591655956) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 958565) (lf 891794095985967124) (lf 958565) (lf 958565)) (lf 1105972)))) (node (node (node (node (lf 1204357) (lf 14228217940) (lf 1204357) (lf 1204357)) (node (lf 12550758563) (lf 954857684640038952) (lf 12550758563) (lf 12550758563)) (node (lf 53331750412365) (lf 1103486372645683226) (lf 53331750412365) (lf 53331750412365)) (node (lf 958573) (lf 792726996127137814) (lf 958573) (lf 958573))) (node (node (lf 918828891447050372) (lf 1035930177937129530) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1532083) (lf 9150593961442522431532) (lf 1532083) (lf 1532083)) (node (lf 104576584825607806998102042) (lf 855765297221763080) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3408153) (lf 882806692772347936) (lf 3408153) (lf 3408153))) (node (node (lf 1252013892092182534) (lf 7379472332187444281368) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 175926223028272) (lf 9372062984415078187066) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564941984) (lf 909835981346619400) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162439) (lf 909828291207708714) (lf 3162439) (lf 3162439))) (node (node (lf 1008894837821472912) (lf 14227767348) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535120453701) (lf 9371972926716181774420) (lf 44535120453701) (lf 44535120453701)) (node (lf 1639370194458083372) (lf 909804096448970764) (lf 1639370194458083372) (lf 1639370194458083372)) (lf 3506547))) (node (node (node (lf 4630585349) (lf 17046683655) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 125351036977192) (lf 97318390292621) (lf 97318390292621)) (node (lf 1794259) (lf 1103512761596231716) (lf 1794259) (lf 1794259)) (node (lf 141304358887615) (lf 108857020432406) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1695883) (lf 1026930675532202056) (lf 1695883) (lf 1695883)) (node (lf 12349489318) (lf 123151745286196) (lf 12349489318) (lf 12349489318)) (node (lf 6510321741) (lf 855768595756695560) (lf 6510321741) (lf 6510321741)) (node (lf 3227943) (lf 7010528450110397169700) (lf 3227943) (lf 3227943))) (node (node (lf 10330573015638421438472) (lf 7822257240352062128152) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 8338874188302428700867) (lf 7822338331533634011208) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 6493920523659648335884) (lf 1876069) (lf 1876069)) (node (lf 3260753) (lf 891809488611885104) (lf 3260753) (lf 3260753))) (node (node (lf 12013854883) (lf 139650460008506) (lf 12013854883) (lf 12013854883)) (node (lf 12175202411205714526218) (lf 134699569741832) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040911055) (lf 693635712381304852) (lf 16040911055) (lf 16040911055)) (lf 3506557))) (node (node (node (lf 188423) (lf 126452897726504) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 94562295382060) (lf 4228259887) (lf 4228259887)) (node (lf 117112149942421) (lf 134703463465030) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293443) (lf 747682206444732442) (lf 3293443) (lf 3293443))) (node (node (lf 3288604689) (lf 1008926172627337306) (lf 3288604689) (lf 3288604689)) (node (lf 103916399648939) (lf 1144026463994478644) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101321435) (lf 101166210138120) (lf 15101321435) (lf 15101321435)) (node (lf 3522861) (lf 891802891542118436) (lf 3522861) (lf 3522861))) (node (node (lf 981886983952621706) (lf 8412724187497681911832) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 125907840311491) (lf 8412724213885960978504) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400242012121219110) (lf 6051225687487578062860) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539291) (lf 7453367415764194721854) (lf 3539291) (lf 3539291))) (node (node (lf 125355869642914) (lf 136352864600136) (lf 125355869642914) (lf 125355869642914)) (node (lf 59928820162629) (lf 134706147213320) (lf 59928820162629) (lf 59928820162629)) (node (lf 811059) (lf 828759098391920660) (lf 811059) (lf 811059)) (lf 1008889888475185176))) (node (node (node (lf 614411) (lf 102263909990452) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 7822320301741961707564) (lf 16040452263) (lf 16040452263)) (node (lf 66526426865737) (lf 16442392656) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326221) (lf 8191264180520473935898) (lf 3326221) (lf 3326221))) (node (node (lf 945853788618653843) (lf 109961363914776) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 69823350956091) (lf 1144040757645852724) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690051161) (lf 891809487940616200) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211583) (lf 101166210547750) (lf 3211583) (lf 3211583))) (node (node (lf 14966595743) (lf 11543150636) (lf 14966595743) (lf 14966595743)) (node (lf 8412670172896167501956) (lf 8412724216084984234060) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2040037) (lf 765688907835981836) (lf 2040037) (lf 2040037)) (node (lf 3506533) (lf 111056580640842) (lf 3506533) (lf 3506533))) (node (node (lf 22542605918217) (lf 125358956118106) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465223) (lf 1103489670777962516) (lf 5436465223) (lf 5436465223)) (node (lf 2007269) (lf 999880487445659668) (lf 2007269) (lf 2007269)) (lf 12483354682))))) (node (node (node (node (node (lf 286725) (lf 1138752) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 126458870415456) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 134701180551190) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 101165807435798) (lf 2039929) (lf 2039929))) (node (node (lf 1155085) (lf 125351036878859) (lf 1155085) (lf 1155085)) (node (lf 35737416572945) (lf 7822338316140471222316) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526963769369) (lf 882782497342062600) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293455) (lf 7305649331493499338784) (lf 3293455) (lf 3293455))) (node (node (lf 10182836929063844724740) (lf 125354526933016) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11732696719070832476190) (lf 8412616119798322495546) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 53332555735073) (lf 111063023042568) (lf 53332555735073) (lf 53332555735073)) (node (lf 3350935) (lf 882796791798988838) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 116559775957036) (lf 1318945) (lf 1318945)) (node (lf 12027628456416746422278) (lf 9371972922318135263308) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040878251) (lf 792710506137124876) (lf 16040878251) (lf 16040878251)) (lf 3195245))) (node (node (node (lf 1597575) (lf 15033171979) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 102258474123304) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396576851988690042896) (lf 1103489671583268896) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2105533) (lf 999892582073188374) (lf 2105533) (lf 2105533))) (node (node (lf 385055) (lf 109960223064128) (lf 385055) (lf 385055)) (node (lf 29140480991253) (lf 102258876825652) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245001371) (lf 87963077885960) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 7305793446681575456800) (lf 3244315) (lf 3244315))) (node (node (lf 13745439023113) (lf 9371720692151699734552) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033730115) (lf 1144024264971190336) (lf 5033730115) (lf 5033730115)) (node (lf 6913024067) (lf 999910174259494920) (lf 6913024067) (lf 6913024067)) (node (lf 3342663) (lf 909820588586516522) (lf 3342663) (lf 3342663))) (node (node (lf 1335331) (lf 16643981364) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 9150593986731289870426) (lf 48933166964745) (lf 48933166964745)) (node (lf 1648386740299874350) (lf 101165002047508) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3449251))) (node (node (node (lf 4630683653) (lf 102263641554984) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 1008922871206674472) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 134701315129382) (lf 1744981) (lf 1744981)) (node (lf 1153061708313116862) (lf 1071967769371164694) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1695903) (lf 1035940073541779532) (lf 1695903) (lf 1695903)) (node (lf 1531963) (lf 981894675969933364) (lf 1531963) (lf 1531963)) (node (lf 15101305045) (lf 101165807435784) (lf 15101305045) (lf 15101305045)) (node (lf 3457321) (lf 828759099465662500) (lf 3457321) (lf 3457321))) (node (node (lf 12349341849) (lf 8265042148516679974936) (lf 12349341849) (lf 12349341849)) (node (lf 46734412161093) (lf 9371864833728054919240) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134604253569890156580) (lf 7453151215494289850380) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473749) (lf 8781560002974881234992) (lf 3473749) (lf 3473749))) (node (node (lf 1351717) (lf 15033172032) (lf 1351717) (lf 1351717)) (node (lf 14698520779) (lf 134701180551176) (lf 14698520779) (lf 14698520779)) (node (lf 17248936113) (lf 720657310145576980) (lf 17248936113) (lf 17248936113)) (lf 3441023))) (node (node (node (lf 40133852274697) (lf 94561490010123) (lf 40133852274697) (lf 40133852274697)) (node (lf 4228243495) (lf 1008900880973856812) (lf 4228243495) (lf 4228243495)) (node (lf 9003002017000365523092) (lf 909831586588475454) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3383707) (lf 7453277323980437848090) (lf 3383707) (lf 3383707))) (node (node (lf 11879587985) (lf 1117015861950873696) (lf 11879587985) (lf 11879587985)) (node (lf 102816351084699) (lf 1117009263874179124) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321375) (lf 91265370996744) (lf 15101321375) (lf 15101321375)) (node (lf 3375413) (lf 90165859713060) (lf 3375413) (lf 3375413))) (node (node (lf 2214846487) (lf 12482723880) (lf 2214846487) (lf 2214846487)) (node (lf 125908377215173) (lf 9150611991234194735176) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 7305631306099873546252) (lf 16040911015) (lf 16040911015)) (node (lf 3342687) (lf 909831584239665214) (lf 3342687) (lf 3342687))) (node (node (lf 1368103) (lf 125358016593996) (lf 1368103) (lf 1368103)) (node (lf 121509793849541) (lf 1103473177566429196) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007219) (lf 101165002522644) (lf 2007219) (lf 2007219)) (lf 327687)))) (node (node (node (node (lf 548875) (lf 13422911560) (lf 548875) (lf 548875)) (node (lf 10994520702000933650442) (lf 136354743648356) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966972619) (lf 16443179030) (lf 14966972619) (lf 14966972619)) (node (lf 206716307144792) (lf 792723697592205334) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 9887797121270128132100) (lf 139647037456436) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11879686289) (lf 8265096202707324796972) (lf 11879686289) (lf 11879686289)) (node (lf 1794139) (lf 76971719622664) (lf 1794139) (lf 1794139)) (node (lf 3227925) (lf 7305658338692754096160) (lf 3227925) (lf 3227925))) (node (node (lf 83572884127876) (lf 774702701744554008) (lf 83572884127876) (lf 83572884127876)) (node (lf 140200551866543) (lf 8265060181606887161914) (lf 140200551866543) (lf 140200551866543)) (node (lf 12986944728738332016672) (lf 909831583300042760) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3506497) (lf 909818389563260966) (lf 3506497) (lf 3506497))) (node (node (lf 53330676293649) (lf 126455380754476) (lf 53330676293649) (lf 53330676293649)) (node (lf 13490512067) (lf 9150566961834990714964) (lf 13490512067) (lf 13490512067)) (node (lf 15973761194) (lf 7453340366678639755276) (lf 15973761194) (lf 15973761194)) (lf 3285391))) (node (node (node (lf 1597587) (lf 15301959780) (lf 1597587) (lf 1597587)) (node (lf 11068262641749675245580) (lf 136347495333928) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728595) (lf 1103478676735262756) (lf 1728595) (lf 1728595)) (node (lf 140753864720572) (lf 96762929217558) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1187979) (lf 918844284475113544) (lf 1187979) (lf 1187979)) (node (lf 1387172460461588500) (lf 981886979388424244) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 999920078253801626) (lf 12348211208) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244321) (lf 909815091028377632) (lf 3244321) (lf 3244321))) (node (node (lf 48929945346057) (lf 981868287690702872) (lf 48929945346057) (lf 48929945346057)) (node (lf 14161584323) (lf 1117004865827602496) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 130849266401288) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 101166881636400) (lf 3195211) (lf 3195211))) (node (node (lf 2886000675) (lf 112162668904506) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852041) (lf 8486529217773582450784) (lf 48933703852041) (lf 48933703852041)) (node (lf 1958095) (lf 81369766215700) (lf 1958095) (lf 1958095)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 112159246352424) (lf 13221601413) (lf 13221601413)) (node (lf 792728653582860428) (lf 1008926169741606952) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 51133264076821) (lf 1103489672657010736) (lf 51133264076821) (lf 51133264076821)) (node (lf 2105593) (lf 6272613645666841002010) (lf 2105593) (lf 2105593))) (node (node (lf 1140957193) (lf 1026937272601968724) (lf 1140957193) (lf 1140957193)) (node (lf 11585104751532957909034) (lf 1117002666804314164) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1826911) (lf 792723697592205320) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 792723700276658212) (lf 3244331) (lf 3244331))) (node (node (lf 10404368998033136959498) (lf 9371846792941266337816) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55531042021381) (lf 8486457146985404858440) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789605) (lf 8781316788803793485836) (lf 15369789605) (lf 15369789605)) (node (lf 3227993) (lf 909834889216999492) (lf 3227993) (lf 3227993))) (node (node (lf 55528894308389) (lf 17046683712) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679437) (lf 16443179016) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 738671708655091732) (lf 974947) (lf 974947)) (lf 10201653272))) (node (node (node (lf 79791760533807327459983364) (lf 954857684640038923) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702695) (lf 8412553061706957799468) (lf 11879702695) (lf 11879702695)) (node (lf 1818834) (lf 134703328395332) (lf 1818834) (lf 1818834)) (node (lf 3260681) (lf 7231979445490303877146) (lf 3260681) (lf 3260681))) (node (node (lf 1812111379) (lf 1117019160485757030) (lf 1812111379) (lf 1812111379)) (node (lf 846779546229620890) (lf 1035947767908483124) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 17114587355) (lf 909820588183601160) (lf 17114587355) (lf 17114587355)) (node (lf 3506485) (lf 828759099599880230) (lf 3506485) (lf 3506485))) (node (node (lf 4228112411) (lf 14227767336) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 8412670172889455689804) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071983720075411622) (lf 738667310071709708) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490145) (lf 891820483728162884) (lf 3490145) (lf 3490145))) (node (node (lf 10847144904496058220550) (lf 119860995244116) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 120960038027460) (lf 134699570364428) (lf 120960038027460) (lf 120960038027460)) (node (lf 134155586912434) (lf 855765298966937620) (lf 134155586912434) (lf 134155586912434)) (lf 11543085063)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14227767303) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550774955) (lf 139654620758136) (lf 12550774955) (lf 12550774955)) (node (lf 16040845519) (lf 16442392598) (lf 16040845519) (lf 16040845519)) (node (lf 1007675) (lf 101166210138134) (lf 1007675) (lf 1007675))) (node (node (lf 774698310208405636) (lf 954865384912748602) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3557187619) (lf 8265123224305089069100) (lf 3557187619) (lf 3557187619)) (node (lf 104576584825608357357961242) (lf 738671705165299720) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3277079) (lf 7453250305681208459296) (lf 3277079) (lf 3277079))) (node (node (lf 116558434312324) (lf 1026904284635398168) (lf 116558434312324) (lf 116558434312324)) (node (lf 1144019321196232862) (lf 8412697184591615311930) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 140752589668572) (lf 909834881834975240) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195205) (lf 7453277332776530870314) (lf 3195205) (lf 3195205))) (node (node (lf 123705863954585) (lf 524340) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503843527) (lf 9371954912317672259668) (lf 15503843527) (lf 15503843527)) (node (lf 7315693645) (lf 891789697402585100) (lf 7315693645) (lf 7315693645)) (lf 3359091))) (node (node (node (lf 872488965) (lf 16644104312) (lf 872488965) (lf 872488965)) (node (lf 11068532859376786243596) (lf 981886979388424232) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698586323) (lf 1103492970386636836) (lf 14698586323) (lf 14698586323)) (node (lf 14093884496544902529086) (lf 104459510726678) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1695889) (lf 1008916276754251848) (lf 1695889) (lf 1695889)) (node (lf 12819259559) (lf 112155286831156) (lf 12819259559) (lf 12819259559)) (node (lf 6241869909) (lf 5905760264) (lf 6241869909) (lf 6241869909)) (node (lf 3227941) (lf 7453232293481722200100) (lf 3227941) (lf 3227941))) (node (node (lf 48930482233353) (lf 1116976278525083672) (lf 48930482233353) (lf 48930482233353)) (node (lf 15235342531) (lf 1026943867054456896) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 6051198665889813790732) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 882802289357127728) (lf 3178833) (lf 3178833))) (node (node (lf 12013838499) (lf 125356808634426) (lf 12013838499) (lf 12013838499)) (node (lf 13490503876) (lf 9150621013826612281444) (lf 13490503876) (lf 13490503876)) (node (lf 17114718415) (lf 7231817312605183361044) (lf 17114718415) (lf 17114718415)) (lf 3416479))) (node (node (node (lf 882795696851353733) (lf 119852807553035) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1433647) (lf 1117018059967332392) (lf 1433647) (lf 1433647)) (node (lf 102762974708232082422267924) (lf 134701986218032) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3195139) (lf 828753601236353050) (lf 3195139) (lf 3195139))) (node (node (lf 2214731785) (lf 1144030862645379156) (lf 2214731785) (lf 2214731785)) (node (lf 105016045559987) (lf 1008918473160097844) (lf 105016045559987) (lf 105016045559987)) (node (lf 69825364451407) (lf 909817289648668680) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391789) (lf 855774094523088932) (lf 3391789) (lf 3391789))) (node (node (lf 120409073868947) (lf 8486457120597125791768) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111478853827) (lf 8412697192288196706376) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 909804095509020684) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 111063023157322) (lf 3391835) (lf 3391835))) (node (node (lf 125905692565667) (lf 123158724870216) (lf 125905692565667) (lf 125905692565667)) (node (lf 59928551710789) (lf 134703730999304) (lf 59928551710789) (lf 59928551710789)) (node (lf 1007699) (lf 828755799856988180) (lf 1007699) (lf 1007699)) (lf 83571943833624))) (node (node (node (lf 106507) (lf 1035922481355735084) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 1026915279751872556) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332425) (lf 134703462678598) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195149) (lf 7453376403172240179226) (lf 3195149) (lf 3195149))) (node (node (lf 14161191059) (lf 10200973336) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 1144037459110920244) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 101166881308680) (lf 17114587295) (lf 17114587295)) (node (lf 3440955) (lf 891813892429758502) (lf 3440955) (lf 3440955))) (node (node (lf 6375858207) (lf 15435874344) (lf 6375858207) (lf 6375858207)) (node (lf 8412634141899923931268) (lf 8412697194487219961932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2040039) (lf 7453232280287582666764) (lf 2040039) (lf 2040039)) (node (lf 3391845) (lf 107758045757508) (lf 3391845) (lf 3391845))) (node (node (lf 15503581351) (lf 136353669906516) (lf 15503581351) (lf 15503581351)) (node (lf 120960037978252) (lf 1103473178103300116) (lf 120960037978252) (lf 120960037978252)) (node (lf 958549) (lf 909808493958610964) (lf 958549) (lf 958549)) (lf 425995)))) (node (node (node (node (lf 1335429) (lf 14630469639) (lf 1335429) (lf 1335429)) (node (lf 6862972516324592599178) (lf 1008900880973791272) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750412361) (lf 1103489671180615706) (lf 53331750412361) (lf 53331750412361)) (node (lf 893021) (lf 855777391849848854) (lf 893021) (lf 893021))) (node (node (lf 253969) (lf 1116994971229945914) (lf 253969) (lf 253969)) (node (lf 1466531) (lf 9371954890327439704108) (lf 1466531) (lf 1466531)) (node (lf 122610379350219) (lf 891794094777597960) (lf 122610379350219) (lf 122610379350219)) (node (lf 3490073) (lf 909828290536620064) (lf 3490073) (lf 3490073))) (node (node (lf 1252017190694215686) (lf 7822194189957278826520) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 175926223028256) (lf 954873077803057216) (lf 175926223028256) (lf 175926223028256)) (node (lf 140752589668512) (lf 108857020432392) (lf 140752589668512) (lf 140752589668512)) (node (lf 3211591) (lf 101166478983210) (lf 3211591) (lf 3211591))) (node (node (lf 123156108132504) (lf 14630469684) (lf 123156108132504) (lf 123156108132504)) (node (lf 48933166964805) (lf 9371981933915436531796) (lf 48933166964805) (lf 48933166964805)) (node (lf 1957999) (lf 8781559983183671934988) (lf 1957999) (lf 1957999)) (lf 3252619))) (node (node (node (lf 1409392645) (lf 17046683659) (lf 1409392645) (lf 1409392645)) (node (lf 103915460059301) (lf 139646432968744) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728707) (lf 1103478676869480486) (lf 1728707) (lf 1728707)) (node (lf 140203773386943) (lf 108857557303318) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1302663) (lf 1117002668079775816) (lf 1302663) (lf 1302663)) (node (lf 12752191654) (lf 125351036977204) (lf 12752191654) (lf 12752191654)) (node (lf 6241820749) (lf 891797393312530440) (lf 6241820749) (lf 6241820749)) (node (lf 3260711) (lf 7231889378995314442276) (lf 3260711) (lf 3260711))) (node (node (lf 101715631349909) (lf 900803493190172696) (lf 101715631349909) (lf 101715631349909)) (node (lf 1613893) (lf 8043699260418551283784) (lf 1613893) (lf 1613893)) (node (lf 59930162520101) (lf 828743704692031500) (lf 59930162520101) (lf 59930162520101)) (node (lf 3342673) (lf 891809489148756016) (lf 3342673) (lf 3342673))) (node (node (lf 15235080355) (lf 13422362688) (lf 15235080355) (lf 15235080355)) (node (lf 120410416455883) (lf 134700106678280) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911023) (lf 6051252713483388846100) (lf 16040911023) (lf 16040911023)) (lf 3539325))) (node (node (node (lf 319495) (lf 126453166161960) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 900814488306352172) (lf 7449485359) (lf 7449485359)) (node (lf 121510330671253) (lf 16443179088) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 6494019610548032061466) (lf 3318163) (lf 3318163))) (node (node (lf 5436088337) (lf 1026940570868416602) (lf 5436088337) (lf 5436088337)) (node (lf 103916399583387) (lf 981901273039798324) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025195727) (lf 882796790993436680) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178801) (lf 891802892078989348) (lf 3178801) (lf 3178801))) (node (node (lf 981886983751221386) (lf 8486511163792654336024) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 125908377182403) (lf 8486511190180933402696) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400238163494748198) (lf 6272586616372495335436) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3162463) (lf 7453376422963449479230) (lf 3162463) (lf 3162463))) (node (node (lf 1026915284114751620) (lf 139651399532616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 1103463281961631756) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 7453277320681902964756) (lf 679987) (lf 679987)) (lf 1026904286984699928))) (node (node (node (lf 1155211) (lf 116553870114827) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 8265042159511796252716) (lf 16040583343) (lf 16040583343)) (node (lf 48933972287513) (lf 134706147213392) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162383) (lf 8781559990880253329434) (lf 3162383) (lf 3162383))) (node (node (lf 1220629) (lf 112160387203096) (lf 1220629) (lf 1220629)) (node (lf 69823350956079) (lf 7527172404258653405242) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332690051105) (lf 909823886718533640) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244351) (lf 999900283486847014) (lf 3244351) (lf 3244351))) (node (node (lf 12819095707) (lf 102266124582956) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 9150593979034708475980) (lf 1630279) (lf 1630279)) (node (lf 1876169) (lf 765688908372852748) (lf 1876169) (lf 1876169)) (node (lf 3539301) (lf 1071967769371213898) (lf 3539301) (lf 3539301))) (node (node (lf 26940786663433) (lf 126458467762266) (lf 26940786663433) (lf 26940786663433)) (node (lf 6376005711) (lf 134700107169812) (lf 6376005711) (lf 6376005711)) (node (lf 2007253) (lf 1071938082557329428) (lf 2007253) (lf 2007253)) (lf 12482723851))))))
set_option maxRecDepth 524288 in
private def p30800 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42dc0a6501382de017c83046ff80ba404a348c0f102da19a43d7869102351a5e078816d0d2b036402f90250dbd083685e816f01b2016c165807b04ba418434886970d2a1ebc3c7879f0cd2428c36886ff041a0a1484150a380b601ec81b87650da6428c10750bd825e3c4285dc04b021d42e60b7805f03fe32cc0788120a16f1aa410750b5a01a42ce0978f28a16313e482bc43d0961191e32586468d53415c35447038eca1c0a360cf2d03fe341a351c7af0d45197600b865d0d8104660768125023142be017837aa15b05f428b50ab836609f4854c0630ace07e2342c39308e102b605686850f1e1d8c26c46cd8d9a083a853c0e30335429634280aca0ef017c83b46618cc20232847c71d0cd119fe056908f0cfd197e02d807d0cbe4242851c00700d9400e13090028e5f1ec439750a1810609b4065509f851e032a80dc6910f5e406a84ec06304de032a820c3ab084906568208194a13705bc03c80f10cb5426601b808ca12f09bc2e550958cda1b3a848c3fb00b60ca4848509380b642461d283888d071a0c056508f8f5e1cdc2135005a00a02b2341c6830cda01c2344c6890159423631983068237016c095811aa0db140c836508b8cda1cea844c67f0159421e11082888f331edc3cc85e0a10b016c0fe803b00d9420e16583048dc719b4371508180b601bc812d0250cd141fe09580d703fe096c806507d8a0610aa2d4c6330b51403602d90370eca1b040f58011000e403281bc05b0ce21a6481b507b80b604ac08f47018f1e1c0280cc0ad2032065283cc221052141de078816d00f60b2c0a6906120eb40d4353501d802e02b480e8656a0e71d9436947198f3e1c62838c1b504a11c9e38387268cc31984056506f809a09040da81da8d031a04056501f859602b480f814c9f3b02b47ce8424a0db02b42158f9d9f3a19fa835c0e5052141a68208190a0cf04fc162506580b6033c044806f20c719b433c506181e20462104c2cb0411417e1388316a09717cc825505d850a0c8282dc2fd063941663e286f58f6e1bd282bc78f0da1415639f87070cf9414e36987650cf5091e07282470521404603f80e5048e4042828c7a50e1919763b2865ca09f182c826c6210f461edc3da46c78f2a1b1a306c5f30862120425b860c8ccb19943a4504b8c02182a809d0130d9d1d5e3db87568f4b1e9c3d246878d0e02b23a1c7b70e8541262fc82950555411e14a82a8a08b038c81747c18f861f047f6468d8d1a1ec43354fff816602e47ff504384161b36056901d0d991b2e3d786ca8d7b1e7c35e50418d5e19b63cf866c8dbf017c0ff86dea07f017408d465b80ba196a379c7c30de540f62fc82a91fd6182a370c6cd0dc20a2236fc03900d919de3d886768ccf1b7c14446398cce18e281cc5f30cce3fb2818c7b10d991ae602f90388cc319fc3d786748cbf1c9c05686610d11195635c86c10caa197c3348725206140ee34180aca06340c403847218f3e1c8281cc1af03d940de036800502311b863d886e0a06740cc05650358f3e1a52819c6950f3e1a0a32dc0ad0d06196c34a81208dcb197c372503180120e22817c07f1ffd40b63d78690a02f017480b500180ba00ec06b812b00da02b48008668a0571e3c3545009a0121ae2814c16d0231409e13d82bca04b1954348811aa0471ebc35c46a58f621a9238ec7af0e39408605686830cb61c841c3501f8d4a40763d88680a0371aac0c95005a00a1a1a80cd0010d55405e0789015815a1a0c809c65b0d2a046a808c04d012d403e34b878f0d7d403608c806d20171a44804c7af0cd1401e3d8868ca00b07ac0f2c65f0d8107760ee801f03c90576040815ca00706bc0f546df815a1b7c800c7af0cfd3ffe02580969ffb180431b8f8b9f1618227fdc0210062076a333c7c10cce1ece3d9862082c302040b04f8d8c023e327fcc4130a2d3fde32585b30c853fd62ff8361099611827edcfdb0de518462ff86109fe706f40df85ee8c1b11543a4860d0ccb19943d54ff1867e0fda7f7c6030c113fb63008fde9f9f3f3c3794feb8f461ba63db86e88cc71e94331870d06393fa6140831c9fcf3eb40194fe5836a01340ef4fe3831a0c7a7f0c50b0e861edc3b54fdf8c2618e2375c6eb063e198c3864fdd8f823f6e3e186e69fb30aac7d7c6211f5e1baa3cdc79b0bc11d163d387448d3f199434f4fd780a2077a7eac75b0ee21be27e9c7410eab1f0c3aa4fd18eaa3f3e3e187a09f9b039c1484fcb8f4e1baa7e4c277043d3f1e265836b07dd3f1626283c707dd3f0e285876d8f4a1e9c3b64fc1803a00bc1ba4fbf836e06d41774fbd81ea043a7cdc3331f353eee087802d03c13ee617982ee80030024002800107fa0e8c1c3811b0e463ede3c786969f6b0e642b085ee912f020c17788969f6717d42a58fb18c421de47d7c7a70f713eb60db81b90bdd3eae20b80ca9f5313241f94fa78bd211ba3afc7af0ebd3e9626483f6834b02c405f81a0833f0694059819e9f4717ec3084fa1818a06827cfc4250e3a3e763d787369f37021420683cc9f33188418e87b50f6e1c2a7cbc4950c421d543e187b29f2b06ec10f4f938be6182c2a287a30eef1edc3bb42318462188436d87950f753e46264862e9f1f12d424b4f8d8c1618dc7c5c7a11f131f0c3e04f8781f6056a7c2c5f30906183a7c1c439087600ca304c5f30c11) (ReplayFast.packedGroup 6 0x1b3c81a90a31965437e01f8088a06f40dc66450dd83b606e42c950db84b2088c3705037a06e374a31ec27f0c7a0c5a86cc32b076a0de286bc7370849435602680e30496025a81bc0e321a60884111903719ad434e0d790d184b21b82867cfb10a914186801900f214540a613f80ca9e2303bc8144dd39ba63a44671906119c6037478850c98f2a077401681151f8e02727dec55306f13c4670c8f1102ca432435581930a123c3a3d3c7a71f7a043c2a790cd81ee17ba865c55303b9432607890c7a05a046a862c3af1e21430e1958378a183012c08b810f013a00b47e381e2a17f06ac01d820b212a01b285dc41f032542e602081ab20a70224829820aa16b1bfc1054dd384b2374c6bb822501a642d467150b7a06a40fa85acd77006e016c03d8e1902da3c4409790a30d263edc33b866f214a0234037841b1e1d426e12c81ab0dc31b8410550938c421c4418f4dd382a205ec8498dd31c32338c09380d90072428c7db866f213301bc78883af1e1d424e7988ef8866313240d0432f86620cbc2f7508982e21cb283fc06d1f6b402c8514f678c923e8a798c13f214d1f0e071870182f6066a37ec64d09ca1902369c06d0d6f19a433dd02d207d083635b86ce82a3083402f86fd1ece3cc47338f1718a231546c18263059605bc03c81af041e1b3c368903120e61af481587010cf607cc18386051f6a3a6c06881510f861b4c34084d7000a08a42d0863501161f1425c87709f6b3cc40d78fb51bbe098c165820f0d9e1af40f586c119fe04fc0fe8ecb20fb3ef416050418f6a1dbc2854f67841a3d9c73186fd208235ea832c41b1e4d41067918e2119de07fc069825b02de42d467750398d7e3edc0904f67841a06bc12d86fd1ece3584112820b19821b3c0ff86bd20053d9e0d7825b1ece1b3c81a86bd03d607fc85c8d0e9ecf083c10582cb044a363a37ec20d0dfa3d9a7ddc12b21453d9e7988e6702de3c5c1658263035e083c36790351f1e38aa37ec20d0dfa398c67780d903fe096c791816f1c42403409181271bb242ec15082c08dfb08347b386fd1a1e3a943cf8e348dfb06bc12d8fbb03fe33246608319059642dc10790310df93eee0d7825b20061aec818820f05963304728879f1c053d9e0d7825b1f76343c0ff90030d7607948188671041608848228ded0dbe04d47b35037809a025a7ddc1af04b63eec0ff8cc119660b2c0b780f1204b083c800c6cf1ffb40d40904fbb835e096c80186bb03ca40c4107820b059608846608e03208a03640b99037024e36e27dac0ef0f853e3e0788120841b396c7818eeb1de2338c1068e188b53102c2d446d384c61b4a330c0770cc118e630986389f1b01947da465f8806197a32ac0610ca9225e0b390008f87098c812420980f608223dfc0db20811ef61ff907c8f77099c84d47b98c2640e23dbc07720c91ec63098f8c8f5f020444b47a780a23eea08cc1670231046e0b3811a8f3f059c83f479d87fa424a3cdc07721311e5602881da8f27184c7fe407180b601c2036c05b00d901be02d806e80e7016c039449d8c2a127224cc6150931125630a84948a8f17d42a345498bea15220a6c079029907ae02f81ea811b01dc046408f80ee023a105c07b0415053e03c814e82a701e40a9438980c20e22044c07701110ef603e83bc870f01841c3438d80c20e321c5c0610715054603c815083df017c0f741f380be07ca0f6c05f03d907c602f81f082430174090411d80ba047208fc05d023d0eee03e83ba811701dc04542ad8bf20ab2155c5f905550abe2fc82ae88af17dc22b445b8bee116a22cc5f708b111562fb8454855317e4154420f80f6083a305c5f30c1518d63098634859f185c167449b8c2a126a24bc615092d1e4630a8f8e85ab185c16a42d38c2e0b4a168c61705a1183e2f9860e88a717dc22946378c2618da31dc6130c75152e2fa854a8a8717d42a145458bea15123c4c7a70f351e0e3d387828e531e9c39447798f4e1de23b8c7b70f391cce3db87328daf1edc36b40178f3e005a3a7c79f0e9d1ade3cf86b68d1f1e7c347472d8f5e4222389c7af0e591c4638987108df71c4c37d46f18e261bc236ec7130db91b2638986c88d431c4c350476f8ee21dba3adc7710eb51d263b887488e6b1dc439a47858f2a1e12395c7950e551dee3ca877a8f031f0c3c447078f861e022cec7070b391e3e38387928ecf1c1c3b347538e0e1d4a39fc7070e7d1c6e383871a8ecb1d943c847638f1e1d8a3a8c78f0ea11ac63c786b08f0f1ec43c346578f62195a38bc7b10e2d1ad63d886b48c431efc31047b58f7a18823cec7b50c411e5e3dd86208f171ee431045e18f3a17823c4c7970bc116763c5859c8f0f1e1c2ce46598f12167200bc659002d195e32b8016a0d3035c02d9068a16f0b2c0b782630609400e02f9002a14703c4814c05d2051411e2fc90469f93020c7e44fbd80a23ef21e6c0850799027603f809c83f3018c0fc421f8106087a7cac0831f29118e2ff8462873301941cc409980fe026204bc07f012d026e03f809a8aab17f42aa44698bfe11a2232c5ff08c911862ff846088cf17fc2334f8781023e1a0adc08102b50566040815882bf02040af5069a0d201b2841c53900651b6e37687950db5418609b8f108dbf036436f46d380f60b2c10786d30eca19ec81280050111409603d816f0596)) (q (ReplayFast.packedGroup 6 0x379614e82ee9bbf09942e28f128d83060c360420d8356082c10681d49b2b14cc2c94d83886a3fd267fc325070d19ee2d780ca82a3054433d8f2c98ab01541ba4c518aae0e62369c193011619dc356467b82a219ec78e46c184fe3eaa34bc52d0b251a5634786788d23401c084467b82a239ac360869502a2341c33d81371ead19ee7188f5703fe03743488de500e505460a882f70cf636547788e671e2e314462a8d8304c206bc3698e9b02ca03443d38ecb19fe1a5c01b8dd3044208a471580f103ba154c79a8f43075a01bc3348ddf0d46053a6efc0d10cd619bc33b86b10116064425c8f988f4f089c85c46d39cce360c67f80cf006e3b8c6ef8e2b02da1e9c369812f1e851e9e09f8c5303fa3b2c02887a69dc73b8c09a8f429dc738ac077816d1e8600dc0678f41075e42026e9c037019e414a6cac67b0d2a096c6e980dd1b2a398c6b081af044a082c367866d1c0633040ff8037025601b26cacee31b2a1e7c7104ed1852a0b3a6cac25b035e365401b8ed09b2b07fc06e8d5701e204ac85f8d6d1e8e00f46ca855303ba08848844f47825640a40364ee39dc633ba7a2d0471fb60b3a79dc3df01153b8e7718f31a20a32ca794c4cb08c53b8e65981af04b603c464582252206082a768c0dd044a414a6e9c6950cf6374c7318d61035e08940698cc103fe43426e9c6950cf61b046bd8cef1ba642cc7104dd399de07fc0698e210dc300dc83f46959cb6374c775467b82a21a547788e671e2e33fc3708e9b0d2e19ec7a04e9780620782083c68b0d56041c0c882a90dd21c2c18e46d381e21b4a34bc12b1c5519ee06b81651c5609840d780f10cf607f47658697210200f479a855303ba335e11090b48cf703c433d86690d2e01ca370ce6700f23c5c3708e2b1bbe05b4093803919ad367680781f299af038c130805f00fe3d0406d8cd700de19a43968f4507fa019479d4cd79e821a5e1d78f428d2b054434b8eeb19de1a546ec8e210dc21e7c74b46b78d6e421237fc3af1e511b860bd8f308d2b398c0778e2102da049c34a46979e8e06bc37080e30d2e07ec0ff8cd717ae3304664804d02ca36746508cb301e21bfc09187a68dff32cc02682590dfe3dcc1054d9d82ca03bc6ce82592202437410546978dc2038c0668f47035e1a5c7688cc11dc636e40258e03025642fc8688e531ee708848644ee384b204c469486de9da31b840718697019a3d1c12c90f91da2048c85f910904423dcc694806d00e600f41d78f7521963b8a7b9d109044242fc7708e4103ba154c7b9803d0d2201b2814d0c70cd13b4606681af1da240a409590db1c26434c11090c0a0533b4485f9109044243043cf8e129da3444c4794dc58e5a1a243348727222134a674486688d2f1a5c72846e19e8e06bc02f825902a21b840fd81ff19ae3304691804d0d82059407090288dc334a47a381af1b8a03748738cc11da236e402586e0a1cf34a46e281231e8e43e4885804b009a439a87ec3af00e537160918f470d2e330472890bf027e394c6e2804d21c534a67a381af00be096403d807f02a243f40fd81ff19ae3304691804d0d8205940708d28a1fb3d1c0d7910f01ba43f46608ed11b72012c701812b217e434472990dd84424372768c1af04b204c436f90bf0cd2394c365804d1da143f68878f4721f243f4025804d21ce444e098812b1b5544460388009070d443e0a886970e0239427a3cdd31cb53d161ff8f4703063d127a3c3f90802032c13f8f46a21b0384868510ba1c6442606e90d2a20f037486850f98d82374c65990f9220b04b4692502980fe01ec694cd290d0e41cc7684d2987f20ffc1fe84011a4e3474694818300ca40a2881c16522031b3c81a903f196543fe33d868aa1f70ffc694863f1a4d43e68308cb29b3b04cc69246c19ba6054434b86c103fe06bc12c8d9d041632cc870c6cf02da03c47fe4d9d844a322a360c1ff199205ec07186c121d2038c0bd81ff21c2367481bc13f033536760ff8ca1196603bc6ce8d229b9b00940ed4d9d82da07ec0ff8cd721aa05ec02f825900f63674694827f0562428c1778fb7062e429431f83ff1a4d367602f825900f6100480a46978d2e40dc6e98d9d01b206bc6e6822521a1367606c82591d1219a40368073006e366c1d78d9c9d1306bc8764dcd9aae04bc6ce4dc5835e096410586cf0cda373234bd03701b2374c34b90f9024643ec6e290d30442088c8608e88a1fb03640d786e184b2025c11086e0a1f704d475850f98d2e40dc06c8eb11c163abc078816d075e1adc03950f7829a1aa410750eb858e053234bd0371ba605448758696a1eb3eb40f150f38cda01c26fcc12f1bf143c620a87c386560e6234bc0d9035e09643e190f30d2e4114110820b0d9e19b40398f571bcb0ebc7aa46978f8643cc34b804d01c606bc12c8de521e21b7a879c697009a04fc07181af04b23734878c6690d963b46871820a9b9b036436f80731bf20ebc6fb4697a17e3b4485f813f1b9a1a5c70950bf81b2096411190bea1cf06bc12c90e70446373436f90ef8cd243b681181eaa1cf03640d78259217e082c6e686cf0cda1b7a81bcdd3206e06bc12c8c8b044a439a81bccc9206e0544875c0e302f643a6091819aa1cf082c36786bd03d543961928388a06f438481b50e38442025a870c0e11a4540de6e99037035e096464582250416) (ReplayFast.packedGroup 6 0x48c0a887011a0e039c062817b02fa39c47018e7d1e6a09840d7805f00f605cc771470182a2041c37080e702461c0409180e704c206bc02f807b1a0e03140b1817d19c63d943d38f6899c709840d7805f0596091c10786cf206a3e3c6714d279a4e37e46d54d27824e04d47214d0781ce066a671ce4107fe391266bc0c503351b3608386cd1e62332263cc2490c5d1b360a881070dc2330469180e7035e017c09186cd03351e9e1ff8ee28d9b058c0bd817d1a1e1b3469346ff866e0cd42f746e1820e338c85e8e188d9b0ffc12346b780f6098c80f424780f6098c16586cc820f041c1238cef01b63c9a20dd013201e07aa123c107048e036c73c8107048e033c06d8d9b020e091c06d8d7702a21adc0fe841a8d6f036c8308e40848f33040838d7702a2091c72d4507886a1182123c6b71a0e033428382468d6f328406680a1013e03bc13881af1966335c14842cd8f121d6424a4247999208a606f8d22820f35dc0a88107059a091c114441d88621252123c271083a07f476082471af63c9c01b8ded1e4a154c0ee82210dfe1eda20ece631c4210743708d7a8a0f05ec81b441d9c4203c40b68271048e1adc7604229820e398c791816f1aee099c166807900be054420e81fd1d8240446bd8229006e1a4c7db86770cde4294045906500dd10767318f2302de099c8068e20870306a48779084859b041c6774229a0263882083cd7700be054403d81af04c23adc1c08271020e08a46b08037059a394473c87a700de19a42e28e031cfe059c76542cd9ac200dc073829104421e9c105909500dd08a60838271045207f41238e528453041c13882471ca609846949084820f041c787810702da0b340fe822904e2039c1488221035e09846e98d568837404477042cd820e05b41308e890cd2421403680371aae08a613882471c25041e13081af00be141c6c781fd020d06461da8398820f0bdc1408e2b01660b346cf8e31006e041c6e9806f045219a4335866f0d9619dc358820f011606440c98617083a12f463c8f98859b09c403d8687207641cc3b29035041e0b1c18b86312146169c2e28e46820f0e6c71580b70502367c7188dd30442106c71a8e4105ee03c487b82cd020e40b408c441b883e106c3694e359dc237dc2e287951efe00c40ee84090ae20e647bc4e3181ce3abc20085c51d6538ae138807b0522088410590310d02374c6cfc5c51b3610046cf4d8f8a0e0984744866900da418401b8d5698a3039481745078a0e19a413081af0d96082c11080e50d5b09c4148450784e242140728261035e01ec02f8247052208842e2820b1dc23c7477243818a0e39c41c081731c050e0675b850702a235dc6c783810d591e9e73c83af1cf51ab67288d61006e098403d805f0d5a01bc334866b0cde1cb433b86b10116064c20e8e788d5b39446b0803704c201ec02f86ad032639e42848e7a8d5b1ab435586770e5a022c20d8e7887031e9c73581fd1ca6358401b826100f6017c7af838100de19a439685c51cf2100473f43819ac200dc6dc8e03073609840d7807b00be03b481f86930d323edc32b81e5214a0c8c1c081f307f2314473b4d8f9c5638c433490851b1d38c681190029c5707f46c7d0111ca51e9e130900d1c051b4632684e50c89141e75b8d7702a2141c07280e70da2363c7b28ded1eba06bc1308dd304421e9c8658ed49bdb00dc1d583df00de377e831808a8da3377c13081af00f6017c165820f0d9e1b44818866d206a40ac3588681202638ac002806f1c1642ec72045079c62141a633c3af00de3196339873f0855141e75b8d771c6a07f413081af00be05447758f431daa3d2c6c780371bda3a946e98221045207742a98f5d0a0e1abc336806f07563d92283cc6718ca0a040c881931f32141c7b24ded9eae37b47afc13f20f93d5e01b807b01de374c11082910b8a03247b58f6508021a1c81d87650cda005c2d2806f06460e0c2ab839b07323d7a7a1cd7704c206bc165820f0d9e40d4809866d02a23adc71a81fd1dd6355c01b806f1c860ebc7204eeb9e8609840d782cb041e1b3c81a90131dd53d1e2e4862e9dd740447094e359d6e35dc0a88261035e3d1c71a82cb041e1b3c336908500da384c01b8eea9e8f38c4130900c9e87404476a4eeba022355a75bcd7702a23adc7758cc09e8317043204f3587fe39e2775ceeb0166039c6648d23196605941388261035e01ec02f80f121ee0b1c18b90a31f6e429420090fa9dd73bac6594f1da06210043404f178b5e1642771cee30d013c4e2d685909e1f05940b68e0a9e0709840d7807b00be4012775c27104c206bc85186931dc70a44818822104153ade72d8cc09d23100433f4e5b9aee343c83b8cb29c6305bc0b68e349bbf05bc0b28ea49aef05447758ddf1cb6338c75b8d771c623a440b280cf006e016c03c8f0f218a01bc334866b0cde1cb433b86b1011610740c94e3182a23adc6bb8e311dc6338a778c5250a913b8e0738271019e00dc84c866b0cee41e40444e3199c63adc6bb80cf006e3bac72d8f031c6219a484c4eb799c605448088eb71dd606ac0728e5b1e1e036c7718f0304e20a4470c85c5044205b40788f1304ca42d2771d0111d6e06ac13182cb041e1b3c33690111d6e00ec84c4ecb88021cb274dc4cb0c5d38c616582630d461b2c7158011041d38ae165816f0299))) (q (q (ReplayFast.packedGroup 6 0x7f48b78ee68fbf15f43ef47738afa02fc05881a3003200940f08ca9232e3854695806303fa216442588431eea143c706876b0ee6049c374871105560c7c149919985ee0b0270ace1519b604ac7455197a322160445b4ca98032008c74a919519513a560318ce71c3604ac74a5195a322044a3efc7d70faa018c00c802503c21f7c0e78eb8a3271f743ed84771b4b16043ec4ca980c6464c65481351b49464e031812f025232628c8c065231f10d423848b7a31e11fc23d88b6a31f232424288b0a31b1c5c1a8518ba0c2030c05f80651f4619248c4c4f9230f10f423851859a1604b46575183824a32ba8c0d181025604c46d351819b82049c7035039a07207ca7bac859031a212a3b4cf750ed145fe18e917d8e221f2a8bdc8b70fb20634453517984720a428a7d14f0f9d45de8889048a2eb018c186829d05813b1e0ff81fd1d8d45ce0ff87d4a2e3006401281e0a2df15f40f046558cde1c8c1d28387001201ba182c169060907b632a81eca2db06a413481eca2d71094879d0f30e751c6638c8730a2d310541cc51678ad242ea8b2c64b1e81458e1f49161865a0f32846c17704d642327c7c16d1f1d457e02e81750d0d45760718096a2b7129c7cd451f82e604821dfc4c5077e147a8acc20b0daa1e3c2d25123a24616928abc37100a215528aac18d1c433884307515389ca193428b4fd58a66174c2e88d070b1e0ee410384951faa0b3a8a8c9a3120e040c4f9514f8fea040c40c514d80c607e401580caa2971e8c3bb8542a29316cc3205147886a17ba156c34b055a115c2ed85df0a92449c15542ad8e8e1d2c3bd86f1055944562e885d32229451621e84ab06fa11d28a1c17b20511cd61e383f487c714942cb854307c61cd43be51418a5a084c2c7513f896a134c24a50af803a42ba89ec599039a0a1411b513b809e02726cac085010636527d7c5f91f5d38ee3bf86c9040535660e6854a9aab38ec6ac83d11aa938ee1ea83d91c7544e63da850ca26f132488e51358e92114a899c08501061a5a898c59f0c6d44be155912d8de21eb4304512b80fe006c041802b03c2094a894c545224f1dec3765125898e3b8a891c7650d0d360611382231b013ebe7d79046a2431e8c3749046a23f35ac1128ec8a23b021403f83f2a23711ec88cc43108a9443e04280810986443a88bc7d30ff2040c40e511588aa444e15591118de21d2a887c4370961442e01b806ca213193c7d151058f2e1dec2a151038a5617ba880c01b0056078287dc6170ee143e604280831e2543de042808120ad434615586f121a1439e01b806f20c61e6a86ec7890f8d39ee73d878aa1b73d5c22950d38b5a172a868c7ad0c15432e13a81bb03f1432613790baa18f10d4230846f08e2104c0c850c588263e32860c7b30de60b3a85fc1c1038617ba85ec07b04b21a1a85dc1b303f1064619581909d9b036406d8ecca17304bc08f50b78a02136a85ac6050c6d42ce073817b01954266073909582fa032a847c26d0472420e0da821ea0fb1f043d0507787aa0f446a14ce399c60e1a832cd4b025e34c2830c06508e5414e0718d48a06f00dc1ea808aa0670144089502f82da03c40a647b58ede1ed2814c08304ee032a346c3ad08a21a34037502581da03c4699468d8d1a042280fc6770111404e02e9014a02301542a981e0a01f03b4802c16d216e1a9c0a6500180aa00ca7fac64d0c813eae29a85ee9eff09640d5822304150df6206837c9efb059c819811e9ef33f2c3864f759f1218d27b9c5250a893dae263862e9ed3131c230411781e60562088c117003a04427b2c43708c10df61998398855b0ab42ee854886e70dcc010837c9ebf193c3174f5d809e0fa419683749eaf1d243da4f4389a612d42864f35898610dc2314f319f123c72793c6130ee13c963a187770a86176c22943e5897e0d341f24f23886e119a169c2fd05a53b9626286010a5a0f1c2558ee50b193c762cf86349e1f10d42324eeb8ca61482772c59f099e18d2771c43508c53b861b585549dab0f1c3804ecb8dee3f2c8244eb7842e3ee2759c52d0b193ac617b82ea9d5f13141e384aa9d4b1dac2854e8985260aaa73fc4d3093139f603c807d1b5610c43ac8e7b8e8a115273cc6010c1139de13b83169ce31e8c3044e5b831a1442722ce450555391e298852f006539162e986089c8710f42564e35851a427a718c2f30c5d36ae25b8daa9c5716e40654e21a0a20c7a70cc2f7063d384e10b858e9c17085c1744df9852a0b526f6d04d0c11374e3ac87a50c1136ae218849a9b3f01fc07180ca9b3718b41f74d8f898a12c26c2c04f013135ee06d80cf01b236126bbc389211e01c2694d02d0ce90c1612e83190609343e2fe81e09a0f14cc2c64cef807a0e841c48ce3a11e01ba664c02302b5147e276843d0955146628f86250a3132ce0b9903e8e0310f426084dd09551b86079817902b11b3606a804307be0232114c15902ba03ec25541518446426a083c10702a238848598cee82a3041c0a8822901b639040978f7c845333040a8822919921b340a887010dc11b3666481510dc2041c04f8ca1196603bc366817b04c206bc68782cb20491c0604f8261035e32cc69180f101aa322c82282212002082a366c0cd21d105460a881070e021b323d3c53b21051c0638081370256390a380ce0b025e3ac20a8c6e1020e) (ReplayFast.packedGroup 6 0x9148d7450f80c63c5409391728837472c20d8059193e049c07f8773233e1f8a20dc059011e0e941d083a7073601947bb8473099e46447de850f0c1e1eac3d6876f0e22106a287c0631e2a3ef442c441b80c63c5477381fd20d2143a1a0c6910d2501660478c9f01fe01641d1839f1a32106c1cd802700320d048c883748837023c02c839f0746346464f80ff0736106c41b8027003244948c9441b8736023c02c839f074634640318ce5193e04a407f80bf00ca008c23e88d508e6449427284cf0fb63ef446b814119b246fc82581871156056c0d482ff0f5a330c20d871103f60c821a0c06508e646a42678773119211dc23e88e680b31ad464f80ff00b21f3a0d2c0dd2025016635a808f193e0e6c695839d07fa346c61481a5237a31e402c81730682344a02cc0ed00b2405403b807d191e34941f491ba98f32f6c06a80e1191e31e468143418736023c695839d1a3606948de816d198a0b6c1a04c2980c6339c12d82691a06171469746df8c9618ba35acc9f024604946658657817e02c40cd434197b63224317433181da40fa0eac16b0325030e0ba903e811f0d040478c9f00ca030c0ea8f3f075e3cf20eac331193e023c06c8657024e075478581ff04b61b7c33886e51a1d075632b812701b200e41cd80651e1607fc36f866b0cee1ad48b88df303aa365c1d78d9883ab06a40138019011608ac1e781d50a7a0dda32bc0651c7e0ebc71e4331811e019432b40c38736019406191a7238d030e07f83310b8a0e6c0618065004e006432b837506ee3cd42a683cd0b19195e32b83af075a3dba32bcf7107563dea198c06501820cc47a38fcd048a3c2c6f981fd0fd10cc605f80b106610d060478c9f00ca32fc67e8e99068246ec0328c2918f20fb468e434180ca382407680631d1e03fc6e180390736016401380191ace01dc0678dcd0cf202240458221079e32c47439085035219ac32b900706820424753844706e937360328d67019e382407680631d1e03fc6e18039073619b4347908502123a1c2238fbd1a3b3a9c1d58eaa99fb327c65f8cfd011d343e0588019234933f60328e0901da03fc6e180631d1e1b7c33586b5200e19dc01c8109088e3aac03180651d1e07fc06c839b0162009c00c83ab1d523ef41ba83791d0e0f3c29e81a9011607548718d6699db13141f94ce185fa46fa664c065003200946878c34997f023c64f813121fd32c600c8dcc811f327c0328d2100ca32c41cd80bf0162009c00c81291992111c2288d1506ea4764198806517aa023c31781a519131454830408f80ca32c4076806319c202fc01191d7207e1a4c818808f197e056416d82c705be34346768267035e083a047c065196203b481f86930cee009c00c8375079e018c67080b100f2023c6448f5d012e347468f824304920fec67e91d301c2405a047c03f201e023c163822105e933260328cb1025203fc46a8cc9191202c400c8099235220628ecc065196204a487fc0ff0f9d33260328cb101da332465f816d21fe476246ac0651e6a11cc26784dd0ee62326464848311a9476601f810885b702fc01182daa3af019465880bf004605cc0b68d0d197e0b6e16d8158a37b009c00c84c723791a5601f80d10d2947562f48466a3a7096c1308ce898f3030405882910b9231e2214c6890e7e10a28e8c1a903d51996332860ea39f1bc415751cd8bda11d28e5c4cf20c1472606c81ff04b61cb48098669000a01b27a9c3af1ea5471e63a83ab18d54716893854aa387469c63846b984c21ae28e0c1fd070146fe83e904aa37b13241ba51bb8162006404c51b9886a3da28d3c027003217fc2fe83789a47348c1ec8c8ca23312dc88c512da25a4122754cea7074a3aa242cc8591dcd327e64f9191234d46de2658506a317174c1554f0b80ca018c786918b1e1537ce76f83af1db9327e8db8065193e37cc1d78df48f9f05043e7485983fa21628dbd1b7074e0e946fd51b7994a0e8c65151b58e461c847db903b001640fa8d9c5e908e146c62928542a0d3035c0318e491e2a3b9c0958167007641a48d8831d04ce40328d8c0631e2a1e7c72451af9dce07f478a51ad8ab23c528d5c6e9055d46a62658ee29f7b009c00c8fbca34f008c00c8114a34b438c14451718aa645c28d1c5fd0c5d46860958dae9b87019470481271b85467e0d28140a33b180431a519b878e16328cbc2fd1fd946562f682c0a2f7008c00c810ea2df05b480b4cc9817e33227bac7a31d5b1ba41544e15839e411a34ac08b0d2a04226d2c4bb0a1935de00a80071aed35662cc8d588fbf19a438e83868fbb040c22d4773a32e1f7c3b987dd1d5a369405f80b1034600640128e9503fa45bc70a4ead817e02c40d1802300321f547ba8e0d024e46523efc773232e1f7405f80b10346332c2c0917a8ee7465c3ee8773017e02c40328063003200940d187df074a3ab4786919b0fa91f7e1cd8065004e0064690839d1a3615f43ef4ead80ca0e9471f812b1d5946568ca8dc6a33715f40fe81e11dbd1f768cb85810fb9465e16181a5028d464e2be837899df0c94677518b80ca018c1d183af19c11dce8c582c30ee5462603284709953449c15448b78dc60a223efd19106f11f763ee9191116d1dce3b987de8fbb1f743ec919108ee1f6a3efc7df2322464a425c0c3017e01948c447df9a561f5400c80250fbe)) (q (ReplayFast.packedGroup 6 0x190294fd04b253b3e4c3d185dd1d594a6e2e98ca8a53303fc7714f6583a2073c50f4ba789863d925bfcba7097212d45bf4ba7974e12f45bc52978a6e17ba94ac4cb08c14a4e0e881cf14454a4650484b514014a3e2f9904ca51b268425a899ea5171084285504f8be6413a944ca0b096a280a943c9c5096a271a942c2850cc537b62f98deca50717ac1745281853a405a93fc4c3086e118479a832d00a60dda93dc60124f549f625e8a06a41b483493dc60314292e263008603171149e60c6890aa4ef072c5295129a2520aba93ac9eb097a2822939ca05097a279a938c0ff1e6949be25e89c0a4db282c25e89eca4d7268425e899aa4d3130c21b805500a2119a758cfed02923ac2933c2851f3149965c884b916e9498e2fd829d0bdd498625c89e0a4bf17e43b8525d83a248fa92ad25513dd496e14086638cc6182a92cc603209d495e7e18e78a4ab12d44f852538b321dc27e9c4b71fa544d689a877ca4a307440e78a1a9fa70d347e94b77896e12fc5bb524f896e12fc56a445582061152926c4770696114a5bdc4b7097e2dea925c7790e19492602a8378a48f10c486d5245896e12ec4fd52438206445290bc479242d49062648516a47f072c524523da226116a512c1cf14491c1e38387a0a47714943018f929fd30bdc7f45239839e287291bd127055d1a460c68690a46b11e44eb5233853a0af2918c43d08e9436e2fb90daa45f040c47e46a18976268209ec74b0d4204f2916c5d30c1511b61c9846ca457180c30552298502489e2cf85caa39f473c310433b8062008419d52258f161de442c441b830e147219dc33b065a106a911c5550afe0dd2910d21f13c212f44f8521f897e12ec4f2521d809a026290dc281049948661a68858a29711e488ad1152295485e2fb904ca42b10442e55213839e3dca1f1c42107c5484637786f10e9218842eb8458a41f165c3f45149a2921162906c5f91bd937960ad8de4a4170a74904c30b05d1481e7dc920585d205fc0ad4fb19f621512901c27f0b9548067a387fea3ff172412a51fd8476172a8fdc4cb06d611828fcc5d11fbd1db6286876d0c1147de079810ea3eb17cc2fa8af88dc31b8428d48a780b2229a446c5f30bf22232752c7571d4947ce0178021022547c607f82aa8c1b180430651ef8bf6194431751ed887e00ca306c1030c1947ae1628c30a3d338d42e54fdb9fb63b427e7c2fd20963f3c7684feba0923fac82551bda37a1f1a7eecfdd0c6d452e30487a30dd21d0c8a551e78bbe11527bacf750c1d469e30991a6a3cb1e8c307518b8ee21e2c3d18fcb2316182a7abcf5708b1478e18582baa3c3040c48651df886244fa7e8c431227e18047e851dd888217ba7e9c4311b563f4c22951db85ee46fa8ecc10311f5475e2f480fca3a7038433f51cb89a646fa7afc5fb1ebd471e01081e08a3b194c28e4fd19fa2182a8e1c76d0c1d37e66fc8fdb208d41f683e8608a37b1e9482551bb8be617dc57351af82f2032a8d3c7710f46412a7bec05d1ef946960818904a33f11dc23c89dca32711dc23c8b66a2e7379c6e085031bd5202e02c880aa223116c88882ae91630164458517181e604528b5c1790341455613c85caa237446c37b514b88aa45262ef82aaa28f184c3008deca09b4134307511f88ee11e4567511b8f4a39e249bc47908f624da87fc0db22d5438e24391548d6f05bc35b424782de091a6cbc0db1b2d32fe06b8cbe8da70344369465581b619526c0cd81223d42de21e846e87c70d241f150b387fe42da32fc0db0cbd41a607381a0a03712dc88d4735898a1cd280bc5ff228d3cee06a8f3aa02b09c4859500581e2401273fc4b51cfd082613182088f7b037c3de47b7806e1eda3d8c5f30f6134be02a8d2e87770fec1dd4c9f8302327a287c1810a1d235607288d49cfb12dc73e411980ba04623cdc0cf0f35239e2b188e6a00f192c8a44fbd8c92190a7cac2751f293e2e2bc88c083db15640f64f4780f201ec6fc4f3f882e09e40654f3d83a208d2785c29d05713aae3bc85449d53137428b4ea7886e3da274cc1cd0b323dca747c7770d893a1e016801d03c138f62f682bc9aef402c03741ed9aee07b2704c417030618fc27c4df38c9a19126e6c0510229370e25b84bf13c5366626384629b2f0ebc284842a9acf06a413381ea9a5f08e42a981b503bd045e0c081169a4b17bc1978d1d8a6e00ca3dac6010f690eee19383d10775343e2b2916899fb03ec2548160997f05b4095901b1f7532c63208316993f103c25384f8991f14e41e2858c99133224647897d039e2632647c1cb039a268a644c96312ea07444b24c798042043a614c2170499239e2f185e911af3fcc13781f891ab08f4464c04f012d22ae390838690b3165c2a147e98c0614948a5860a811f149430587a30eee1e6430c854280b3023c02c87e9074e0e9472447e9996e0e8c65a47d58996119a3e7c4b70862114a3dacf8b0c691b4e01f86d28ee703fc89246b58cc6183a348c7b50a21143e253815a834b059c0d2441b83b615521c0c64b0c81016664f808f01fe0e6c0318059074e0e841d281272386106c78a8f77237a143c0a086911e9203640ff825b22e20e0477346918182018c7a38fcd048a46bc3f4450f8736106c0478059074a0e9c1d08f77237a018c8e18c9f024e030432985210a1e3d247a387d51f9a) (ReplayFast.packedGroup 6 0x1540f150dda1ba3f7a9b5c40f07994da62f6846e92474da44918479123d4da62438481151d4d9e26583f6a6cb48542d7858ca6c71104238536180aa3b3a661c0d901c2330a341c05b0d054d7e2b48190a63300e407780d7029e4c64037535d810609d4065535b88060ca41c3535981de05940a741c3843e070c2c6468d80721a32090c17502414d5e296858ea68f4d1c38553558b5a163a881d1030a194d4e17b91029aef0364038411981ae046401c8d76a6a314cc709534f8976452a954c29525514d3625e8770a69703841905349877216329a3c6f5268b0a541685343822a05023b6c4bb08f21db29a0c063267f17ac15e51f18dd2185c14a87810ee212cc8f8533d8b5a3aca705c2f31c154cee19f83b6a6730b042f68470a4ab15b459d465d835219746b3465587fa1952187c64b061d4916922925498530bcc61450df81a2437a8fac5f923e94cde3288fa28b5309ac2d4408f8bea023a8dac05d2369338e1d5803d00dd046e0958655074a3edc08d8013000a338a8b7c07922dd494e2fa9252a66b12e43c54e2b898e454a2dbc5b71c554cce2749164a66309cc84c52c7a58e4bca997cde91a16049c7194f958b1e3e542b7532d80fe02141fa532b81020214258532986fa0fba993c471264b4bd42375323953a4772990c46f263f17b415d5247896e491a98ec2fd15514c6e2f582baa6331a943355317899e146a706c5311c19493e29685549fbb0bf47ee9046a30716c497f85ca95bf493c56f84b915a546068c08cc72306326a98ac29526111dce3b99048a6270d7c21c8466a62316ac2c7530f8ba63f7a986c2231da14c2e1038ed0a5e3020404182eea3430bf49784ecf810a46826c3c4f9193e35fe0c182ea9ae335c478d8d87044e3b3a6b8cd71044608ac6bf4d719ae20894762530985fa0b42983c4bb0a214c1654e9303887a17ba980d0b1095d488e0649222a5ff09b4139858ea5fb09b410f4f5b850a0812356cb630d5932fe7518d0b1eb63d647368e330a0632fa911c0b705213cee0218f3aa3430cb40194b95865a48541e64b13879a103c2394b05972a2c1423e8b12972b11e45ca4e0d803e00c491147059c1a371c8d08ca48b4f169c3c787049c1b049465b81311c190496092812719954bee2699264a5f30ce41e646eb8dd60aa2248c6f50f32124416851bb8bf246ea97bc27b03f14bd62098398a5e70bf418f52f195923de482352ef8a5a3acc2c981b516954b0e1e183ee9d8f2a742f74691897a1a42668cb4b1d652cd659a8cd11d8e3ad28e4c1cb19ef0a141174ba18396080a5cac48316012dee0e5904696db060c2394b63816a02cc18b420d807607f41064b4b8b2616c410f4a7d94fe11e453e4a9d853e2d2a54ac06301822dea541ca83153a11dc54a4b35966a33da5a5c2a10065213602c884c967709f40fc4947928e25142438b4a928f120423c8946963718d431d860516360bf459d4af580be47224a6caf5129a4b0c5ca4b35840207ec66e4b2588820a842f74ae796da2d8c5734b21852a3dd24acc959164a2cd423b8b3892b3256423e847916412db65b68ba108ee2ed25b1c47d08f22d8a7a6cf4d1e5e0c6475152ed85fa0b3a67bceef1d8e33da975c05302254ba617e82cf20b218ea866c0f521994b9e0bd8316a5cb10fc19e52e385860ae2970d04705fa3f6a96fd12120953a962698ea496f702fc18b82be959f182c8258ace96f32de45bd9265a37a46725bdcb7b24c9009e00c802700ca0dec1db512983a244a248ed2df08fa120448e52df94fa122448f51c5a38a0aa294fc1d1253d4b761868ff6a5b70c3436852d989ca401a91cc1d124711b7636e8236971f1cbc39c4b7996f212dc25c8b7296f32e3c25f8b788a3b133c28e441b899e106a59fc34d167d0c3e18785b90c852cfe1a58b3ea5374a6c2a24d1d8bde14d629a8d1ca5af0d6c23345498b321522758c7a30f421d5c7c48eb1092d41f6300907c8a9317d40e8878b0ef23f2c15782a901fe17742a48466a5ab015487a52d387721252826c479097617d482652d181c2109a967c64b0c854b36070825f0ccd28960e88a2514d5479e09982ae8e8b11ec081878b1fb21d148f34549867e15223b4c7690a193e8e1618fa28dbb1b743bf4911839a2442965c47706961f3a3c8c34b0f214b267f192c79ef20aaa889c4f5072211ca3c8d1130f2138660c68e18a58b11bc238841309f14b0e2428b50a58310fc1c7833ca28f17cc8a34ea5896a3a9424a52bf887e17ba95ec347084211dc7f0cfe10f9d444e3ac87450f9d406e081911320351a462108690a5770cfc3e752b9856a0ba295bc7710f8a18d295ac7710f8a18ea921c1032035447e2409242a207133c3224fc3831a0c825cbcfc30c111e46218879086eb007c018837496c3174486d4b318bfa440a57acaf512992bf623c847d0902251a57ac47b08fe2d82573cb9709062d4a4acc95916612b3e3018afc95930a1418e496192c22b3c57a847715cd25864b0911f09062b124b0cac908fa2b824acc483163d25364b0894d08ee25623ecc0590fb14ace17582ed01064ac615182a500653f662fc8fd8a55f0ba42c385eea55b17f436f52ab85264aa6300912e8d23121434851f1885e177c8f8517fa2fe18da953c1cb055147c68f88466a54b0a7418682e8a48f185492352a380660a8c69252a18c92)))) (q (q (q (ReplayFast.packedGroup 6 0x7be5ec84cf0c5217ec2ff82f704fe18fc6cf8bbd07ee0f7c5b991bf16e906c60f885e508e20e4c31185cb076a24a49e281b1011e048c01c831b00de19a4365902d0d7e1ebc15a827f1b3e07bc31483f70bfe30546048c1317c207fc22883df14851ebe494808f0246179c31582c104fa432c0fc90bb1b3e0ba401681a702b21ebc1988c0b180e2f84601822704111ebe6088f1118391afe047812303de303218dc0db01b2315a0f8c1b10a7e17fc48e89d283630e6c2fd85e508e217f42c18569127a1ebc1d78c470736023c49485fb0a7e17fc4b085e508e224f43d783af0bfa160c2b285690aae061c09185e712b20b0417b885503621afc7db8c1503df03b408e41b183de07cc0f881b103fe0aa47bc831a90ab09a463f41ef835207f40f747af8bca17fc2fd84710bfa160c2b285690aae023c0918bc117922f745e980ed04d2436402a8bc7023a06a46ce453f8bca11bc2678471082613944408929011e4eec0cc81970bfa179c31585fb0bfe14fc48987af119e2e6c5ce80cb25be46fc58a82f7158d1ebe0478929032e06649dd88810bca11bc27284710826133c29f89130bfe24d494d859911b61ebc42a8a1c91b7178c31185ff11b628b23d7c5e30bce18ac31185ff276a1ebc51649358a7e4f0a489c5fd0bf617fc4898b9b039e292a489c9130bfa179c31585ff10aa073c4678b33173a032c8df82f705fa24d458a48558bce18ac2ff88551476293406591bf05ee0bf451a893584220ba229fc5e508de13944408929030e17f4224844f15e60a9c64489351d2e14fc8254e979422073c4bd453f8f5a1c443d184cf0bfa18ac2f886130c0246fc8d3879905ee14fc4e4939725e626da579c929011e1794237847108264eec0cc81970bc6188c5798929011e179423784e51102113c22484dd099e11c49dd8199032e17f42f3862b1d2e28444fe904b1d624b7c4db4e97a536165c74b913710293a5e20985e30c4628b2440c929011e4eec0cc8197030e179423784e509ba265c2f2846f08e2104c2f1862311022bce9de8a2da306032a440c5e508de133c23884130bce18ac2ff8a2d11022ba406591bf05fa0bdc5568ac784360ba2516c5e508de133c23884130892113c23e8a2d07262b3c3d687110bce188c190831f05020bdc160914d14cf09f42e54a2d8bce18ac5688ac7209646fc758931c92bf0fa46c24957945a2bcc0e68a669297015474b837892733d9493b8a98926b17ec9ea81cf12f124be2ee82a89253023c48fc0ff0281244e48f85fd0bfe244c50e491f8bfa17fc92e491d8bf6467c504847d13ad24562f284709227073c54844978bfa3222164c1cd14c5023e047813502522f02047c08f0bf6242a047c5fd0bce18ac2fd85ff122624b449b893312621144224844f08fa4f8c495893927ce180426784dd125e15e449a904b237e023c3d18eb10eae24a4164849692274fa448985ff122a073c48e891f12ae15e44a2893d875a0ea45ec491f8bc6179c31585ff0c0648ac91d903d0f42166414a8f89123e24f470982170b3e16b4174895b05ee42d248ec5ff122a073c48e89570c064f742ef903c923b17fc48a85e30af22514241895327c6256c9da929f127a4c4448f491388fa112422893e90bc617fc4af93e512264f749da929f129624ec48e9311842e4c424afd3e927da112422893dd0af2257a9f6c44f08924fa42f3862b27c64f9c26784dd11e6243448193b520963ac447c53eb8c523baa9f4c5fd0bfe45429f3c6290c46145a9f2c5ff128e4f8c4a74f258b323c929f1c62922a54f862f293df89e211ba9eec5250c06182c04787a3054e1ddc2a353db830640a29ecc3ad075e31ba9ebc09304a91c5638e87149f3f3e7c9ad53d58bfa17ec50753d3876a2f4a198c17306614f462929104a79f036c67153cd879e42ba9e5c19709ce146a9e4c4f522c94f1e2fe85ff21854f162f2817d08dd4f0e2fd85ff13ed257e23c848112bd4f064fb8103134d4efe2f2846f02fa05029dec5fb10754eee2f29188a773066429053b78a66163a9dac1cf25bd4ece29985bb0b1d4ec6079850ea437081c90d4f45852a3d129d7cd8f275b045c2554f2583a24a6a738cf251ce10ade2f782b70add4e669cc8ee2a757073c94d4f3987563ce2991d32300654cc620b9330a75313dc32253a7882e103c6834d7f830235fa9d2c43d25f14e8e12c90a4a53f18042cc929ea74317fc261862ea73f134c8ce539d8bf2269a537c4c102b51c6619383bd0e320d4a52dca6f14b6073c50c539ba24a131c9ccc05308c14e5e10b82ed05d217ac07c850f0b254e562999310a72716ac68341ed881207b2517c0cf00e1288e52b8a2f03a2288a9c8c1cb039a2be29bec03b26f9461601d806e9c67461409b812b1c654e3e7f981f8a71b00dc044538b898e3baa9c4d0cd021d08662df82190b1d4e1e85f821ea70b103c2539160845305fc1728228a707103c8b05381837642a29bfd0bf1f91406612e9018a6fb0804036537b8cde1d442455379806e01ba38dc01d0e35357e0c081588aa301ec03c8d5e83c715440f1471b805e0dda33ec71b0cf94dde5038909031a272a5dbc9df13ae134c4ea4b99975e2e6423c8bb6a6eb10d42375373881610042855371878e363a94ec4c109c212b294dd29d0b9e4a6a94ed29d0c154dbe06c88b700e14db61fd842683c7) (ReplayFast.packedGroup 6 0x164a044c089011e47f45e292c701122f3a35dc4f11f35023e04781870112051c8fe408f8d76061c047862b0bf617941628141173649742b48470973717fc39146bb81121aec5e447b787fa14241d1842a8d771aec04485fb0f6e0b140918bc1177a01dc0688bd90b8a2f741348b9a979730ec0238bf48d771aec3dbc5e705791aee3db823d0b8a1aec04485fb058a048c5e08bcb17b201ec06f8b9b88023df23dbc5c501122f7235dc26104d2313233ac07b1735022660a867500761aec3db80db011201bc334902d17d62fa45f08bdf008e2fba5f0c5fb20ce2f845f38be297d71aec0448c3c97cf059c08f40898f6e036c35d862b0cea00ec2fd822102460b1460280890cf21c84336807103fa31042e2925d0ad2318c2ab8c5d08020e2a3dbc5fb0f6e048c1628c5e8f6f1aec11087b717d91aee33a85fd0bf608841cd85c50b06155c5f38bed18fe1aec623856918ea0e9c63e46bb819e00ec0fe916d203e1aea5f3c5fb0bfa0e6c2c185c50cea036c1d783a517ce2fac5f88123058a31825f8c5fb0bfa160c8428c490ad231da5f5c3af07560e6c2fe85ff044219ac33b879b079e0dcc6384be78aae30145f88beb024615a45f381fd210a40248b650e780aa0dea62dc5fb18b5332606790e6980b17ec1628be88ceb301433a4c5b858a316a602c239180919d660a8be50cea30d40918c3d84421eda61ac5fb23d519d660a8be5019e01dc315825300b618a42fe85fb0bfe0a3c110839b0b06171461c8c3d07560e942008c33186a33241b98569079e0fcc616879b081a09a433a90a102c61cb28e0c32721bf0f4404f90d98e7242be39783bc986330e41d78c3a98571b2c1054c1980a6045260ac23d180b178c5fdc5c50b1d1c8e0258114813f0f449b6408f8bfa17ec7438723011e03cc04f82c5027e048c5fd8c3b180e306c61190a30d363edc39f866f1872035c2fe85ff075e142486c93cd08592fee04785fb013e0b1409f8723185617fc2fe8c19215e00740178379011e17ec04f82c5027e0e6c1e781230e4603ac5fd91850cd219cc816873f023a301460a85090859306639185fb013e023c1628123027e03cc6158bfb1832307c60990a31f6e19bc9ec91849857036c06b8c2a983317ec04f82c50246023c09f872301d62fec1d691850cd219cc816873f023a30142e28c15183210046cb4bfb8bf6027c1628123011e03cc3918c2121be305c7da9184813f023c2ff8111011e1c8c14785fd1d0e30c401d809f004600a471a814707f22fec09181a118c213ec5e18c5e97f717fc088409f818e023c01180290bfe027c80a81470221027e2f382ba811f027c2fd808f058a17f47438c3117f617f42ff915111ee303e0e788f2813f1c8c2fd808f058a2fec0938c0e811f048c04787230bfa3a1c0758c3b0076051460b809f207e3edc33790df00de036c63e50df8e4600bc00e85fd0bfe0e6c1bc8c7118cf0eac63e409f814e027c0b991c118d20ad4624408f804600a42f2804717f64efc0478e3497f717ec1628bfa9787036c6334a55839e2952391cbd9003a47f4017802d0bfa179c2ff828d17861c8c96f83788e47437c5e1828d17a647f401685e70b8a2f74200872325bf15e40fc82bd258f04fc959cbdb008e2efa391d1fd1782048c07585fd0bf6160c2ab92b317aa0c941c487231f6e0472959c0230052179c2b482c1072e405286fc01d005e17f42ff839b06f22f4c1d48bda978700748fe8bc10bfa3a1c5e3812301d600bc2fd85ff178a2f0c1cd83790b0617140b3903f17a6155c5ee8699073a07945ea8569179209a40d481f297872f1414791fd024603ac86f80f317822f0c0b6903f0d361cfc95980df085a14245ed52b3805e00742fe85ff2565437e5e280df0bfa0a3c00e802f0bfe17145ee840121be1ce421392b3879e0dec5e983df01322ef286fcbbf0bc6088433b90df177a08f42c741d58d62075293bd055084d497686590c904a548ee16282baa3fb17ec1628bce9a5334a408f51d5809e4f1a86cc0db230a338c619501ba02646d47b2c013070d3c467dc817f05d1146e0cb851a9d6324244fa810313493ab68f089a8999f333c4794d9d897625ba667c973031a25a2642c4f9173a032a641c0f902b130765149251147930462cd823494f7165c53d4c0b87ce127c9c142ed810a020c04082ed05e218b42f684b09813207425f84bb102a44dc4144c0389960dac9964bd1852a406a1b3c3670a0d2e7605e80b9010a02049804b9b84c6404a5bac295258d2dce390935a96670a749784b158106020414e8fb895e72bcc641822319092bce1128227199d2b1e04280830b25292e31385ad23fa4d5251dc4cb06d647547704a2d936a12ec4d84961805e110c6c78d5f095524f6179823d04e20bbc0bf80ca926b27dc25d8a089253187c9d5491d897627ca489c9b3096e26c246dc9b3096a26d2467c03302ae4aca152c52d005e085c1528e130d2e3ee420881570799220610b82f31852094c072809890ab14c40eb8ee08f5f13bc32046bfa196239c2c7453f85fa4d1c9794341a0c61e6a047c46f082611c2023d3bb011e03fc0a2853f1252011c9e2906883e31ddc0f7cead0bba151a023c1f10bca011c1c884708363165c94d40479252023c0f881230c4617949e2847108de0ed42e581b127a62f04228804701da07bc5e883410661)) (q (ReplayFast.packedGroup 6 0x350403c826720ca404a634cc5d1a7916a66408cb700d234e413381e91a8231a463f85a8996f155c5f38d45018e32dc0c88d42996f41946a480691a72017c0b18ce30cd240b4396800b207e34c2656c39d19fd2f9e6988d4b1a920ff40348d3917ce34d40bc817b190234cc6a080db0f752f9e6a480df196e04b45f34c7fa01601ca634c17b18d234d23b2c0d9190116a60bd817f1a6a32fc698438d87fe35220dec56903f101a6698806902c603146409065037a035c6a590b91f6e19bc039806d074e00ec6a291671a6d06f669a817b1a8205f46a681791a6603140de81f919e2155c6a790a30d321d942d441bd9a6a05ec6a081791a6601a40de81bb1a760bc4165896680d301a48328c80871704b46a5406982c603146408069217607e48658cad1a76353c03d82651a6234fc15a8ce91a9234d463f80db02f2409480940699a62159c6a785691a8a10246408d451a9e155c0b1811f0d361c9c1c5838d00d2003c009901319eb09ac19c8d4099e303148544cad9a6e08046564ceb8d361c9c1c54ce99902035c6a080c517be33a469b82011a7a17146a7826b19d635142b481f9219634ec055807b1a9a102c7be4ceb82c609ac20491b51efa01ec0078d3b071a155c8654ce99902035c06281b322ce42ec6a285570ace353c2048cef2022350a65fcfbb1a6532e606d8682996f1edc39f869a996b0ff46a44cad8b8a34f2579cd4f080203842ab82571a6201740b982891a7209d469d8af321790a260b9805d051240ec32d86bd002207ca144c00b001a40e2111c25904460a22655d00b20f531fe5ef83fd07fe35140558d4c98d304ac6984c6387fe41b262fc16904ba1cb2197c32f200131762e28d4e989b095c12c825b04be34ec69c93811a9d312e5ee935b0e4240ec61ec1751a61308669e820101c2097c8658289044634ea60ad05319022f74100803b180b036c0384bf181c210aa5eec3a31a951e365c98d3901c21e343908765081201843c78557219642ec69d827b129a42f23c7c3a5094710241c5438984ca4562050c5891a9e3534205826d052208e410b80a11a6e34e413485a50f1a1af48b681fd190102868658d490ad2028219cc2b51a7d028613690cb0b56353c2008557052208ec19c8bdf1a8a172431784a30f1e031c1e683cf07ce350c192839d07121c9439087650e76169405084268f1f432c6a280610b56353c200855700c62f7467e8d411a6609ac03c816f0b4a1e3c3448be581b632025eed0a11cee4e9c8b24b9399022bf6070826903fe07b61d281ec95e71d942d24a8d9a62254e832900c929b35044a3c1731a6118f631e86c10a2d1b567c79075205d1b2e1da8d0e8abf2b247bc92a6871f0e3c68d83a51eed0e3e1ce83a11a550cde4a6894715fa12242418952811f0cdc047818302f6160428c838e866f15b420a837d07320cdc2c9438f811e05fc0c1817b0172018c1c782b526ea1b2c220855f006606cc5468af30daa044c8c08dc91936379c6f591730076089a579c0ff02864604480890508f2242a546c2b5197d1b5608a81428d97023c0c1846e8d2716642cb8a8c848f12042438b92841348ac3838246815711ac7f9408f811e082405546759d46331c0978e068abf007c92a42478a4a157a107c12f026a04dc6d142098ada0df46c1843527be3e6a055c0630172023c1999255003e161405583cf1f364f8498241a7987230cc1ef8be4815702ac10780630172023c199856d04fa495400f8beb036600b41be8581016630141108fcd012e35c2055c20f0ada09f492a81a701560604235938f189631a46108c1721c20822055c20f00c602e404783330ada495400f8beb0366069c1be85810736058c3498185058a048c09f85c5048e19d40558ec51c4a30f408f40ab80b601ec055811f1c9238dc7258e2f189a0ffc12e867e8ceb34ac6898cf31a5a32dc68180e107fe03b433a42479bf6376c6528dfd1bde37846de80e107fe016c123469380c602e404783330ada495400f8beb005a0df42c081791809098e1798f10844f0ffc5e140ab8d261a6c7db90310e7e19bc10580a10156098c8c284271dad083e5f8808f082a15b423793a506fa0f3c03180b90666495400f8beb0366069c0168581073617149af8c0502f20b140b180b302461b2c1108097041e2bcc62f420f9af61b546c0820f21722f7411382231aa52f766a882251c1d083e13186931f6e40c4337820f230a4de41658d5c8dab35ec5ee811f1f6e19bc8c293791ad11b2e36a86cb17ba047c7db8c3d0cde3b347618ce31d7d2f7602d8c4d1c3e38047118e271c3a097403c83ff0cfd1b2e5ee8c3d217231348c286690d96082c7bf82631c512f765ee8ecd0416305436746d598be1b5462e8bdd04151b5636786d5206a1cfc08f8cad196a32e407085010859317e6788ceb195633a465d8cf501c209741ff916e98bb082c7bf826319f1313606c80db1c5930f63498fb7206219bc8c280a101b2036c1058f18982b19b481a806f217200f47084c05822a05041624bf1811e15b413e9255003e06cc20a80b309e211ac7cd938f0c5618a42e2935f049a025c1fb4bed88f2271a5f5ca9d05752fa647a8987020625f25f1c64b27512f865f08df707b235225f0c3df07a2351a5eecbdd1d76097475e4bdd84b2098c7644bcf81b643cc04f4b9b81ba0542047d255037e) (ReplayFast.packedGroup 6 0x1c743c741bf835e35140508281190201a485d8d370076080439886710dca30840fc8bdd229906be0df856900d210548a640a1990234f405081af1a7209bc2b4838a835f352469e80a100ca01a413681af08020fec6a78d4704e6021406541af9a7a317469e86bb03da34ec1308d4917ca320402d81f303da34ec0d78d3d0d7602a44a682710b8a0a446a78221071109b60f68d3b04c232046a48be51a7a028435d805b07f2104c20a8d4d1a9e30f40f9c07b224507b664081ed03fa34dc0f98d3c83db35245f28d3d0142019435d806904da42840f683f90826103420a8d371a9a351c6a7807d22da09a40f2859484db35245f28d3d0142019435d80691a7601ec13086b90d7a0794213826d01960fe42098d4d0b2b457c698426d810a09b442f44279a7601ec5f28c8100b609cc1388d4f1a822534674426d8ac215942ca41ed9a9234f40508065190201a48508d2f081a350c6a38121807a0eac5e740a18142351435d8c8100d235245f283a507fa04846a390910e421cec1368d3b0106427469c85c5084e353c83b826903da34bc0fe8d3684db081c0908d471a8a3524050806904da34e44738cf50b2909b635d8c8121221c7c81881af04c2197c2e28d4f129a2f9c1389078824302840348085213a34e46a28c810b8a353c6a4826903da07f469b85c917be07cc090862f048a4d5c0ee4121990209a40f681fd1a6e07cc69d81211a9a0ff45f286bb1816350c8328cee83e709b48bc40a19a8a1aec6408bdf07f2488c2e28d4f1a92319469c88e71966351c2078d4d024234ec05081f30bdd32ce64083a517ca01a484887210e7610ac27d8d4b03421edc69a4c6584420fe4640826903da07f469b82391a7606bc1c441ed99022f940f647278e4e34d2398c3a518091aee6a485c51a9e1aec69c85591a8a155c398837d1a8e10140328c8100d22f94659826d21420a4420982391a9a34dc0fe803b1a960ebc2808c65180932ce2e28d4f0d7634e42ac8d450aae1cc41be859097c310141d591c08e630e6c35d8d390b8a353c13483b51a92350c659806900ca4284640803d1a922f946a586bb1a7210043988085019609c48328cbf00dd1cc66a4840117ca32040348d4717c233f419384fb0a120ef469a8731034619b40918ce29967104c2068d4d1a8e01f4625c3b51a86352c1cd8c81187a32ca35dcd490aae432c69d80690b8a353c137914d0d76351464088e70242353420785928d7709bc1c58c80860b0c140ac400f87fa059c09683a30d76003c80d46bb825a0e8c0b386ba97270ff41ce90e4882f351469c825b00c22f941fc8b931a9e104420b8d471a9a01f46254bdd9a9e10446a384171a9a2f74194807d00c22f941fc81bb1a76096461e902087170e2c20a81bf837e06f21c5cd2b00d24532055c069082602ac1378d2b229902ae2098bdf1a7a02ac6989065071619a481681f904f6047c0b98d40860b0b1c1824d2b81ce34d468dcd490e4f34fc15a8d310e4e350267fc1ff0eca19b4832807297e3350c01e83af03fe2f3c6a386730e7e19a481683af03fe001c206837d0322350c5f88d4d1a62419467f903f0a1e409267fc0a902da03ec6994a8d9a6205cc5464cf99a960e9c15a8d411a6241940b9901a99eb09f42b3914c8cb70cac36541f3856634fa08ec0ab03f1001e003936281f700f45f28bcf084e351c1e7915a81470b9469d40079a6233d4075800707f2104c2068d4d1a8e35240ba807d17ca196a003cd49005e028c1cc855719ea2f946a58c8119f2047483283af1a7a1a647db80fb03ca19bc69c806f000e07ca67ccd4b19ea047434c8fb720ca07941d7866f0716346c69c40a399fe3edc3378c81014634e407d8d3d1a9241941c5c76519c64d7c6a140fb805a03ec1378cf88147320467f8fb70cde1a640f2839b19ea346c1c58d3d014603ea1c5c3b520ca0e2c6a44d1b83fe32dc00381ea99ff320408ecd3101d6419408e40fb9a62017467a80eb01f609c41368d411a7605cc03d8ffd19fe40ea07dcd3119ea03ac0178023005201a45ef80cb019a039c6408d350256059c81f90131f6e01e4001866f1a6601bc07c80fb1a3533e667c8d4f0ada07e2249c413081a35342498d469a370e6c7c64cff97ca35222b5c56b0bdd33d667f8d1b19ea353a68dccff04ae00b48544cff9a72098469d82691a9e2f7c2c38b2497e30e6c28083ff0e7e2fc2113c501044d32ce02d850107fe2f9439687370f7e32cc1e78f9b091e02b20dfc1bf0376163a67ec4011a8e2f84659832721b1318e0b58c6299f310046a4472782e604ac3938cab17ca33c62d4806e8e4f05cc02e8be500060024002803b207e34dc34d903521921c9c2ab879d1a8a15b46a78ce9880209ac81d4cbf80be34ec03d8669129a1cb265bc1ff1aed32ce5f28d4717c20fec2124c7f81ae04dc0374121987a0e945f2840900c2099403d90a50d123edc3938d311eca04825f3c26504151aee8da838680d332040348d490b530ebc6a5438b99c6350a034cd4b1a9201a41ff8d4d03063504698817d1a6a06048128be71a8a0fec6a38be50a1204b4659869b0e7e10b41e786ba80d335240b18c7f1a6a01a46a0817f030634c48128d4d071640fc34d82898e7e1ef2034cd4917ca16a469880691a7235245f28267051131fe6a48be500d234e40b1817902f632046988d33204a))) (q (q (ReplayFast.packedGroup 6 0xd6630186010ba6173c5d48bad07162eac5788a51039e0aa4376877b0a8e0d642bc8b5a8713449c2a3435986960e241ac43f9887e0e54238438d8c4e18b49e5438b8c02180c2b88bac871310d45c84305860a180430185ab17590d6619f834b1ed22e4219cc24f04aa18b42c483f2865f066428c43058c0616cc4ff42db89ee11d213ac02f18f109ce08189a084db27bc134c103133d0986042840f2129088e99782231b4e04d46574223825e04a464d41f39676163a0f5c38f075634820efce330ce906fe21a91fa837708bc36d82a8835f1a3c08441a98d52053a0a9c2170b2503ee01980ab8a760874054c3c70b25028e1ff81770e590286079815a80d3013c767400d8782341a003c007001a34e412d826918d100360068d35000e320419c8d4104ba346c69e400d800e00340738c4d1a79001e0038cb51a8a02a4698800d019a32046a4840107f6353c6a3833300d2039c69a812b0d96350c6558ce280d3001c0348d39015234c400680cd190234f40ff895280d3352465a8d4519020ffc2008d4d1a9e15b40554007800e34e419c80a0800f001c69b81a902a643bc0038d37190200ec0a9800d019a41940364007990241940d78d3d02a60284698800d016a320403481bb037e05b40ba81671a66353469a905303be19a433990230e7e001c6a28afd1a9e18fc18b90030145001e0068d3102ce34d482981751a9a05b46998153016202bc640800717be11ac0f581f301f6350a0f9c05506563f9a0f5c00d1a62059c69a90530b5232020efc00d1a62059c69a9053019a32042d48072837f06bc69e8d3115ea32020ddcd31001a033464080a5201906be0a98d31001a033464080e71a6a059c80641539a6200340668c8100b607fc0fe8d3d1a6e039c6a48d350256059c0a9872d0cd206bc002901282a734c400680e71a6a059c640812b02a506be00680cd19e23202050cd41014234e40df81eb1a863524003807b1a7606ec03e8d47001a02c49b08d37001634c40d78d3d01d2077c334902d0a3d077e00680b703bd07b681f900b26f907ae0df800b000634c40b9800d019a32040f58d3d01ce352469a83ab025642020f5c1bf00f234cc03e8d4700f634ec0058d3102e60034640800700d207ac8298d35025640fc34c8703060907ae0f6871d0376003405a90cb037a07aa0f6cc810756003405b8bdf0e6e432c69f8563056617bc96884a9079e4be20dfcd3102e6003406680b51902016c396903b0cd21c846a481af037e34f46a181ed040234dc8b390bb03d735142ab8b92837f34c40b98c8100b60034066872d0cd202dc05880af000e2f7c0d78d3d01d234fc15981bf1a6e077e60a935f1a8906fe0d9832e835f003464080e70e4d054e0068d491a620334640807b001634ec81f8d2f1f6e350c3378ce28143003469881e71a82033400380690f760b04699829d02b1004628184da801b06fc6a2800d0022104c61e8d4c802335240df8d4500ca320405081af1a7207fc3b28069002235048148d3b02a6155c35c90230cd2352c83290fc82a735240df8d45190202840d78d3903fe1d946a59065075e01cc0c88bf08023251c006cd4903be02840d78d3904b632040ff87650022350c01e83ab03da1a0c334800d21d900461118d3b010635240ef81bf1a8a019405081af1a72096c640876500b601a41958011207601f46a3840d2052032c6a0827915e606fc6a2807d1a8e10340c84011844634ec0418d49037e351403280a100d207cc00883992052032c6a0827915e5004635e8c8100b602843b281df035e34e412d81bf1a8a10346a3807d0d021a940ff82231a7601a41368d4104c218c473b82c705ca07ac69980110926054a130c0a1035e34e412d87651902016c0ef81bf1a8a10346a3807d0d121d9c6a4841304c23532136c0a1035e34e412d87651902016c0ef81bf1a8a10346a3807d0d121d9c2098d4d1a9210546a7863304c342cc6a5422383be02840d78d39190207fc3b28f0283e7320405081af1a720e6c67f41ed807a0eac60241df9a920e346a680a1035e34e412d8765190207fc5468d41037e3514032840107f6353c6a380850d8106fe6a4837f014206bc69c825b190207fc3b2806915fa105c1d283fd1a9e06fc69d808304f2032c69881ed0f9a077a0f6c17303e635020dfc1af1a7232040508afd1a9e0dfc20b81bf1a8207b469881f384fe001c0348bdf02da05d46998d4d0102032c2e182db0c5e12840ad41ed835e34e403d83fd19020e94050825b03fe1d940efc05b1b8906fe0d78d3900f60ff464083a50142096c0ff876500b6251c6e241af990202843b281af04ae09f46a782751a7635240df8d45080201ec67c8d3e837f06fc6a481af04fa353c06480a10eca32049af85691a860df45f08d46837f06bc13e8d4f0142352413a8d3b00f609ec6a0825701761d94640839b03da34dc0ef839b08021d9464081bf0366018c6408007006a00f40198d4306b207820efc0a1035e095c13a8d3b1a9201ec1118d4503be07ca111cc810ad2312c0558d4c83e70dfc1db41ed8076080403886710dca088a0efcc81040234dc0d99010837f251c34141af9a92028464081af1a8a0ff40df85570ace353c12f81ed03be080469b878d0b49077e3b28c810e6200d4004803d00761e746a18d370e4a154c0d986e5210e077a0f6cc810cd2) (ReplayFast.packedGroup 6 0x6441f74951a16e13741798ba9087a18b4313884b08e2254482b837d0aca34f42e5495189e213b421e862b19061bfc7c6494392a22d0423d894292a311dc23f89509a9b0df42384d49938227b46a489ea9a9710f4299937119064c0a6a4c3db135d351e3d08f89232e27b26a2d11b262915ae315856b0581312e6258e789a8706344da4d419362040c47c4d3f8ad60af269dc43d1dc6327c8c786db19e20df2012c2f3004a18b41e3843d275e46a2012c02505e618b469d4d3d887a4cac27684f11c6934ee21e84611e6a34e636d927f076a461a012c43d0c5a4cac3158ba706e20d7c69c8c9f004a14c49824d398c563cd41cf8d378a5a2c9264fc43d26562bde7718abda32234d2558c8fd152f26fc0c689d692a70d9c21e850706be15cc993420d841a42dc2bf862d05e618ac2968571087a2c94238815906664bd23e0c59f142e284c3028fdc89df254c50543db85fa41f21e9cab1157a465c57b420d841a42dc276843d0c5a4cac27884dd09de212c71a83db20ae189c1e58471073216ac2e5420da16e13b421e862d265613c426e84ef109638d41ed9057099e0f4c2cb87c1152e083258dce3515f3189c2e54a978b0210f431384710726172c179862b0b3e161458d85ef0f8a1ba47448a968f8316048a8843d0d0a03fc316932b05e618ac3138e350f82172c0a0859f0b0a16240719303049e0a4c0e38a9705521b9c7c48b1b14212a5e57d926515f11f0625085ca87b742dc27784dd099e165c1798149193e26dc2cb820d134627249c982fd262a283437d8605152d0f4e21e83d309de11ba1e9c62d05e63cd41e7843d0db649fc23083db099e0f4a1edc3b508e50f4e2cb83cf087a18b41798f3501fe1b6c93f820d136e27244d182fd2092160437387c1141d08362cb8a10820f166c2cb810707b60f4c6be8d91191a35e46b78267041905660ac84b09a6b042c086803281a305940684af5831a2bd24a3c165128d003e06f800e9a67059c83d47b781be1eda4b0c4bb24990f0e1e18960995b0ff46564d3184823f92697c4cb25ad086629b821883c706e40f14d2d819e4de2517c037145d34ae13892e69a4b018c9ae455180ee154268fc4352735124630b84909637467458d4d1b881e361a68cc6152099345e20092cc9a2b17dc9084cff8b323cf267ec4bb25790496094812499f313149614cf589921482678c29f252d0f8e25e83e299df038c6c24ce380a23f9a068c0d10325335e1379098873f043c0888053174d0e3e112938c83d707ac1c783a707460e7c68c41eb83d6335c1d683a91a3d335e7b783af1a2907ae0f58f70997f194c9204cb5897a0d3423c8e7095eb4bcc8288af496c312ec5b0867089e713cc8b24cb38b3e4992657c10d06d21192655d0cb05d1320674c924b20b931e60c6847b1b4931a60fa81c498cb45f47ef4c5d8be6469a626c04f22b9159e2ff85669897414497941eb83d63dea61ed26921e930863f4833f24561e8c8f887a0982b17d42fb8b4c980b01ec8214bf1843a0712324c6491f452f9e20091d297cb0aec15e827b271d2f867468e1717bf04ac66e4bdd886a3b8c230805306ee2f3e1958470975b073c3cb4bab85ee124a5d4c4ef216d2e962778ba3887a3aba0d4ced1261206a47bf4b5b80860d4433e808a8f2f17e43cb86210ef61bc45ad4b938b3207443bb86e916b724bc2a24afd8a46173c898858e95e702a42f493708277017402d813a89ff0bf48a38e7920fa1eb427f8af28a0b0a54309862d08c603fc5ba85051fb12bd62438e7895e30bf43008af11fbe41f43e5850515e71c449794af1899e13fc72181490a7d2bae8908e78952f1f2c7ef4745897617e43a24a8d890639e2528c1dd20e20782527c7a70b25254e25e928a82370ff408d494d82ce064a2e3c5c70c5d251e09893189213040c4e148e7a08e0abc08189b091bb0a548e2485f886e0f1c9d784668f2317ec32785810aee23cc47e8909039e149442f85970b3223fc47a879105521bb43bd8547067e0d2c8db89008f230a4c14a88f9042e38c41798fb90992131426592a5029224144818901121a11dc269879090bf23cc0e785771212193c2fd85f91ee61dfc3bd87110d921bc482382a911f217641498797096638c447a87cd850a2e8456481e72331107e241841f09aa495a3cec603207905660ac815f030212aa3c7cd1907aa345a3c6cd551c711da602991f306f11d9601b80410086334a398c0b519ad1c9e7cd83b68e4b0f441eb90408dcb02bc05c81a08bab1e2c2ea854281ef03dc8f646dd85e6085c15292068db74eb482b417981e605e40ad46cb81c61aee02580988d73194c31746a98b5a4b3a352c4d30ed11a662c982530822458a347cb1117162b6c29f8b2e8cf7073c1c482ae8ceb0f1c789467188f237b232fc53b015116c636e85448b53060c7fb45a5842e0bcc1294595839e0a5481e456d8ca63e422b3c6531ed5158e2fc8f988a3f0a748f144db8b564d42254c4a10b1a163c1e08213019512862d8867a882f0db43ea438b8baa3e4a1acc62507ed0c161c583590c062e941828ff6882b10d4771918f08c204340858395153a3492182c38b149e0e2c3018ba5082e0c1420a4493840e0b3a182c38b06b20c5446e8825060a166454b864b084f4f248f4441787162bac1c58603174a4eac20ac57117450e2e1ac83050df9)) (q (ReplayFast.packedGroup 6 0x3fc09f8a950036347c8dc918f0656045418b80cb057621f445092ab1149045605d8a9d0da9006e179813f152a006c69583171cee09ec15e82a10e463734127401b827e18ac98d82bf164a349408a87231b9a006c66b824e81db09b43138fa3004a0bcc31691530a42145c267838d02ba048c3dc89bd12a61adc2cf80ed1c92403c74046b7937a1ed44dd40ed85e62be411d82490aa22bc420080ed01de401471b8e251ab603543fd86b681db39d47028d6306020bfc07680d520252bc6726900f1d05254e6959203062d1ee60918dbd1b5e37ec03c816d214640d47db87b91a560c5c6f0825704fe03848b784011bfd1ee66d7805d024637bc652866f01b619549e78ce91bea37c432d8dfe8c730bf49798e751eda38dc689870b0e1201e4077863901b61bd47c4863b1fbe10042e9901304ca0b3a386c11502891bae7e08c188dab409c5f54661819e442a31cc16f02da38da1f0c3d507f61982136c02505e618b413683e122a626a21f0c6270c5a18ac1f08111086a1ee47b443e1932a265c17e8631133e18543fa9125133a17dc25b85170a42139c27181870e62367c18b92f32126364c7b6870b07c21d0c4cd8ff10f9d09b601282f30c5a18ac313870d0c620f4c273826d16c614fe0cd852084db189c316852105e600941e984e702ba133c313862b0c5a1c3431c8221030e066c0738af102221b544a9829525e60bf429f8b750e121bac7b68d131e6601e41368f890402016c0a58d170c752bc627184351ed2347c892810f01ea463c21a862b0ac217ba4a9c9c51386242428246d59a8236bc36a8dbc8e1b254c38691531379254e8a98a028e1b145c27284e30e1a27e421a8f691a3e449408780f50bde463c2b0c56103211c3675685048c73240c47c863922a6243231cc8fb0c721c3421a85071dc61ee62388d1f08de09d41da810f082603d47c6470d85fa0a5430a85f9120212dc290818725e6424c375870b0e861f3c2a0857d120d18e647d890b18960f6c0c393168c1b0c7c385870d0dd21e947224505a2ee4462227c9c5138627344cb860d11f50f4e31686270a2d0e7e9e0890a804b189c3168ea9004906a623c899c804b06a41798ba9004a0f4c1cf8a171752282c4de89f90c2e12ec90b439f87a606a4179844f0a0a2ea421e8f3501fe0e7c07a8471139e282c4d489bd121a0a5424392c9225e0bdc301856b14291416316895320ae10f42568ba910961ee2227cba9142d0f4e4a981a905e600941e9844f139a18e4504843d137614144d347b99e6a10f4316846100a60cb4995862b260a14ec64f4639889e18b421e84ad099e415c0d482f3004a18ac4dd82fd273a11841968af10f7218e464f860519e2284a578c62d20ae10f4227862b05e606a44dd8461065a3cd407f82fd24ea360c50489a7052a4b2469d890a8f73184c50492792271113e316843d095a06a44e681a913ee0bcc21e80250352133c247844f141226ec8dd893505fa18e43028a130d0a467a227d1bb0c2624d43d986f31376273465d82fd256a18e42e885d3059e099450480790ee21dac89c93730316063c41a89f7214a39ec815935887a718b421e8953095a133c01285f31752184c1e9844f041a1dc43e2919d0b3e13c4276932b0c4e212c8f4444f87a60bcc4d59271089e0f4c3dc8483132e0a54578926f1b0626fa578c613004a3f623dcc3d32552265a227c9c707a718b421e8953095a133c1798ba9089e1ee48de83d28f73113c309862d087a254c25684cf05e600944ca919705fa1f143dc8d3d24d626746c18999090613fa516cff30581113e316895320ae0bcc516844f097a2bc41e389ae889f28b4316843d12a612b42678d39232e0a541ed87c50dd20aac07f844f1e6a27c269cc2f3136928b60128c5c92a70bcc0128149216e133c08b89531a723174179862d145a26844da89c7232e416498a4a2d945a3cd41064a2d897628b479a899c945b2bc479a8a2c9a730bcc85b8117175234e450584bb1e6a27e269cc2f3175226f45d489a90c2e00941798ba912a617cc3d986f302924d1417b90b709e2320c08b843d08e23cd450589f908f215ac906495383522ea450b82f3216e045c2678149035200944a94cbb85fa184c3d986390de6174c98449539e6a184c8dd89350ee21ecc3e286f31376273417e930f2611082630182088ae718ac69f41a987862ea40d443c3887a137423741a985e60f0c01281a9132a0bcc01283c30352189c3168573137a26d44d886130e8a3e8c47c41a98c4e18b430b85730352267469e870b1f4632ea0d4c57303511a464df8477138d15ce21e85071dc6254c69c41a98b02123c7d185f90c2e06a44f089c313e2274c348890083530a542fc8617243e3ebc3d986211fb215cc379871102023ac408191e10c0a23ec17e863920b64bcc0b581a88ae70a542fb8faf0c423f64388810323c215cc47d915125e6073c6674cbb91ee26a44d08cbb132d34f62fb86a10ee132ee17e8fe29713083417e8a2c961f3e2485a43c385e60f0a4a8c5eb17c90f0e2bb862d0b020efc1e1843d073211c2106c9c30976271a012c9510b02254485b84dd099e0bcc5d48025041a10f469e8d4913d61a145c48b0f19762ca423c8b2a9977351c3054b0f961a11e4587479f9cbe393c72a8e010f3e32ea69ed0b709e213b4179843d0c560f1c6a584710c5a) (ReplayFast.packedGroup 6 0x474083829501fe0094316862b120623f40cd890704da240417d8eb10a563e143d18f750e86071c3e7833f0aa90bee7f782f99eea1e8c0e3827d8e864aec927426d8fa610d4233931306e22a7429685ee8337303c7ba411d8036469407f89f10c5a3b8a083c62d01fe3b8c179819b004a26cc218801b136a041c46d826d135a047419f866508a50476179811d135e15fc4db85971a310476179862d0c4e0fdc124811d0b9509b6179819b004a26cc218801b136a041c46d8f850f461d0c2298961067e26dc179852d023a493c11f858e83370bcc4d841078c5a0bcc00d80ff1dc6041c4d8411d8b3e16b497d89bc820f11e44da40ed86c6493a060c20715f9006e076801b0aee0bcc31686270a2e454c273828d020e047431c81070c5a189c29091530036145c17984e71082138c06081990a36032a08ec4351a3e46448c783950ad6210454e410784da113c17e862d0c4e14840c3851709c6139c2679153003615dc17992f30e123e2431d91970b3e172c060883b1c69006e1e984e709c6006c8dc8191231d006e313862d05e603b4347801b0e621fec3688111020e09b422780250442145c13e819b099e138c032811d015e033407180e70582172c14985eb0ae606442cf8593040e08fc974890d0952001c3b2838d05f60be41f08ca31932328464883fb0f750f8602d812f1a4e0f846d6438d993a04bc6d4412d8afa241c3c888f6822b04b4648401b871a1a3c0cc827d00ca21f41e984cf09ca006c0c386271f4609b4227811505fa4bcc3848f89232e3f7c3028a12822b189c179838d051a066408a427d88e609f4238468f8c5a189c2904107820e11cc23884e704fb139427185ed05e618b43138521051a0b0413e826f051e453213ec0630c4e172c13e90bb1b3e432c127428d862e09c49014107820e21f40c891b8820f18b4313852112a20bcc01283d309ce1394267887d00ca09b42278953020e066c88b8b6301ce0b042e582930bd615cc2cf8593040e4ba4254410792a625441e984e509ce21f403282f30c4e041c2e5828d04fe0c5a146c87d0c4e064431685210332048c07f895105e600941e984e702ba1394032826d089e088414682fd022b210408a428d9ce639bc65e8e65116e3962083c6271f4646ec31685210332061c179802509ce057427284cf04da113c11d8249048a34ac1468e3504c22104604913705fa1adc65d81070d1d254e076862d0c4e14844a882f3004a0f4c273815d09ca21f4032826d089e08844a98199003606446db8a671a5638d46da82fd1081299e6d88dbb024636cc64988b784b603849e781ff116d254e179819b022203345b180e7192636846d98db11b6a04bc0ff826705f640324a8c627023a0a34533411d8c5604741e9487d8c5a189c7fc47fb82f621f23dcc31726411ade18f9051209518f64fc847d13bd18e6272890d13f2120450b44a99d5a27e2136c0ed05e618ac313826d1f4612a431c88f9136211fc2c089ac8c733e8c21a8d1f224a46e48c8846f08e209d41da84e3153a3e32254c2f3100109b617988010c5a189c136852084f7084c2c8426d87a6139425482f3018209ec1368199058916d62f591d6822b032c179802502ba18b408a426d84f612a40cd813f07a6138c06582f3004a057431685b505ee0456109826d0c720f143fd858f0b7e04542f6857308e1045631e81148b6b0f4c0c3844f09ca0c7c3848f890952138c26782f30c4e38d42e5859f0c7626f22b9c63906660df43dc8a9c8a37189c71a85b50b9512a613d862d0c4e139c28d82c484f709ec179862d0c56189c28b84e5152a12a421a8d1f224a46e413a88a5153a46cc2b98be4895309ec07682f311f226c424089ba84f70bcc316862b071a2544254827b26d2051c27284e30d6d1c3600c80230e1925463168627277109ee15d82bd04f621f68a98316895310d468f91252372464408588a50a6a2542227c44f132e21f44a984a9224a03fc71589cd05561bc43d6904b139d254e1499016914b405c36a8a9c90fb21f422748a1a5ea46ca43ed1b90ac310d423791b309c6158236ac32b231d12a68dc843508e20ed4195846f0aee4bd2227c3d301da009427284a9138623ec4e7847f089e16044df44a98c5a189c29082f309ca139c4a9862d0c4e148427384e509c6066400d82f3018200940ae880701961b54065821304da0f1425487fb8bd217ac8d985330a7603f41cc80330f7302541b28fa48dab009431c821304db164c2c885eb022b09f416040ed85e609b41c686270c5a145c290915309c606647d180c101da045426789cf139a1ed42cf828d0b9518e67cd92f908e1045640380ca8183018c03280c108e20c5c8ca40ed84da0e34313862d0a2e14848a984e303320bcc012815d01da045400d8187099e048c36a83170196210417e86391bdd1b5631386d50476455236ac26d071a18b48a986270a2e138c290819901da0bcc012811500361b541468257017618b43138521071a05740cc812315f218f43fd82fb10fa22841658ddb1c4a33cc79587b91dd922867028cc51cba330c0ff900c90fb39a41658f1a8ff739d47b68def1c6e3ccc6898f050f73036c01c81ff20fd1b56313827d212d1ade00d8144822b347c89291b92322463c09f832b022a0c5c9af82be81db09b43138fa30c5a14840cc851709c6454c1c682f301da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6b41c68025003649148a5827313a6412437887ad245615e44fa4367871a06b4022801b004a4a1c1b3914b137e270c0d6804504e6412437887ad0036009494382950c2e3f64316850706d2360c8c889c90b2e48ac4548b2d0a66229213ed18f26ea09f4230832b19e24bd21b3c01b004a4a1c1c681ad008a18b41e98367137d0f4e8a589c2871b06b413980450036412437887ad2456281c00d83898af2275a1b1c5f3231509ce00d82f3136a0094179801b11b606b4022827306c611e44d8436385e644544d842fb86564bd2139c2f304e626aa13ec4351dc6463c69a832b08c109ce21a802505e6006c0d680450c5a18ac31388010ffa09cc24384831dc6118447c89ad067e360c1b38357135e26dc69a920f19e226e2139c7fd1366200421a88db04e6350c47c8ee30216043413e87a30dd20aac1498d1d218d09f63fe88010c12180c20a89b884e7183417b8273225e0aac30086ef06c626f2139c5d30c121eac3b7850d1e86133c32289bc84db043421a918f114a0cac2f58a2d1a6906b600d862d134206b424184791332267428383671346360c4cd833f086a483c34289a4835b00944cf801b13420bcc4ca8997251a04244d4826d035a23da136d1e50c5618b40228025133e1fd43fc87432232267420a90c682cb16ec68341078c4e16cc8038ff72792172c27b8313213d01160228025020e09f44cf410780360114136816504e600949468107157224b40c68af5090e0f4c574427d808a059447b80450c0e006c136816504e624dc012928d020e265c0c6810907a626a2139cae104e624c20b2c26d0036011413e8164859717742ad427d835226820b2c01b008a2684022802502ca267c0228997020e011408489a882cb03fc00d8025008a4a340b2899682872a74019853b202d011607f802505e618b4022814304fa10d4233836726260dc440388a7086a2a7480b8b311c8e16d40ae80c703020e6423a427d808a270c0128045138a006c5f681430596071c307827d0f450b2e022801b17da2c840834143808a041c00d814317da27244b481cf1641050e0a1826d8c5a4a620a1c0451385047617e86b6808b18b407f80451dc6041c08e814312de09b44fa86030c161e8c3749047039e15fc4f9426da226206440e839308e613dc2dd8b1a8287009400d862d01fe01147719245020e050c4fd897304da114416587a30c16173c3018a070aea281417cc1cf0712411a165c01b0dd2411c0e7857f140909b68f286170be61ba43a18771208e09b43e741ad831a0f4a0cdc76b0e1606341c68fe282870bcc012811d0c4e050c17b93a902ba11e408386070036066c17b819f058a3d34736823b05963c7a0cdc11d01fe11e425d816587a6061c0a04143820a0474022839b020e0094110814312e21f9c3f5843108f212ec14a86170be6183c7ba928f07a61e8c3d587ad0316063c37a87430eae1dbc38882cf0f9e0c7412c854102ca1344333414388f201140838295004a050c7ba81cf0afe27f20a1c479020e0a540a18f7482cb1254285872502c9050e082811d008a0e6c08381cf028610c423c84bb0c2e183c94787a30f561d0c3ab876f0f9e125428583dd02cb0fec38c414388f203fc303801b0286067c1628ea30a063d620a1c627099e191423c84bb0c1e0f4c3d681870a061c440a1831d056a07ec78a411d81fe006c316811d1dc60594505847913f1059607f862d1dc6041c012816508f2338426989ee82cb180408382fd003603fc3168ee3052a17cc4f884492096185c3d187a10dea1e647c480c1059d047608382950be6006c0128221023a066c4118a0b05fa180462583db1cf2135c5758d4502ca1e8c3d686f509221c4416781ad20b6096406e8c048337183c083802500360474084829501fe1e8c37490470c5a3b8c4fc82f91d2d047614a881f104227ec50182fd18960f6c73c84d51a8a062c0c787a30f5a03bc27a814e808b041c14a802503360bec0228101023a113c17e8c4b07b639e426a8d450212062c0c787a30f5a01e40a7881f09eb1bd4388902b059e4e8c82d444f93be280c21882db14220be617c860e85b719944b0411d833600940838295023a3dd416d83e193fa073c4b842db8a5a292a08ec04510160414080819b004a006c31680ff1dc6491408382950c2e10c43078f75251e1e8c0e386f50e863d1c3e7833f0a8204741a1834707c20b6c31385bb0c862eac9db43e18c1e071c3d185f30442180c3cc8523035a155441580170cb10b6e01282f30c5a20cc50689e90aaa17a4297853126520fdc16d809502ba16d4019411da49e2762022c2fb033618b407f8ee3020e00944f78109008a27e2084c4d307b5011617d819b0c1e1eb438887ab0ede1e8c37a8107052a3dd402281c70c5a03fc08e8ee313a622c4091822107c20bdc9a282cf063a03bc0d58259021230ac34543e1903a009400d92450c4e19149d48643099e13d49458e350b6e278419cc09306710f4e30787ab0ede189c710838da6a614321b1c76f22050bee31680ff1dc6006c4f8801b0c5a03fc771819b004a491408382950c2e27ec307928f0f461d0c3e78f7504db0cfc0e38541249e28120cdc62d01fe3b8c00d819b13ae11f44f8419b8c5a03fc77184790906274a08ec0ff0c0e006c316811d1dc60cda08ec19b023a0634303801b033e0b14751419b9016) (ReplayFast.packedGroup 6 0x21dc46387a304da1ba42b68e150e1a45d444e44d790160064386917505860194414933b09ad20a63bf877b0de21ea470a922b113d1f964058065076e0cfc01381870fc6200c91587a30f5a1ddc388831f05ee1aa447584d7111d009e9c580268fc715fc40547db80ca183c82588f108e6463c27287db11a11f862bc880a8fb711e441247d78c2a4cd2013c65319ea009a386c065109611ca2b7c5971969009e2bf802683bf165c29292248033077c00c856f23221f6a2b7c065231e1c3200cc01903be1f5c223870c8033006407f8145088e453a00cc82903be111c00c870d0fc5006683084cf00ca46cc223934f104a1394386806500c6008c00c81130fca378c6e8856f0fc220ae2ac926483bf077c05f80b121d120a60318e3d2682498c7b38a949047194c2e5481d898e145a40cd19b0bd23aba2b7c06500c632cc2b7480f843a0bba173c5ef05ce4e1a403c58d0b2609e49c348019a2a0aac2ec85df1ead1ff630f91108ff70c545f147f9861a1aa23cdc3d50f351f4e48e8a048f9324e44ab47c1810246ba206c40d27491eee00d82548f3301dc03e8d60894b129420792f885d30bcc174479188e246cc2f687308f1b0fec1ea842520aa02323b2c4c708d11d2e7c184668e634afc99147259a6a119238cc5ef088b111422180328d2311cc21e84f88d1f35543c68d5707be3902345cceb207d1996200842a8cb315dc13e463ba15a1482208c1530822384a31cc04d03c1183625e89728bc3184c30b8b1c8ae714ec10a858e8ad70bcc10b82508a63020c79f451b80f24222171c17f05c6320a27acb4516e20d2c5c144d78a4a073c2a344918bfe3a6a227c8a11f4d112623e847914fd0f765128a31039a073c53543db8c96172a1e9c9f7097e27aa19cc35519f10be603d8259207509ce10b9356849f166414281cd0b6109161f988c907dd08fe11f8b850b362a8211fc5990b2e2a2a0e2c5c526ad04b62089160820f0f1c68340fda3f617a47704045854203f2012c2150a76071200dc045020e04b400d89f70c5a431a00dc12d05e601144dd8617003600949488273047e09145078bad12f1091611f812d05e601144dd8617003600949488273048a071c7d74245825a011400d8025141208fc500924f067e491c2bf919e847f04b4022827305e626ec1ed8107049e283c12281c7047e14b49ab93550f8109160968045049e283c1228749004a2804218801b14124a44927857f067e467c229424f848a1d6c0968045020e284c17989bb04e614942cb89eb07a625e419f82f8848b00940968045140210c413982f313760a5430b8107142620dc41d85f90c4e1be419c8a0f0a4a165c2f089eb0c0a285c22493c90d52091412743398e1e1f2437786f904e604b4179804513760a5400d8a09004a280415481c7067227ac296857f1496277450b84d319f90ce609680450036282413983db004a280441b883b05e626ec31383dd142e4f2419c824f85ee0c4c18a8ed1019638d41038093049d0ce69e493a90c8638d419c85b6889314942f0860521a6285a1e9c025025a0114500801b141218b431383f71b3609241dc85cb23be16b450b438d8c0a066e2698fde827b23f45e889ac825b189c7d1844f0892009400d86270c5a0bcc08383d3248a0f6c139819f0222135c248812d13622404242813d0dd2412447381cf0afa454209ec18d0e16066c1c6412d85e609cc1ed86270c5a041c1e98449089e135c00d819f022212440968477031a01ac92181030279135e4b388f317a225ba248c491031a135c23d81031b8d135e2c089d28923160447e444f87b61124012801b0c4e18b408383d304e63e8c227858113a9113e4f7819f0222240c0c68103089d1126012801b05e6041c13989fb0c4e18b41e984491369113e23f8dc68893189c4f884491f462414282847f0b02275a224cfa323490f6e01289c50c4e18b4022810707b627341e989c287b7006c1ed84490b021a42224c04513990f6e02289cd05e609cc31389ab1f46476428243d39f4610d4771850708e24dd413a83b525e909ce139801b004a041c179862d0c4e16044cb827d132a26844cf8999133a10c42be89a312c21d043a58f890e220f744d48fa30d52386447b427d8b0215f413e42fb8afa268a13ec4350a0e11c45ee835b264909ce02289a6820f009408380450aee2802083c045003609f42bc81068487090c12585551eba164a083c57705e6011413982fb101626ec41d890b13ba0f4c4fb843107b61c2c3e283dd020e285a1eec62709a60bf482d92290c750f6e3a189610ae2283a1e9c62d0c56105217dc2fb090a15dc4ee42fb831a0bec18f82f71fee15dc4dd92f3142d0e364d892f313f10bee25a870f0ede3d0c28684cf200e15dc50b427d8aee2822139c577139906b621a8461231e0bec9ba4045835a011413990490de21eb4136801b04fa3e144f8836788fa183a13ec1ad008a09cc82486f10f5a09b402c8295003618b4315827d1052434430786030912281c20a890484fb06b4022827320921bc43d68f8504db06b4139804500360094316862b0c4e0e341b383d304da141c1da918e84db10d482486e90e16202c40789d5096a09b47f1827d11f909b6407880b20921bbc3b782f705fa277c32284cf04da44b42868603156210544ed426d901e10d42438ee308c209b447e43d3808a)) (q (ReplayFast.packedGroup 6 0x3c44ec86e10ce21b442e846718c96165c33889d08e8b149430187448e970cfc07f8f0e8e8b17cc61046e193b226649d5896a8da30bd4248467180361242166c64b0ce105860b089dd137e275c3c490e2856f0adc16644d7898e193421b8f35253a138437043d793ae12f44e84311816a3e82187c30f06220f541e88d8886233d3c1ef8d8a825304a469183d107be322a187cd8d1eaa0f647a84165878e05920b0ce2b01e3274c1eb8161279203c44ec84d70b320c3c32585ad21f21aa418886d10195135e3258fa30e890f5e0b084d707ad006600c874a8a63006429847c180321f023c8c0190f21111600c84448e630064398472580321c920a1c0190285218600c8ce290bb006466b485b8032293a20ac0190829098600c826081ef006407b4535803214d2250c019094101a600c806890b3006449e484f80323b1a426c019119d212e00c8e46908f006464245b7803216da421c0192661210600c9304906f006454e483380324ac2415c019254520a600c9142904b006484c480b80324052401c0191c691fd600c8d9e8d83006436040cb8032032a019c01900651de600c8f8287af277400c80f1061e4f240b0864b182a27642b783d70b3216b487c86a90622032c368c5cb051e260a338c5ad042e1fd21ebc6570f161e947f792dd13b505860b084e50ef1058607883d702c222fc00c86d082c327640b089d1069a483c33847f5859a19021ebc8fd07ae277488f899887af12cc1eb84e1200e4512368c4e50da21bf4188832f0b6d1d1632b899913ae1d1447e47e58b5a0f1c33a81c304ee1aa22e8c59914f503c65d480f08adf12ec4eb44a5a1b617446f6413d897e0d342b785cf0ba244d442c40f193a6129407889d50c9626644eb8fa302791e2617b86a88ef316b49504671a5b2276a252c9d301e212944ea89d90ce21a2e2cc89828ce3277468c89d689af48d44ee44a58c9616b42e58019051e160c8038ff727264e5420793da884f14cc7ca44098b5a1bf2078c16101e10f5e25b89d482c313248a940f181e2058400c88af0bf6192c2d686a92542060c1668427056d0c9600c864b266647a215bc277038612949bf416181e230540b08b49169a12e42cb8b010b5a4a8416682070d520bdc15b829515890ade32b90c082c303c460a8161069a165c25f85ad056e1aa495082f7059a0c941eb834d0b2e46c42a58a41039e2b321ebc2070eea1bcc7688998864b2c0c584843123621df43a484591ece0b0c55481031275058625f8b0716462d5c32585ad0d524a8417b84cf059a081c0b085d3059e1be47d186fd0ede252463c8b5c82c316b495084cf0d520bdc58384310cae0c940b082cf0a461be42c6875b25a50c9614a8aca859b3c4c26b935481e303c44e842b78032401c7fb81830b66192c2999393272a4e9c7cd90291f2a0a3c2e541618f120b3437b83b9059e081c78940f181e22d5c5a48b590b2e2cfc32b85ad0dfa2d5423c8b6081e30f5c2cb84b90fca305432b80f116a2188437d8161169e401c9c98ff7272a133c1dc82f7040e0c942ef82ce82c3195c92c40f18b5a0f5c3258373069a19c42ab8533200e4e4c7fb936b1f3612940c1802f056e05846398c5b182631ac60f8409024603c40b6868a8ce30f5c60a85ad069a165c25c86570f161de490c91b10b9e2da42b786fd16bd0f5e3f28b4d16ce10c425c85ad0fea0f5c5b2900727263fdc26783b905ee12547ea8dd287af12e430183d70ce11fd68c987f487af16b421884b90c963fbc3d187430eae1f3c1eb8495099e1902338c5ad0cae19c43fac6fd16b91f965838b0b16020d342cb8b03160216b492386fd1609129697c84a51e811c6629685fd2336170c38c47e386da03ea3f0c01926e2055c75783c705ca293c2c886c1012233b23edc2172506054a32bc6570c26277a233c37122ae119a04ec09d227601349274719803244cc296870d0e323f12114c4c5078e02a411484ae898313048a946579752195a38cc0a906de087416e87188f1f130427085e9095616143c740fb80320ddc9b8815701f51f662f787a780321e9a3c7c4e11fe91c36262862e8caf18544ea44d78a724daa192c6151f2d07b61ad9294834703640f641298f1e321a05fc32506a102c6081912c80c707ec5e4405989821ae2013c4c31e45008e31285ca8033016432b8019004e202a00cc01900b2200c05f80b1104a068c0c6802322f604a2011c803003220940c680bf00b202c40d1806319961c1474a802303fa3a2a011c059004646448194019803201642c087d884db408c3348cb6845b01f403c8e0280cb08b4849401980b20b1400c406380c601944304129841e329c0948c9480cb160442640638032181c16280598fc61f8400c82c3111a0164430884310b6217491586030a4a1e84031870d22ea211c30b82950f0210bc8c4406380b2006416188610fc221743f1885b100648ac3d687110f521e143d187770a4a180c4058065004e194c0c383b706420cfc14088590b96213c2cf85ad197e156c2ae8863099e20aa02cc019058620dc02c87e300ca018c91587a30eae09b4239918f231210f48d984cf119610bc2f688df058212dc24a82f7077246fc3f28e090b1909b602c806500c611cc8c484cf0bda0b0417b91bf0fca135c3fa40598fc61f8400c82c300b223a444588ef27564eec2cc85970fb6) (ReplayFast.packedGroup 6 0x287423e88ce97572eac4b64a1d943a166c5214bd18b9217145c64bab8b36258a5c3cea3170e333a48ec65312392e7e30a8a029723133c24f8b90972f170c2e48eb31eba09525c8d26516a7167c75949519eba3aca4a7d0cb257112064a88b530902253a5c6ceb30b96488c8b04b879a163b4c0fe82011dfa3cbc2e286be970b11f43e741c5a5fa07125c1d3571d66087c064916096ef200c5ab4b758a7216b43238f1296e30df48b4859096df3e1c2374b698782032a131c26302b52d9e16a8dab040e0ee434b4b65940212e44f54b61839a2c2a0efc34d03bd2d7e32585ad0a5a4d5c8c190831c1a087a594c21716512d761b7855496b317d4867433d867a00ca5abc5ad07b519160ae817f0302191207bc0f708dd17062e0858c96ab220402585a496a312842c7433d888a0cf258ec69316392ac604280af0489216e01983cb10b50b5e55880830f4e0b5c01946478c964dac1e68647018e32c25a6c18d13152cb68878b2c9697173c5854b498a4a15720acc159160d23a647489f8856f192c2d682b70c812d164c384b713112d0e19f885e9513165c2cc8a888db749fc36d4b3f939a06345044b1d970e166c55144a58f16129458e4b318bea4f42596c7a7111d008e01183ee96530bbc90480a096470df4878858c82b300b40ac4b218b36279a584c37d161200c4590453f8c7614fa590c539160d2c7e30992b6963b184c30a8b90867b0f2c19e4a8f951e27da58dc4bb12012c2e2fa8fb096130e648b4837d0192070a145c28b198d2c1e5a5858c960b00bc26183cb02b12c0e1f3862e8e632b1c3984b01878a164a57fc40f0b212bf62a98582959b0e8476e46e3959a1b8a545ca8b15fa0eb41d78f3695fb34041d48cfa95172a2c6814af986fa45a47594af58a66405a1bcc02f06f12bc677e812f1c2d2b8665c8683019e3632566cacd19ca0eb47834acd875e0ea466f4ab9a72a4d5c2c14ab18b1e164404287a69553014c1bc4a8b9e723d22371cce71e120eac78a428b95163a82036c28b0dc601b21ceccd519b20e746694a9d807200dc0034a95952a34241d18d04952b0e9c7a94a8f896e2802545c3ab1d392a0e97b82bc918f1b14102484b9096231a383c7070c152a0631d90a694ff267c25b899c94fb25c425b896e8d171a2c4f945359f5614d44274a7b8c0618044544a738c1617563d187a50eee175222cc5db08b1215651d836b10aa076400c4a6b810601fc1294a6781b601ba527c99b0972267a270c4e10bdd292e1ae8cf8928341740988204921347644848940927707fc49d4a47a4a230740e68a5c948348bc4cc4a3381e22d4a297c52b0a5d04f623c813c8ccb0384332438f819e0e3a1c5c5cd071500461ff80108237035c08d47db85e61f6a275c64d09d51e6603c8798945b10e46974a258bfe105234cc6990b1d17562fa85d4940f0fec86f465d80be19724b0c61321b916c62cc85b08d4b12d4352495d84be2f9a42cc07f10b10e2e30c838a90bf131442f484d81ba317a008c16b00210bb6176884c92b713149d7468d826a1a324abc6171f5d11262248a8292ab2724483818d1409254e3298e30889329f42248483151d24fe4a9848108fa24fa4a9c94109122c7a270c5ed09c24a724a8c47d0912256a236c43d09ba11b24a4c9f50976281a457c8af13e924f64ce84bf133524ee12d936e89ef13dc320493982aa24e425785ed1afd24e60aa84b0926f2ddc5b784b9171922a65cf84791765091e12388a8926327e425f89ec925b270c25f89c08c1b18344b6492b93e612fc4f348eb91d625ba477c8ef1b3a291a48ec4dd103923c607182508db71b6c79a44e189c20b8c6f945d7886a130c25584b1111e13c464144a5894a175c22948ef897625ca474c4bb1415232e465824c8d43432c47445b98d422672189c3130b724b3a445c35f111523ae25f896c91d307e4137824c911714ac1b8888a91cf17f469b48df9652166c53941f3a19607ca46dc1f916764502468c30b057d233e4c1859b13a1232e90e825091930dc4463c837202d14be297844e917b02dc06381a089d70c542758644916339e43d687110f461bd417e8aeb261a416a457c4bf13d122a64ae847912a9229e2cb934c914b0a7465582c09143432c85d824c8387070c2c846db886e130c36d489f8bd212aa44ec0b3016e13e2447c5ff086e17ba446d3990065222e2ff8779109d21f61b2809507e111a618980ca88c70c2418580ca88c3006c129435b899611a4231846106b62af2234c4cb08721de455e836d08d121de2628ced095602442224639849a18e412848639f9a14823c4c48108fa24aa370c601096a134c5cb4671886e19c2368c4dd24611a2e25b89fc8ce317fc61e46678726463a2b7c56f13a5174620586668b7f194c67a432581e2277a16bc3cb0b1902c624080b084fb16f42df80ca81e3058407885ff05ae0c3414e8fbd1fee10d413e862d255d0ade32585ad056e1aa216bc0f102c227642bb8e2b05ae0f5c19283d70cae26644e8896b0b2e073c7d743258cae2aa457f8a330b2e2eb216bc4cb04f90b362d690f9064905864ee86710dc20b34179868b0ce21b8416682f30c5a03c40b085ff117a2524540859b168616b46478435259e3b8c16b8583252e2af2166c64b01e212449d086d1059a1742368c64b01e24e842488b430b360b3454046718c96))) (q (q (ReplayFast.packedGroup 6 0x4f245bb42b785ea0adc3494283850603040b08e2b13d90a0e060816113360f247928a9505050d8e54a83c88183058420889ed0ff20304910816106c6104406081610b3248844e089e513da26bc4cd89e108f2192c14a85ad0d52183c7ba864105ee1e8c3d581cf0392133c35a86f50ede142c8868ed08823030491084d681830584208893d125a3c945af84df018224c44f084c11b85137e14e817e8183412c3d08f890c02186c2f989af13c20a547f580c1089a1e02208c161038a135c270829d02fe0f265c3899a82ff16944408eb71c1630a442c801d02fe056c537841109be0f2444f44e189c20d8e53989af1336278430b836308a24a3a270c4e116960b3627582cc89c3102458e44d782c2180462e859909ae0a7427045439c163fa461444e1938226147058c2905ee496a26bcc5d053716640b08283a0961eb438887a30dd227044d7899b20b64bcc7e793b5208e037484d416182c21fe40b0829d0b2e0a0c25c829b09ae3c9427087e9053a2a544c4898f0a66223a270cf25097212f419f8a9513123a9c4c544d78b2e26a49358a4f209610dc3d1877709ae150c291888e89af0cfc7b4429b8f1a23aa141c29b0506165c5f5429b929e165c62e93ab14e60d3452642838b2e2eaa0b0c59702c24eac141829b097223ac30689710bfe10dc3c784e08537165c0b093ab14e60d345d5896e850705842cb8b95253607249d58a3104420a0c25c84bf0536259c3a2881709ae49b43f9927c902f280c4ff87f39f9e0bf410387b10b3e4eda26bc5972756259c3a285ff0966443c21b8b011b324e6407f8feb142a12b6299884e81833f3c17e80c0853724c44d88817103618047e782fd023a198c12c820b237e1ec406e9031081605ac34042838b2e4eac5398363067e03fc787859714e60d3462e8a4c82c328c41108b9512ca0a0c0b084d70f1905865ca8a31044225941418597038a181c2f98a73067e0d341a481610536265430b904f0c42174c37d8b970b764ecc10382cf05ee190c3128506853729cc2f98aad0f4648ac2bc88de8507165c4ca894f17d612cc52787f70fe626a421b904b05fa04743d187ad237e1ec437a8711099e102c0b5905b095a0a1c14181490d024c2416990310536082a26bd26b09ae293a5cbc603134928c62cb82f514624eac5cb82b70b2e1e344868a73039a0d345314b978b2e4eac4a785ff172e26a2518ca311e4a258a5d5ca730e960d8a518c2f514620adc2cb893d14e60d3451542b78c960ada518c94f0bfe28c45cbc59718ba12cc35c926a929f165c49e8c5d129e29ca5cac9690b2e4eac4cb42b78bfe4e8415b4b91891e3e6a5bacb7526a92e364cf8ba7133929ce2f98a730b9e17348824ac3958611e43338ad284ef031413b8b5096fb2df42cd8a98970f3c944c24b4f86922d3a368c70106fa1b42590cb21131929862cc859714c12d7e4c384bf13090d8e1b185cd0bb24342582c53b17e12c0621b8b048a6f14dc60f44398a722c020f6c43903d921de0578876848714b41214b5581be318a503c327140d0b6e23c82da90b3039442c48d791ae0b025a5c59713d9287625f8a1c958b2f6c62c820118752a5610b888117c62d5400e8021004e28fc2f58a7b84c63ada51fc15308220f3250ec59724bd253e1a68ae8927f489c9cf490d87162d2c82748df95b20d3457248c99e4a26a2445c34d0a951e36494893c8f13020404284ae8dd7165c2cd898c8d3317f48878437174e33c444541c58ae20712323c441258913be06a878c88b7167c9a44375a266493c473835e84d3131c0d641c58a5a071489988c9249d04b62968593025a4d5a0e2c269038a006c2fe924f0a5a2f8c2bf86eb16462e5c317845b00b20dd4189864688b7461c26643758bfa006c927857f172e18bc296860700b2237c34c82c5127e120454a820706ea3f3c4d643758f122b12134c4ef038a006c0e285fd0c0e493c2968be30afe0dd419f8b970d72016425986992306081c323860f0f461d0c13489c3121a26c47e7899c84d3116c3e78269120513be473924f18320714296801b0afe2e5c59191a311be13345d4843d08ea133c5c8860f0f561dbc4f684ef13bd237e2398513028112964a782c086eb067c2bf82c5066e2e1a0e2c375038a0c345af41c58afe0dd40e2924f067e14b459182f70a5a44cc2fe84a50bda0a7423a937f16c61b049ab44a58c0e4c0c2f7842f094a29ec50e8959250a1122252d2210be6183c3d187ad0f4a1d0c38884a508a62eac46f8ac9130d0dd6927852d0afe383459181f3267107162bf809d172a07145c6830906160c3417b924f06ea14b48998607058a07cc3298bd126ca2cd4065882301d2167c0c387b10902388451f41c5a49e0dd40e24b8d853a493c3758b8c97a317f42e28bd126ae0b6402c4b8d8ca614b489985fd26062e345ee8140972b493c1ba8c21038b0bd429685fd038a194c583805917293086296829d249e0dd40f982c0909707d4160435f86e20d7c4254c1f853e31a260ac4351dc609d499348c986be2322607c59b18b930162cd899a955b43ec5564bed8b5a4d5a5f5cc5d13512f9e17b8ed095872b5c2418ac2921b24344d487dd13f1198617982170d310d061a0866097c7220402785a48c8f16b4323832d1d65191e2d686471d652f760cb8199094128764758a1d18ba25ac23e8a4c943b) (ReplayFast.packedGroup 6 0x3f7c5c484b3041a3d7c49a82370fe60bb41c4c7d31e4a16e2176d2450e324882114d245244212cc1068f5f126a0f1c75788190bd2110c2cf859304521ec45c483f307de087402782ec846f0e243e984b3041a3d7c49a82370b710e269229221096608347af893518124ab4474904b0f423e247e2852d01520854772836f088908de49488ee841b16e42b7820d0712252491083cf11de0a140e582370fa6149474c85b10efe1bc495382af053212ea11bc389129208dc3d1857a846f0e244a488ef041a48840e58285079e187c36b86e9046e4a9c157829909761eb42bdd22b0af512ee14287110d922b2482e8205026205a434a84bb0da515ee2be8934871308341c4856f80361fca1c4c8ef04420bd42bd87d30ade12ec2dc861f275624d40e5828517261b14385820517420c740f382f71e160b0c482806b071115be110856f05e915ee11082f5053a18ac922852b260515be2dc81cb053a08844f885b90c56189c922861f260614ac3e981dd275627dc7d1857b033e2c6c2b78485031a3a2a400ca4113a50d0609383408ffb382468d85908bef17dc400464d82ae216a0acc52d098a0f1c21e871902b111663a4845888b7134c8ef845b163d0ab608187fd0559145e2be80f0857307fc0944223844611cc687843f08dd09e62e28254844714641118cbf04f203042c0883b17b9088e28c8cbf0ca6207428b82790222030431682b90b8a232c2c0857921960b1411189188573194c65f881d04f215fc08880c10b020e7c51182c51b9109e62e281c70ca6145c316881d197e14642bf91010c9a07742c0857921ce232c2c48d3117ba09e48658207081215ac16292e7061e295c4f6904b0f461ba415c82930552266a52bcb8b16222b6c9708b2e8c6700e45e145a7894e4daa205c26b0816423431985a69447288c52b9391252629a252bca5727222a82330cced1f5222722e8cfdb209111562968217249e19840548be284cb1ba43a182ab0bbe115206ec2fd0b2a04747e78f250f6246fc33180dd02d609942e848d7874a235a556c5f50bf22b2a425c5ed10952a46305904b15212a764d38a1713764b844e64a958bda15fc2b88d4c890312a42408de89523180c5b548cf919e31744ef4a8985e6085c6f24919966a2462139c2f304e6085c2e2825094ef07640eb803291af2a7403740d78bd6235a039c0d700e529ce12d81fb23a11c5638a8c1d157e072c53b4a4d88e211cc21e889c948f2a4491f8ae29463170c3174535966614d22c3c5871705279e2358f8c929f2a245be493183a23bc2496c5f9239d24ae2358fac8e0b04cc5c783ba880f1e8c3d087571f12138217cc52f0aa9083e06982f882670fec1e887be818740b438e84071eca030a092c03d00de4f3c06b8e92822b1c141078115024a04cc6534115841e045464a4379803a0de248dc77908c924463fa825491e320dc5f248cb91e2232a487d08316a1161e2c3858919a1105678e8eb2835b10540d648eb8a5a4a02453c1b303e51f6e0d987da8f7317d445340bba66e02f405d80b9010a02047d18f670c4a189c8588b330f71109e2dd84268593073c16448df81e22c9a3f9c7f31315205640a890f039e246a468c2a10579227e0be931f08e9223e13a8a2c910317d425f81de86ef3ca41bb8464909f16644274859853a382a427c1d11615113e29c844e908f3b6476d83a5073913d629e84f5069a2d3a417c2f31651205e14e830d1c15086e5a884a104362da42c6481583a224423f9c4bb130d14d614e85348e2b14f4523427d84fa163a05fc715017d1fa60be92c48fc3360c26581ac8fb72cec86485ca8f1f3a1c6e6478da76e164c2de92f88eeb234415f92e7028d0c5618a82be8e8b09f400643c5878a00ca375c3c506aa14e496046b58c9a2182349cc8f0b1e0874019464d8062471a321c59916c1190619f8546846317d42cc81d10461186e1e085908b6f17ac27043bf88fa120c4f8427b878e13145ce843d077e415c757818107e6024c42384a104f5158632985ab272a172c044823b0ad9142e267881885bb4e5416e8af489d713145ce84d689d31c4c86b44e5812a0d9439a44e1a73e116c89f44d7878e054c3ed85e90fc113061a58b8489273dcc587877488d332bc87a4363838e06c2197c3b9227d03060e280c102c2279a14dc2a3160905860b080c1038a0cbc939829b18ba28445d48a0513fa1854947904f0906180c4ec866714190a6e14d816108d203040e2882f1642006c54a841106c511a60e280c113450cbe0b091b90ace006c17a856125010ade00d856682c311a40b080c1038a24ac62e8a0513e6284423c928f0c2a2ea44fe416188d2071406082b7125631744178a1109ca1934197816088d3071414d84690dd6006c0e280c1134628144f984790c1e1e8c3d686f50e22135c4db829509822844354831317520bdc2498b7489af0a742a144c19f9e486c82d4469853603040e289a31642006c26f82cd06c726dc50882fd0c023f3c90d866282ff30a40bf808900b10ade06081c512560ada0bfc17f110217ac0108a3e856f268c483911f13e50a6e0e280c113910a0e00d82f482c313ac2db86410c8613a423440c181820a0c0b083628507058414180c105360adc9d5860d17550ade555926b15ae185c827928f0c062b0c56c429b8536058406082b713da2054208c6a9062a)) (q (ReplayFast.packedGroup 6 0x128c01b8d2d0cd619bc33b86b1011640dc06883cf0159029e77e8efb00860e6c0538eff017e3a3407a8e16815f4f3c339873f015e1efa07ac16b01be0ffc28084a3015e109439d9035023d02fe77d80a71dfe0ffc77e85010946385c05f81751cae05e424784d90ec2337433693ce817f3bec70b84a321463edc33793cf19b9029e05f8e8d1c2e3bec2518cdd279e19a481687130776029a05fce171df63bf428480df00860e6c05780bf1cae03cc0c0850f041e056a05fcefb015e010c77e850901be0e6c25190a30d361cfc21640af80060f3c1ef86bb1ae9010e0078efd2212010c77a8cdd075a02bc45a88bf08f222ea057c00f22123bf40218ef519ba0eb405780f1066e000c0a39233057e05ec99f8277062d02be02182f9001e23446e640438086003c60c40a3a2e2395a040cd2d0e4635d2021c0431dee128c0798e171cae428c7db8cdd0946195477d404380a6003c62090c3183203d4021852b23b9010e1958af8801f3bec77e80430b62275c0078ef701460cac22f845d1df6337406d8efd0086385c2d884a30006310428485011d1a3bfc0be92f50102395c8518fb70cde34b48c28d751d6a01fc4958af703390206029808101e620ac08b40a399ba3bec77e8e170b62111c2518ef5174e4f3c334902d015e142405140af89464dec9e7400f801e3bec70b8cdd0946195408d8fb701473a3485181791cad003e77e8efb07fa0dfc2518003221e385c23984f109da032c12b800f1d1a337406d916f22d6395a021c0af1dee360c1cd8efd1df6111c25180030d7635d40218ef506ae337432a80a31f6e1d4477c848b0a023bfc2d38e572146385a021ccad00860f7c05f40af9b060e6c77d84470946000c1da8cdd1dea2e9c01e93cf1f361aec3358ef9061e1c5c0574125a79e0f44193918d0cd502be1938350814f428c72b40a3874e0ca420187df1a5902361ea8f9e80e7440435a405d81aa49dc045401588020ffc78088431dfd00461ef8b5a800700545f080111aea33740728eef00063bfc00a8e8d1df616e40468ee900ba090459a8073051219ca046c05b00f609645aa405d802235d466e805b01ca3bbc0018eff002a3a340b58efb0a060ffc15e85eb0bda033405a8c410382087c17382e11cae3bcc03c8319203100460018eff002a3a3477d850307fe16e40668011084a1ce433b808b006e3372008cefb07be3bd40088efb016e0f3c1ea91611df100560018eff057a02dc05980b50fea039c6ba8eef002a374402e86a7011a088411281951dd2395c0b881c1043e03bc875408d80ba19e405980b5016e1fd46ba8cdd006e004477d80cd0d9a1e6c0468ef51df20f3c8b0405d802a374405980b5016e1fd46ba8cdd0b7219b469681351df9005605980b5016e1fd46ba8cdd006e00440018eff057a17b42dc8efb015e310407a81791cae05c400a805d036e218419181e103b614f42a982211dea0f7c366867d06a5017605980b5016e1fd46ba807719ba00dc0738eef1df6000c77f83ff0b722cd475a8a2f15c208ac335825f04b219dc7808ee90f36162477c401581ce3bbc05980b5016e1fd46ba8cdd0b723bec0288053166a3ad477a8a2f0456418c3664011891e3bec0018eff002a0b8c74680e7024a35d40018eff0662029c02e80a31dee004477c4331819a3bec2dc80031dfe0ffc26c87630e7a10aa171cefb00063bfc1ff80cd0a0605ac70b84d90ece1acc5ef8192824b3bec0018eff01c63a3428180e51dde33742dc80cd016e385c5f0894d0d5e1aac359866d01861cfc0928ef70cca3bd40c885651e01065615e85eb0bda02d46208221044a0652001c2bd1df6000c77a84a319ba4f3c3348673205a1c4c39f8efd1c2e0b8c8518ef31cae0cc407c8dd108863a341ddc179091e129c1dd8ef888871424099850f1df1000e77d800308020ff42b78f00832b0b9c77440039dfa3374578800319ba385c77d81951d1a0b8c34d873f1b2d0b8e0ca8d331d19065615e85b9016e02cc05a87f51aea34b4334902d1c2e428c1718e56800702dc05a80af1de6000c6ba81951d1a2094777825d088605cc70b444399ba00dc03b82bd0b7203343418b35036e40420cacef319ba05a40018d750b7200dc77e8c7f0cd240b485c8e16800716e477d80cd01ca038c66e8eef1d1a0c640b48efd032a000c22141958a1204dc0ca8c7e8887016c426844289d30fec77c44a395e23372107cef9091e0fec27483ba815b395c9c28ef8802b140477e40118022039c77780771df60ffc2dc80cd0b123ba412c801520e6457c70b4015844a0964030820b002a22ac056820e80233c042778eef01ce3a3403085b91df6146c3de873b0e6e128c3af85a30021128e2dc87210945146e74680771df616e45aa44ef80ee018477d83ff0b72033412f86650e6e1cb4056c1751c2d017677d8eff07fe16e406680771c2e01740ba80ac8147337401b805b1dde01dc77d83ff0b72033405a83d509de109487f8221044a1cdc59a8ee90a36028c8418e5705ca3bca056c72d015a1cdc2478425079e0f542bd45b99df63bf42d8c3af19b915ee7cd8ef88adf196c77b44bb999208942c48ee888871cdc6cb4389a4963a62176c1cb234108de71d8e9884530c4c065420d896608347af8935046e1fcc11488e9255a0e22114c4b3041a3d7c49a904b0c021e847c48229099e) (ReplayFast.packedGroup 6 0x17f4141805881233f1404d864f0b8602441b78365020e160a048c0910136026432984c50c962e7431383c71272091405b90b102ae02bc0558032815f026c3258653098a189c04c8623078e24e412280b72162055c21e864f14960d5429a85828123131404d86530c962e7431383c70122206449c821d10ee128204dc09b01321c640ee409b8e32026c04840ad87ba296455181cb15f5004e40a8012812313141e390f715e6197c33a85930b2219340aa85e9094212ac0488660814f07b444640a18c56179c177409b878e131404d862f05be415a04dc099098a17942ff8d8f02ae026c1fa8c1919122f2a04dc5e51b1e055c04c84c50bf6020c12280912726087404d8032813313141798099078e24e4050862f0112029c12a824d012614c42e540a7878e131417980a10c5e468c04c80a7048233b2053c0890bce0bcc895825105d2024c36085ca81470d6c44740a18ca6192c275409b8672160a04cc4c50f12135a046c18f26964c1a043c7590dee2d9a040c0ed03890176296815303ae076415283cb0065013621884068087012c8fb403f8c061c1c2ae4039899247ba01bc2fd0f6100862928642802b3dcc3bf86f1055217643cb4013924a24cc0e5891680231324060400f9b9237741008c9a800702e40c085b5006500060088e8d00020f3c0098ef51df6003c0108ef88003128c66e8003073600046e880391df6036c03786730e7e003c9b68ef880273bf4001839b0002374466e8039001e3be42518451024a3bea001ccdd00063bd400983ad1df9004e251800100063c3c6e88ef51dfa11440a2894480073bec0078ef90026196c780840519ba3bf41d780031dfe140400a4003806e00447468001000605f40a2819c806f13ec66e8efb001e3be4009865b1e0210140008dd10072128c5e18efc802b0044746800f1df200046e884a30072036c00a806f1dea19cc39f8425079e00861ea8cef1ae9004e77b800f1df2008401b935b00263bea01bc00f1df20ca420190af0e3d008677d83cf001e3be40088e8d07aa0f446ba8cef1de9004e1d18efc8023003c77c801107f63bea008cefd000237442518efb0a1218cc66e400f801e004477f400f800237440098e5701de003c6ba8efd00420fa477d8ef519ba036c3464021801e35d4001809b0002374401b8ef5081e004c72b800f1aea3bf42518003044200fc010804d079a337475a848f075a251c746826104ae084c77481ab04161b3c33693cf1df500fe0078d750006026201bc00f008635d2009c00f1aea021400180111dfe103c25381810196143c0ae802d003a03e404b8e0b04220bcc3608271228218e2008cefd0002374466e80390946089c77d400f9df603540008dd1007e128c77e800f1dea0ea42288f3b002219e400981ae801f3bf477d80011ba200fc0078ef907aa0fec2d8805c801f3bf477d80011ba200fc251800f1dfe14041ff8bc319b9003e2dc8efd1df6003c746850901463372007c0810b720cac66e80850002374401f84a31a5a003c1e78f9b0b4e123c01b8e5681033bf477d80d50002374401f808709463bdc1d183fd00ba0f3c1ea8ef9010a0cb40408e8d011a169c9c18e57091e337401b88d6811b3bec77b83fd1dfa0e8c2518eff0a0210ac39b80c31c2d02061fe80011ba200fc1d1805d07aa3be41e780d5094614243db873d0d62064c068816b1cae169c77f40438006257a01bc0011ba203bc334866b0d4619dc0a7800302e205bc77f8ef3081e20a44058042802b4f3c8458132801301f41fd83d11f39000670b8efb19ba00040798e5700123bd42518fb5279d00060048ef51dfa00041d68cdc8003005472b8efd000213ec25190a30d363edc3a9866f0916111c66e84a3010100560048ef5002a3bfc66e8efb07fe02b200ac1810a1e028477c848f00123bd400084fb1df61c1466e40099df6002477b8efd0946000c1d180150e7619b401b8ef9011a35d46968cdc811b0fa435d401580123bdc00a808d1dfa0e8c1fe8053000213ec2518cdd01b6029c2128d75079e34b41bd866f0ea2154c060848c811b3bf41d183fd065a3be401b873b19ba000427d80db014e03d421240379dfa0e8c5b940159dee3bf41d183fd000213ec0018015065a07b477c8d851aea03540464015888e3bdc77e83a307fa000427d84a309161d343a7871d0e764d6c77c847309ba103c9b59163079e35d406a84248013337477d80091aea00dc0578efd000213ec2518015079e0f5477c8f9b17860ffc26e8efe802b128c77e83af1a5a19cc39f866f0d62033c00084fb084a0ffc20083fb1dfe3c0477c850f010a12ec72b8eef01a2005474640099dfa128c00186bb07d20f3c77d8ef907f6337406d83af014e1cec39c866d0e5e002403740af894603ac0798e171cae05b40578d75207e1a6c39f8cdd014f3bec00186bb1dfa000427d80db075e029a057ce1701e6395c0b680eb1dfa128c81f8fb70cde337469683af1df502b600084fb094602ba053c3cf07d213a421240a3819e128c69680ad0cde075477f40439dd20e3c777400f9a5a033c6ef4001814e3bd477d80431c2e00041fe83b51ded00060538ef500a6003c05f8ef7000205b405140f587aa35d205fc0a71dea0ed402140019dfa3bec021839b0946000405f866914ce337205fc71d205a0e1c009903e801300241de40ad81be)))) (q (q (q (ReplayFast.packedGroup 6 0x1c4437d80f7053a085c70587fd05ee034c7f187d0821b15f4416410b82162ea441f410b900a043403a84d7102603a4416810b107201f426d883107c61604406410d82161ffc07b88390dea1c2c17e8fe30fa2193c7d1883882170f0c41340f780f201ec3ff82d3100903967a58e9f06323cb2069c2c31e41034603a80cb00f201ec2a88e610fea039415a879e8193040c23d8e7c81733b2c7a340b7831a3d0a042c9a12756287a041c08501062322051c53d03b9021604286010c26166494f904b209e1e847c489971342265427f84fd232d021630086130b324a7c06440839e4a020c2cc8221010a028c48681c7029e0302051c2210966083493585ff01220bd436f4085a51a02e44cf408380e6088429e84790906121c07888f7133a17fc6c1843508d20302039cf251341014e97881b500650146029801c805f211c1ce83ab15990076107810e8003000414f82a100a2007404280330666463a00ec0010bd60a7c1508051086a164c0418033179e0144000829f054217ac2c980830066081c2c6859f005e034414e8293086a17fc8dc92e525820dfc1ca80f702464dd40858133099e3e8c05181c70472090403988db016e4b140b1810d0dc62a2c12d80d3003a295c347811f201a04a200ed265003a1e8c567860f0416120c5d9410d93ba2a44932801d0f45028e07b80010bd6164c0418051053e0a84019802f053a042c9ba91b90b1a006c2d6889d014609e207bc001054200bc028810e81a301a42c9808300660d6c13a4069810a0f12028c02f00a6012c9b3802f0002014c02885eb009601a400d825501a2141c312861105660ac499c8f9b03a9034601780510182000402985eb00960434034801b04aa347c162819f044a17142c6828b0e4e2772034c01b04aa17249d0402f80020a8414f829d0bd6006c01780d10bae009c9d0926900d247fa068d18f000200bc2f58435082e3e6c787836927262c8a017c001053e0a8400d802f14d600cc36a8001053e006c0178a6b123500be00085eb158e000414f82a1005e0d7c0f0402f80020a7c48d40298552268a00ec6e9055226a2000c001202e14b429d801b086a17fc787815104220da40f08a6b0fb1000680b853b0a7200742968af5003610d42ff80730d4229ac55e87d900a6012c68f84610b1610d494a80010b020542000c0c1033e0b1411280011d3a3a146638e9f1aca07f41ec8a44803b405c296802f005200b421a801d04221c94342858101a10076150802f003a00a401684350bfe4d8c1bb90c501ed089e1cf8dc081a30a8401680d12475083e108820e844b2cfc485420f841e1104017801d00520894554871b0bfe132c2568c14844b17f4107801d0a5e4e22108c3b526c5083e0168029005e2af49b183b511ce0de20bcc179134103be07780b727922ea48b0933c816f03bc899924f175214b43fc935516ae08e405b40ef8ff20a0c077420b8c06182c3d187a90dd21e1416582a8836f004c8a88be9039a055a0dac1b7036a098c7df41efa24e46c20efc37f076107562e2858c838310f42068b12835f083458541ad8b3e163a0d5ce87206506767bd91ad1f01065647a8b4d1301064e1a582ac830318845ac86f1125d05e682389b481a735ec07080d31919028e03f872301461aea0bac525109d05c69e487fb045105be14281cd046d05b61c48ac882d7073c157867b08b21bba0b0c5f90ac6255c3108281038e1bec985824c82bb03f40e2415b8eee073c0f7415792de040c4b24155a46e0552085c10d02162c0441b8b2c81d344cc0744119824e04620aac599126102f605e874482a705ec44f41518a66113a05dc2c30175053e04887e4828f12dc20e40db9806036a006c5bd001905162fa81de826718940d6405d853a017436e412d807609b453941259d0e056a08fc1eb0dc62a2c1be82b88237118c42c411789ee2dda07cc2930bdd03d63548fe916ad03be2d68bed255a3acc1f38b57211e493a064d04f24d6024494640c78b76323a05bc52d25de0cec1e680c9016e031c48740ed97da081c5f386a881d7165c2fb40e980ba115206dc4cb10a903560e782851726231a068c2c51505033e484899681873b840e240bf879e058205cc615251d02be265865880871cd421b802700864dc2055c4c91c61013e302917e801f194c899804f099215fc05580af0b96434c2be859f17ba02e405f836b189a154c1f98589197e14fc26780cd01860b14088839f001d030e93282c502221202007cdd7001e37740a88dc8817f02ac2fe804f0992194c317852d0aaa43547d240b98ca6013c2fe84c9003618ba057c0af015614b432991831f9902be2fe804f0992194c317852d04762fea055c5bf009d02762cd878a8137144c11185ca809f17f4027852d2266194c14e85ef257e4c0c51f8571013a02649d285931d66432c2e282c105b2118c35c80ab01d102669119364809f14b4027855501324d5c8478822813315fc2be85710da2013c29685550bfa026457c8f9b066a4afc2c98207013502ae289822281370a4c2cf81c72372102423784cf153a49944d4863d1ee90266296804f0b5e239c2fe8099274a2a542f740998a5a155489992ef25ca29da027c04f0506159a027c52d0aa6026409685710afe2c8c89985fd1c1a161c00d809b09ce138c4018255009e1e4204dc52d0afe15c459184728133) (ReplayFast.packedGroup 6 0x2e400387a30c16180c41892d9007e15e4078405d8172001c3d1860b0c0620c4307904b0002236423e8f8a803302e400387a30c16180c418860f209601d403c807b003201f4448820b038a071c02e81b480fb02e400387a30c16180c41885750172001c3d1860b0c0620c403e860f00024b644598479117101f605c80070f46182c30188310b761bf401fc0b9000e1e8c307848308fa00044f840198172001c3d1860b0c0620c4825887925b215d44398f8510d5001e08f80070dae006403e803f0462053c114822f01ee025a03ec1c7014a01f400c80f6814b071c00c80b9017e053a03ec1c70032001c39980b90be601f404b814f025212fc43a88ed0b363c9a04bc0b9010206ec1b388c080fb02e482588d8807f001c37480b910ce009e91682a88033001c05c8163000e006405c87f1010615c441640198ace0bd400c82dd1061006691580b8800f1fdc06486f50dae02e403b807b1e8e001c00c886919fe043c296810b0185006600c800701921bd401f81c7004e03f408740278192001c00c803f0dea3d1c013403f879e1bd47a380b9088e1d5c374877700f201f415782a901fe17742ef85d301a6043c2a38f93067e187c42f849b1131006600386f51e8e03244498019000221a2013c1cf1091006637a86d7017201dc03d8cff0462043c005c1c702b9001e06487570dd21b5c03c807d00ee01ec08f8007001600640e382af055203fc2ef8027007e08c411a80db118500fe03c807d10da083c4384019800e03e2005c007023e02e406480c103c64a02003c11f0192001c005836b03b9002e06486e9100a001c0e382af01fe0aa42ef811f0dae01dc03d8027001621c467b885680171d5c36b807900fa01dc03d849b0c3e08d43f840078192047c003836d249e1b5c03b807b105a33fc3f84007819207b403a86e9019208cc265811f0dea3d1c3ab877700f201f403b81d50bba177c01f821d0ef2002c51d8019067e0d8407d8097000e0a9c2a38d6d1aba23842c482e5093a35cc2058d6a812f132c03a803f043a00643bc807900fa03941f48db9054e394a005c075046600fc10e80330016029403c807d01fe03cc1578097208a31440688e51045a3304733812b034503462ff858b2199025e03a821d006603cc3cc858b250100fe2ee8075046e034404b855101e600fc01940d180ea01e403e807b1cc6164c07987a6812f01d41e0803f006603cc04b8fff05e202d406842378bba132c03a823704760fa401f8018847701f403d8ec1054e376211bc07700f635a41538006807f02e403a802d053614ec29b869303ce20c42cf803e83ab02e406487a90f0a1d5c37a86e900ea0aac07f8a3b046e17a421d87790d26087414d859f03ce14dc418860316924d540ea423781921ba415580ff1e51039603a83e901ca17fc16f82e5095a1292072c80500f201f4735915d05ca235407242338bda0a4c15580ff145a105c419411f80020326064881a81b7187c24d40c98192036c3ab807900fa36ac409882100ea135c08f40db829e036c0e382290fe208be03e80790eae36ac0e386f50dae201403b807b045e0a14422885110ae3d1c048810a84531b5c402807700f621bc117828510a5053e11486d7100a01dc03d87f119fe44f442240db8fe21b5c402807700f6036c43f91c910a5036e06d80f7817207140a787f901ed036e37a823311223d1c06d423380f21bd4402807b05a6036e03e80790eae36ac05c81c501b6024441040db81b621ea114c7570dea201403c807d00f623344628dab11c2053c04888ed05a6226a064c6d7017217cc03b807b079e08a411b84bf019208ec0e288750b3608cc3b882810c262d5c476423b8dae071c11887f081930f3c06480f9818202e2064c3cf04761d5c37a807500f201ec44380c90bfa14b40ec81d700ba111443d80f905a908ee1e786f51e8e20b403a805d0ffd08de1e786f50dae02e403a88cd038a071c118886f10fe3d1c02e8894846301dc03d8c1084531ccc094881a841f12e424d420b817215d40df88c108fa23620eac80500f201f403d88ed25da226c04888e11b564a0446641bb8172180430580b8836b37e44514163a45620c2094c07d00ee165c1f2411f81b61fda087c8871e8e226a07bc7570dea01e403e80c9021e3d1c07b410f8eae1bd444a8f470191043624880c0821721a43ab86e90dae01e403e807700f6071c11a82a90c3e166c2ef889309364bbc1e3889881ef36ac44c40c980f201f406440db8dea4802069c89301b62252064c87f1b56220a05cc0b9107201dc03d87f10192206c3fb80d30fd6072c11781bb0db217647e582af02061f4499b820d04620432069c80501721fc414287ea81931fdc06480b90fe220e403b807b001e15dc41688310b3233fc0e885251d561b62064c0c91042130c32c88388193209c41c80b90fe212d430a8577106215f40ba882c817300043fb80d3017220e40858821104e206c06486490fa102e60698e2b01a603dc3fb881b0fa2040c05c92db0ffd03de99b883881a720fc069882702162084087875b01ed043e03c807d1b56000440d40f790724cdc3e88651100a042c41085fb00f201f437c86ef0e1e03dc179829d1c62216401c85430fee131c17b88130dba071c40d831f105a479c7e940d3821620e403c807d00f613ec402883f1042006c73f84d30eba)) (q (ReplayFast.packedGroup 6 0x3de28b80f081ab03544cc40f58c3e42d4249917f0f8e07ec3c18b4881ab03544d680f10afa276414a896b0c3e484c0e78ca881ab035425980f10bf6193c07b40d5933225ac078857d13b23a643bf86f1254e0a4c0e682af137e05b406a8c8102de0bdc09881e725c623f2078c0f513b227742f98657004e1e940b281d703b21e2c2cb80f1130627442b080e481e327642cb80f113062774404899913a226fc0ef89ad012221645db91da83bf180406e41d993ba27644cc892912d5075e07a832482cb009c3d189d91726266207ac9dd01ea0884077800f133205941eb88ce82cb03bc4ee80270f461ba44b58b7b001e059404889ac82cb277401387a30dd225ac95385df0a5a277c4ea840713ad03d603b8982812f3b5413d4045804e1eb438880ef008a03d44e44045804e1e8c37484090106011404b816512ee263c70a8817137105960228603004e1eb438886a90ff22d5c17b8281063a25a42ca89aa808b181c0778097081218c44d0864b0b5a1aa487c82f70b062694301860b0f461eb43a187111346020c3fc8b5705020c744e18a5d027a11e408b8ab709e60f042e086450bd20e6c03e81652232025407f80450f4d05961f88ced067e1f3c03e409781de10242bc80f1077e083401387a30eee1d0c04b81d703b20d2c26084530bb6151c0e381cf018205944b841d9804e1eb438880f51385075e20489a1133a009c3d687110f461bd416d85df27661aa43fc820705ee0b3c07a8aa6812f272404b8026835b0a8c4074161838e05e20abcb4514fe3c9434541098c7e088a076c15711e503a68e1850c81671f240bc407985fa006c0b0407780f201dc07680e904e60a9490e80b3151103b603b80ed17da08e45ab40ed8afa01dc0e3857f0ae203b450981091376273450b86051fba4b842cf8207157104262be89a701db03b42b8807703ae01e42a9854f03b2071c2bf81ad132a04343d4872b226617f40848ab7156a2b0421084830dc22aec0008b2513860cf41a381de8213266424189a9006e04242cf899f164a0b5a0d6c10d0f461ba42fe82a905261cc2076c57d00ee153c0e38571001e26844da81790dce1bc437987ad01da043414a8a1316722ed497686051fba081c0d64079845201dc2a9822d0472090403c83590b9508b603b854f0bfa163c34b85c514620fac128422980ee154c316824b07ed089e1798311117a1f040d0830b05d5089614793d680ef089403b85fd00361eec92785c50b922c0c759422580ee15fc2fe852d249e3b841f683e9048628c475941178c96045a03bc01b0ae200042bf800f01de07142be82270bfa14b49278be30c5e2c8c11284cd0526473424f84cf00ee1a5c2cf8207142e273497489ba844f15fc31385c30b9209540008951249d089600093030999083e01387a30dd226a4105d047137903460e880d083832d740e241bf8122029207dc0270f4617cc3b88c5d173d01ce183870301f5009e039860b24f6009c32993930a6616ac6ca81bf041e070465f85bf001a082a107c3c31b2a16ac29993930ca611c42378f9b072e16fc105c5cb230620920dfc43f066611c20b8c29d061207dc160410da4f6182a039c409004f183c30585cd209617cc039810d000205c40df815d038e082c24189a1153e2e0493680270139082e03981710c16180c825820b00e604340b8815d038e06fc000860b0b9a412c2f985750d322d1c5689289004e0274542420b8afe2daa0b8c10d0002183c3058603209605c4241820b0af22a940418bb8841727640418a8482e32ec40418a9e821b183c30586032096181c5738579115101ce307860b0c0603bc039810d13e211f40788579175e2394041817115360a3c5ab410d8ff64f24077860f0c16180c8258479090628cc2bc88d316ee181c5cc8083152501ce077860f086a00040f680730906083c0784073800203bc305843503da01cc30185d31342043454c8baf1fee0bdc2af8a52821b192c0418a9b1fee0c3417a810c80e703bc307904b041610d400081ed044a2cdc0398a74844b120c46f820f9b060302105c60f0c16180c30389590af2272a0f6c5ff03c73eb496a8fd708c9009e7e587a5004d075632b829d1c620bcc2598bad0b2e274410b870d14f5001e0038e9081bb001c06e41bb800e33a20dac00712b90696003865c8347001c80e4195800e06920b1c0070851053e003915e8253001c33f411f800e1a22087c0072149042e003868081fb001c81d40fb800e1a1a00bc007002d03e6003889681ef38c44c140f38472172a072c00f0b05036e0ca808312a9034e4d08f45136903462cc8796819316a4803407d940601f405cc9d50b02280203ec7f9017203c403e8abb0af22bbc91580978f5a1c4407a407d81922c5c2bc8b190c0601f404b40c9852a27f44b88579039e1e744ff40b98afe2752052c1dd0181025e30587a30dd2411c4d9407d839e28da03dc10304c901e62c483f080ef3acc24f862e80eb06344f8405d98022efc0978bf2807f0b14088819f044a089a00cc4d50b424992003c0b9000e1e8c3058603106215c400c80b9000e1e8c402860b0b9e412c03b803f11da093c432403f803202e400387a30c16180c418860f25b2020c47184790906233433380f0803302e400387a30c16180c418860f2096006401f887925b221cc23c848310de199c435403f80ba) (ReplayFast.packedGroup 6 0xac03e8064813f027c03880270f4602245c98065056e29b204fc0650112009c3d186e90ee5022e3d687110f461bd4979905b17364bb2044c065008e221447b807d06b5014e179805280fb00142b685bf17ba0022023c04700e301c4032406d801e2bb2023c99f00da011c01c807d1b0603041b189e280fb0014036804700fa4a7c4c4806509f60c144f7911f016212cc4a9891280db011c05c4049801e0192023c04700ca13ec4cf8a01060a122430487a30e8601b402489ef225e177c22b834b00e3003c4fe406d80ca048c00ed1252372347c00e40478afa27f40328577133e0e6c4b8826913de11fc023406593f627140368903031a01944b8819f0b0200e4242806b199501b6032864f1f4501964e289fb1402019403689b30ff20a74038898905e6085c42c8eb724161ff45b74071810627f2036c065136614b4940899f041a27bc0368077131101b6002852d0afe00e40778a03151a1eac3b784830f5a1c440469115020a040440f87a30e861ba414e841f0bde10bc4b88453254e41745648343052e062c17f81a280cb267c03281c700d901be37887ad004d0196032806da08e1bc43d680271401019650080bf07c214f40ae857f0ae208340228039021a280c241841f0f5a0bf408e84ff11621e4c388881f063a062c0c7825f0b3a047a031c0050155017689988e70a5a10d426584670285012608189ee808f073c0c94041839a3d6a01ec30b024900ee00280c1000210d40f140358a7600b410e82a3035a02a490240098a7600b400f85730d260bd2002c91501b2022c26780410bfa18ac31185fb0bfe00142bc85cb0b3e002485590cb178e0934511804500c900262f382c1000a03645ed8bd900762f1428486290c4614840208bcd1792096c02f80cd0b9600d45e9839b011618fc0c18e0917823f140b3800917ae456c2c480a1051900ee02086230b9600d404584130c5217f42f1817d007618fc13f87f5158e12841fb8b630ad60774078403b8bce0b0201ac3b501b1001606c83b5000a31c463e803d006a30ec06a812100da31ea01ac04118b203642bc839b0bfa188c0ee87db044224ec624400581b20ed42fe85ff008e001401e803b0f1e2ff2002c04701b201041da85790636188c2fe85ff009219a4816800503ba3a1c3ed8221006a3734020805d17f22ffc45b8bf6800b0014031806d8082188c2e5859f0116133c2fe862b0bf616b42c4824d1446019693280ac80c70014023808b17ea301c09790a32762306a024c0d9073601042fe85ff00de048c097805d181a06ac0448048800b010431185cb0b3e03641da862907de027c03680470082036418d839b0bfa17fc032873b0cda00140378071024601740d58062800b001401d409f8116133c31485fb0bfe08341e1915316f101b606c85790bc6432c2c940658082036418d839b0bfa01940ee8221000a00d403680d90736010462b809f18a500d606c839b008203da002c62907de011c02085fd0c5600d4002803d14a2313c6378c4318da304c5fe86cb07f6096c0978195184d03de627893b188501b649d8c45013e311a032c03b00c6019407b811501b20e6c61b812d1889019606c839b00820c6c01d806300e219a481185f1189e2eec6378c43186631b460983fb04b624ec6b3812f01f20194036411581b20e6c020831b00c601c4339873f01ee027c623812d1871036608c80d9007204541d383af18e9046606c8039022a010431185cb0cb64f6208ac0d90072010431185cb17b20e8c1d48bd50cb62f4a06ccbdb011601042fe85ff0232104c0948c5918e20dcc8ea832b0f860f3c5f78aa92492305c60080d9022a30ea094cc670071046663b8039074a31f206cc56900c501b606c806c822b08ac1a040f78082315c5e6812118a503560208ac4819b010418d80e11799022e2f2846e80c7022c0318bc703fe30b2031c20100c5022e0208bcd185e07f461f4089840235da024c041185e0364037812f180d00ee01d8bd300922f1a01dc03d007630ca020c5e7008209c413782c0808303542fe85e5011241ac0ee8fcd0522033407b812327d61a1401c8115177a2f1c5e28bc117b201043e48167084234a404541158112179406a8685007217f40ee8497186103de2fe81dd0bf60b148fe8c35184a03dc0094113848e020c49140f7826e318206ac0d5011218a42fe85e70bca0b040ee827120d6488c238819107ee03c62fe85fb0182288c0d389ea81ab432413780890bfa17fc2f281f9003e00b40188fcd08de11c497a839b01aa044c08a92b30026308c603811917e903562ff826f1f9a4d0a057c21325fe094201cc0f10aee00e203dc5f50b32499a01cc9db026200e407b89be807326fc078857d13b2059406a8657133225ac03d8bad0036165c01c89d080f72664078857d13b2193c0e7807b015e3e8c47e819f0222200454b8dbe80f703c42be89d901aa195c5d6859702ca193c4568b4100023e8c59e88fd1286063403d81030d3a1c2c3b581391fc602346d2851102e60bfc26a812881ef03dc00d816481ef03c42be89d90a4a18140b280f701aa03c42be89d9038e195c58585971d0e2ab4327896b0bf626644e881d50072124438689ad13a627545db82fd052a10c44b0416592d605944ec816f14be035432b802082df03c42be80d50cae27640ba898282cb15f4078413193be))) (q (q (ReplayFast.packedGroup 6 0x40518579004e023c023801d0002028c1cd8045134201844d480270f5a1c443d08f89079e1804039939f09a60bdc1358859016e001c0d486e0816f0c041818aa6800f06d400380df0eda0c844e1406180be0184104888881471e8c3a1803909822672047c01d0113132409881390505021610a865e8107128430d4073804e1e847c487b11fda472c2cf81d4807712ac023401d807613ec041897d007601cc01387a3010a185c3dc83c9003a0bd4265814309f6020c4c087ef03be264a042c01d007613ec041897e80e700ec27d8083003a25fc01d84fb010601144c9803b09f6020c4be80270f461ba401d84fb01060a5482393b501162602021c2fd01ad00ee0ec803b003a0bd4098403b804e1e8c37487770f4a03040e3838b0792165c2a2854b0bba0d34154803b127a494c531403b8b2e17cc07d401d8a7a007404780830076010c30f80848087083425e84b5008e443c0218984807714f4047801d0106028c05b803b008e165c01387a3012203040978671011100ee06d80270f5a1c443d5876f0d3e0b1c3fc80731e86044c24180391b0600ea039ca7900e6249a05bc01d03b101ce2438e5b21c63f0c0c680b701c20974074813b02ee134403940a3804e1e8c2f985d50ee2243419f81c70c2a011c7e280c0803b1fe4047801d027e023c29e80a302ae16644c388f5223e25f2021c88f1b0610dc3f1804281f70cfc3eb8ea7008d028e0ab80fa811f028c060808f027a05c4041898682e30a7405180c115ea1f8209fc53d037d04f622385f3004e1e8c09e80c1038e0e2c09f8a6102a724f43b8413f8182071c79281b1130904f6097808f899214f4047412f8106076409e898508f2009c3d687110f561dbc3d18743088e01144c08993011a024402384c11fa21f3c50386e081af1adc62e91bf030e12cc28e40d58b2e222a047c0111dd5014e3c780c08063011402380270f4a17cc3eb80fb126e2b7c25b89291485004600180310a2614542718199032e023c89b80cb00a6004417a84a12306118c0b885cb015717a406b408f81820774029c01b01a900c60eb8003032e11cc23780310ca632fc060828d044646542e581b304de06f2008c00303ba0044097403180060f0c0cb8b6f1f4e4da40cc8eb703ba03040088ab10435000e01881d70006014c91981710a3e07d404781a080a7000c0188195041a075c01387a30dd2061c45e83110dca4b9c15d82bf263e0a0c14f868500720efc0de815308ea1fd4267882503c603a40b08254800700c40ca81d7027e0c4402992e700064e5410f884b0245000e45e831105061b9410680270f561dbc3d186e9030e000c85b84cf02fa20943fa81ad04aa14340b04003800617b43f4936880071b9418892e70006007c160808f034205f40de8472811f06f4526400387f220dc00182c103ea00ca029c031032a075c0c38053053a009c3d08f890f461d5c0df80470af214cc01c80cd03c610bc0fd8055942213845024053853a014c113403183da22f401880ab00a7038c073856a806300c418881f903ae0c449738031117a07f40f6801b032a083401387ab0ede1e8c374818705824654149846f099e05f441287f509f2095424781c703c201540bc82a903d62e32018c31103da075c00f802d00620a7c04781b903660474160805325cd023e14f8311117a07f40f6801b03fe0b0486588a110062174239808f0ae507fe0bd880b122107f60f6801b225507b60eb81ed099e42dc02381fb1422134c50241fb81060764269899283db065401387ab0ede061c0fd808303d907ee10680270f5a1c443d5876f131a28140f58a4920ba270a0f6c20d130e262c0f5c4790a19078e10683bf01d228140ecc083131506560eb800126ea10d40be92c5221e065433887e10181075e0228001086a38ac0f686e50182132c51287e083ab142c02341ad808a0efc01c868507261a420d5ce971351069e16489f281a7034c52a89a0832b130c512419390fa00ca0c8c0d903c1063e048804682e70f0c023416f896e49820b3c1eb076e00e20aaca810a4104ce0e88154800b001409940d7800a035a0b2c00513cd057600288f080b3001402c4143800a1b7a09cc00512a504de0028806826300142b6412f800a1ae2096c0050b8d04a6002937e824700149c34121800a2c9208fc005257d04760029302823300144204115800a433207cc0051c6103de002882a81e3001485f40dd800a1bfa06cc0051f590356002862e819b00142f740bf9362040c4ca40b988c63f22025c5ed106e012c3ea40b1962a216410b811b0d822bfa056d239148d000e002802d164a191c0018fa68157006c58a8463114902a6262804681432be40f58038813f01344b7408995a62e4c543407d8b5a0e02038ca0500cb28447e889f28093121401c4047809228040329337008d01b61a580388093001402489c5004e1e8c0368071008a280c309806509f60c1440f89fd13de4a7c50e898913c613244a980dd136501b6032806d00e229fc55d80451406019401380fb0f421eb42cc85971f121c445328ad50ca613240318aaf25e6106c8cb407180ca01c401387a300fa03040e38089149e2b542cb890c81131ba43bb91ab055203fc2ee86410ec901f6032807d008e44dc1ad4047808e240a03ec00500e2009c3d18089172601942638047013e01f44a9892080fb) (ReplayFast.packedGroup 6 0x6414e852d012215fc023803925020efc106800b0396009c3d186e905520a5c14c85d30bba0abc3d687110f561dbc3d487850d8e1d0c0068035139e285441e89f914160a14564905d020a2e140468ba1040a099c0c5834303460e849b9855a806b002c0e580270f461ba415485df0f5a1c443d486c7080e1f344e3403182b2011a00cc00f005214b42bf80ef0032030c7fd805c8033181c1068449130e003408687ad0e221eac3b783cf0006264c4c789810fde262c62e8019011a01cc3c382ff0602042a014c0c1001a3fec014857f18aa0282014c1c7001a03bc08687a30dd20aa4149852d202d00362b88029014a00a400693950b56194c01a4029801a00c414f829d003b15849ca85ab0ca64bf42e5400d805200342998ac70b56012c08b8571004e1e8c3748031053a00a42d58107008e0074150829f272601a41dc82930bda1e847c4800300aa0aac57d8abf1566134c8cb4055800603fc20b8064809700a42d58107008e00c4150829f272601a41dc8c8f272a14cc563829d052617b401387a11f121e8c3748571001602cc09492fd259e015449f8625009501560018aa3254e2bea025c00300960db4038404b80060fdc0258070806b03cc060402980620a4c01387a30dd215c40608003038e00a2018c0310a6604740239017019a10bc0138571008a1e847c487a30eae000c02a40318062158401885330ae2405c08e80cd085e00d400e804d001a14cc56380b5018a08640fb827d01720b02026c4c90b56194c43185ca806b14cc0238045004e15c40018407142100c6299811d202e03342178035009a15c40228047004e14cc018894f080e2c72026c0350a6604740239017008a047c066842f004e1e847c487a30eae1ba42b88003147e284406084e102c100d6299811d023e033401a8a3f0f1a030484793930ca6485497c40358a66047406685332726194c04c92f8803b000c502400b803a00d4296800b250201fa00ec03500ee002c026818f009a00740308085090600e46c1896e810b018400e84d3096a013401a800b058e39e4370907d0f6a1e8c3d5840104d61d5c3b78f4301be05a404283b9092a1264219814d20561f9c08740859f8e25ba030c01d09a600d423c8fd10f6a0ee45a9404d803a13ec3068963181e25b2005c00312ea259402680270f461ba44b3800b208d01360308965003a259c03f8aeb1cf2071c0e2896f0fda14b492781c1009a0d7408c804680ff01144bd4061803a120c2bf8038807b133c01bcba3008d007600e8035800625d200ec00f12e5000e01a803700c2009c3d1807f038e1ba4001803d15a6411c00e8b0c807b0e2c01387a3000617cc2cb81b102a500de03080270f461ddc03f81c7008a000c06a803701162b7201bc0270f4601fc0e3877700c2035404286530006022c00e80371555007600e853d05e60a7401e408b804e1e8c3bb81c701aa007437480030a7a411c15489af05260bcc01ec8591d6e016401e408580062702030c0270f461ddc03f81c70006021406a89c1000601fc0e380270f461ddc04280d5008a27b4300800300fe071c01387a30eee021406a801d0f5a1c443d5876f0dd201844cd82a903e246ac40889e505320a5c1a7834508a2216426d808d05ee27a433187b1063e006412f818b034501864cd80270f461ba40304085804e1e8c03f81c70716000c4f887b913c101fe00180c080c3411c4d7404385e60a740488217240d00d6000801c800700740008002800f2c5426d8217023602c421c8b71078216bc20c40038006007429e8607006a08340018039008a001c01387a30eae1d0c374801d0a7a181c2c193930a660ee41e38047098227c44fc80d7039e027a01ac5610b05008e27284d7078e0214222895a8007001c01387a3000603fc8d581cf038e1ba48248d83008a1eb4388801d0be60aac2ec8293004629f43b885410116023a011cd83008a025c00e4003803a000c03f80611b06001c01387a30dd214f402181f1067e3f1404980350552177c06d8047008a009c3d08f890f461d5c3748179041e4e7c2cf832f004500d61798217006a18e2049c09300fe092411e81310146046c1e08f168147011402380270f423e243d187570dd205e4107939f0552167c2ef832f0b21010e00e80031b06011400381cf00860924098820d12de028c05f4043800601fc030804301b713247758bdd1045010e00e8d83008a010c05fc097008d010e6c1820d017d000e02180610a7a1324001814081af27c415485df0526126c89f81491d6e082a05fc007039e25bc051cd83008a18542f980270f46001c3b88541039e1e847c48757003a14f40458431035616dc4b940439b06011400380270f46007429e83f7223a0cfc1b2835502b620dc0f880a305e625bc04589690356259c30f80430419028e01387a3000e0fdc19f81f1003a44741b28355106e056c6c18045026208344b7808b838e1eb438887a30e861ba429e914912d206ac153808b0a86259a047c9c30a8628d2030cd83011e0114003801d00c2242425480a300e60bdc17e8859016f02fc47c40a3a34a27c2030c007004e1e8c00e86072356071c0308217053a169475b84db08720b1404a8b1505e6135c9048f8702b9018601387a30dd241244da934f136100de01387ad0e22416c9148036800f00740038ba5012d001e013801d008e)) (q (ReplayFast.packedGroup 6 0x240c18096801b01dc0028037000a008c03e80050afe004400785710116003414a803500ba012c04c803b016214140828101002e2dec018401789a610c430286190c3a1b9c7e58f890f02021c1c686350a52149c0a580170375014601182ed009500de2968036807714b430f84d308623a947f083b9067e4bbc2aa403780fe00ea005c05910b10026054808307dd00160088055006200bc00c8613000a03440464005802200040078035053a00c4013804b005e006400282f70582079c14281cb0bf201542969133001601fc269800d0172166c02285710406022c0f988a50d8618147988008800b184c2fc80550abe499c564807b0ba6166c0478709011a011401a8f89033600dc04184cf082900060288005000210d41ba80d903b501460028051000a0dc4000801f0f2a3c3a028c371249d001600280510b0210d400084cb010201940a880cc80cb17ac14e8471172204da028c00509960004037808d002200c40e880810c2a12cc496874b0109001677180650a0e001402840bb961e1b9a002c0bb1f46463c1da800480cb0304000843500ca00c2060c011000210d400585231dc603fc018808d0b3244a2032c055002200bc0398064817f051c00640bd820604ca030c52500c205d2047c599011d02162fa81808077020c0548b07010a00ec0168d5e8173184c3d9875508b6477c30283b92726022a023c0a90106011a01cc3b3007102d61c1803881670e1401c40b1884600e2053c3a3007102961d0803881470e9401c40a1874e00e2033c0670071027e1d6803880d701ac01c409d88fe00e204dc3af0071026623b8038812f123c27c4091891e057a023c4af008d0216258804681070f1c02340818986011a03fc43d008d01c618a877480cb152404640618c3e44a202ac06500c201fc02a8071086a44942598533022a029c078939480ff01fc038806500c246e421a8d1f224a0204887846d0e020f2c299811501ee1b6a03fc06500c246e41b583c3010101c6032806100e22474040407180ca360c134806080cb01c40308ed500fd0186041806500c208341b58fc4810701840328091011a018410680650c3e008c0258011039e2d0c46e407d805e0062034c3490071014e8238022805f014c0778313005e16b43fc807d03860bd40a184b31816127c02380690b022c240b340698c2a022c04680850a4a2c2c2cc803080a743e4208402f96ae15e42d9864b0f5e4f2487c85710aee47d4046802f081201a47fb80470c2a00e414082f70192200c03780851f660d24029402f9fee020c13880c9005e0a3c00d8571225602f4065402f9fee020c1389007005e4e5416c812308d6109a017c5790aee050c7fb808304e200e480392230ae207740429393272a031c605802f08d605941708122810716cc1ed40598002020c04b8455011a0c34049809900b2085c9ca808b012e1154179824d050246ec041820d05ee014c046820d028a003204bc30d0106085c02c80770132023404980968133184c00c4097811a4e540458525038e06ba029cf9900a5020e04b821705e615fc8958099044a0c2c041811a8133025c10b829d05e615fc0489209024a0bba04bc09700ee023204bc0390122011c10b8059272a022c2928097001a001c0e385470efa1d249658034800f0bcc1128006812f0d2c0064059812e01640c18518812f05ec04b809920d2016617980590ca6018c0078a891d0e05fa04cc09702f6417c166817b20d2025e04b817b01322d5c18883168133025c0bd81a101c615aa04bc0970ca605ec14686530212172a04bc653013603e2049c5970089023e007808c8007000c069408d8006283a01fc003007d022e0018a12810b000c511408180062d9203fc003151d01ce00185e080e3000c1e9406f800608fa034c00316fd0196001929080c3000c93a405d800620d202ac0031075014e0018b2e8097000c4bc4045800627aa01ac003141100c600189908053000c538402780062732011c003137500660018a168023000c4d3400d800627da005c29d0199000e006800b0032000c01380010f461ba401180c100a6071c157801122a1008e00580010006008c8a880270f461d0c00080450036000c04b8131008e091c88c89f2804700a401387a30dd2002c00d8011001644ac00c800301fe008c82482ab052620bc4db4019800600344d1401180220502006c0770017000c00589a3001600640408039038a493c296800d067e030c077810d0f461d0c01a8ae9170a00c201ac00b003244cc0e2924f06ba14b40e08837001e0034077810d134214b40ac8047019a10bc2034019801625f4005800f134214b400688a701de006401a829d1352466403940358afe002c077800d001e04343d08f89134226a497783c7008e00342968607273e167c9ab906f21062bf41ac91828033002c077800f24d626a46028c5c8017002c00c80350096072c02a800322a201bc15740558016012c0e58035008a00640068011021a1e8c374891f055d012e00c8003131900d600c81dd0182360c014c607001a160a00cc035001600640e5852d01de003c01480270f461ba415481790bbe05640238407041500d60058019039614b400685f3004e0a743d187ad0f4a1ba438882a90bb2177c077800f006a030445388eb041a027408e82c1008e0bdc56489ed080e2caa01ac00f01de) (q (ReplayFast.packedGroup 6 0x14fc0aa802102d6039c3dd8a20800f00cc65f84e3099218ec2df9137033246cc8c180ca800b001c002801b1391001e0018001000e002c00d800522a204440cf8a0513e6255423d8dc6800f000400d802f0012001c00291511422003c01189b705fa02ec824400b803600144834007800a006c4c6800100060082002c001000a001c0048013039e003430989e10b2e2eb4005816f02e5004e000800512dd0036000800512de000400289c3000e003c3028009039e3f740098033000226c4001890101f2018c05489f1001a1a940088026802700140018012800f0014003400b8002083400a4007805e007a002c009001600bc00191e10002003c3028613000600240058103000a073c29e88fb003a3f7444080b711fe0044003400b80120014008852500da19ea002c009000623cc0818017000a187c008806d23621df43a4800b0bbe115a00bc01101390016004800311e600bc4bd80110206003c302852500da02743ee87470e821dec3c28f890a8e156c2ae81d3016a48f40028636801701b422b800b247900264b28017001200bc4d440098002004400c8997000623dc03580090056298c57280291d3100ae0048011000623dc035899700da25f46ac80299d1e0102004c019134a265c00482f705fa21644ca4009800200443028525001e265c85a87c70f06156c059855d03d2017c3e587110e5200ac00188f700d6184c004804f063e0a1c0c6818902c600a44ce402b801e18144cb802b05fa03d2015c033096603e44ca401f800227e200ec00100422fa2009c0010042261a007c5570b3e000c018800f0022006c0ee802b003a004c01a801f007900d60ee809b006900762cf855700620044007802b00360774001809d003a00dc09a809f0142372c76c80010ed100de018800f0022006c04e801d0b3e155c01581dd006600f435f85ca803b00dc00e803e806f00040d3400f802200c400185570b3e003c00d801303ba00dc76f802b96120a7401540378aae167c2ac8eb9003f432c0a8858e801f00c400d81dd0072003c0358cdb003e296c0e581cd1565007e2cf806b0aae0a7400f802b0085003e2cf80310aae011414e802b001e34842ac804719cd00ae01980dd0b96488c1cc400f80ce0114018801b000616842d18605006e00ac01d80490ab2029470d8f09024e003c6ea404983ba3b7c7868e3f0e2a474409581e5063e053c632403780b6167c00f8031003607742d085a30aae012476f8715060203f435e91d1006e3c32024c5570b3e028c0ce8047803e00da022c0390062006c3098a19144e28e40308103000228d201cc031003607742ab8631058e2c2402282fd0e2a3b7c66d80a500d600e450d8a29017a28f2022c5571612167c019802b0d5a172a021cd210ab200dc673403f800228aa01bc15103e500c601880110aae167c2c6837d1c2615cc0f9858f0c6211c401b8e77232900f6666855919a9002e30f844d089607bc15540038006002a01dc2b50015008601d80210442044400d8011007a25bc04e81dd1912373a01ec22100360774008803b004204440358c89192d00ee008890111e623dc010801b03960abc376877b120e01b46ac4021819e0064758801b004203b4142822122a206dc74c877f0e221b244a0402181da00bc00d84a922a2184c0b68c810042149448083011636093c44086d2807300044e1403796da4ce2016c37d0f860fba015c02d0056026c0538d0c805b34447b080a11ed900ae68980a31ec5007e016802b003e1e9c10e858e806b3b9c0508edc801f00043b4854d001d000e16180028067193c001403180220542014c09d00da00e2013c09d009227c2012c4c907de0df40b3402380060a742be865100c6216407c8eb709be0c2c7438a6e800f010c7438006803b0004056401b8afa000a00cc5770005005e17d800280231604001400f822a4baa006c9c300ea2402005d109000500262cb800880070004001400980d22cc2002c2990349000e0138003002200c40178019000a0142001c02f001601cc00880550006008c03c801880070024001859b0061000e00180448013000c03b80930119000e0178019001e004414a8009058e0034046861f0036005c04593952726081c1dc808300060b3c26986f90df61d6c3e591f90929006e00782fd004d005e30280110012003c163800d011a166400b801b1fbe1f143e586e90dea1c440298ed1004e0c7497981c9039e441a00dc149099e011c2698034802f18140078011052a002416886fb0f9600d41c6803d1fbd002600782c700120224072801d04320132007c00d011a166400780050051003e00580228013003404685990062003400d912b0dd60024090800f0b2608540c9400f803615e4045802f001e15cc10a80170366094c12683eb0259005e2b9859f053e004400580250582071c17b80530dce3e2485a8018801f003400d8009024244ac2bc86eb03e600cc04a836506b20edc00785890b8a18e2007c01b001a0254057800b0242020c04883c1077204c401f912b0022163c2e582071006423c038805701fe419c007818505ee1744011400f899e11ac066829305561b9c3aa80be801317a400d81310af200bc238846f0722003c04a836507e20d640048585012e172c0c180aa801f17a4238839108de14ec2f5801b225604c42bc802f03221e9c35082110582) (ReplayFast.packedGroup 2 0x22006c00180010016001c0048005003227d445784f513d23ac4075400b800a002a003c005000e002e00c8a0c800f006400380030002083400289f500da00247588111033e4ddc0b58dc7013a23ca003c0330002001400c89f500da002426485bf197e00944a5817309c612dc01680071d62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30800 : (runProg 6 (evenMask 217) (s30800,get4 s30800 0) p30800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h68 h75 h78 h84 h90 h91 h96 h104 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30800 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4068 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z982,(R (R Z5034 u14 14) u78 78),Z982,Z982⟩,⟨(R u7 Z1987 7),(R Z6154 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3019 57),(R Z7176 u75 75),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4276 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,Z5252,Z1182,Z1182⟩,⟨Z2258,(R Z6713 u68 68),Z2258,Z2258⟩,⟨Z3384,(R (R Z7388 u104 104) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z450,(R (R Z4741 u14 14) u78 78),Z450,Z450⟩,⟨Z1563,Z5522,Z1563,Z1563⟩,⟨Z2459,(R (R Z6834 u68 68) u104 104),Z2459,Z2459⟩,⟨Z3610,(R Z7596 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4924 u14 14) u78 78) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1766,Z5737,Z1766,Z1766⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6983,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3784,(R (R Z7845 u104 104) u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4091 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,(R Z5068 u84 84),Z1076,Z1076⟩,⟨Z2041,(R Z6278 u108 108),Z2041,Z2041⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7232 u75 75),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4416,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5301,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2325,(R Z6742 u68 68),Z2325,Z2325⟩,⟨Z3439,(R (R Z7448 u28 28) u104 104),Z3439,Z3439⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4776,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5591 u96 96),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2506 u104 104) u108 108),(R (R Z6865 u68 68) u108 108),(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,⟨Z3645,(R Z7649 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R (R Z4945 u14 14) u78 78) u90 90),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1822,Z5788,Z1822,Z1822⟩,⟨Z2842,(R Z7037 u75 75),Z2842,Z2842⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4120 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,(R Z5133 u84 84),Z1108,Z1108⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6410 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3258 u123 123) u125 125),(R (R Z7278 u75 75) u104 104),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z4511,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R Z5351 u90 90) u96 96),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨(R u126 Z2377 126),(R Z6773 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3505,Z7506,Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z594 u68 68) u75 75) u108 108),(R Z4828 u96 96),(R (R (R Z594 u68 68) u75 75) u108 108),(R (R (R Z594 u68 68) u75 75) u108 108)⟩,⟨Z1713,Z5656,Z1713,Z1713⟩,⟨Z2579,Z6892,Z2579,Z2579⟩,⟨Z3707,(R Z7718 u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4980 u14 14) u78 78) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1900 117),(R (R Z5962 u68 68) u75 75),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2865 117),(R Z7072 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5197 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2183 u108 108),(R (R Z6554 u28 28) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3328,(R Z7333 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z344 7),Z4627,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1484,(R Z5375 u90 90),Z1484,Z1484⟩,⟨Z2430,(R Z6811 u68 68),Z2430,Z2430⟩,⟨Z3546,(R Z7552 u104 104),Z3546,Z3546⟩⟩,⟨⟨Z651,Z4887,Z651,Z651⟩,⟨Z1749,Z5691,Z1749,Z1749⟩,⟨(R u116 Z2642 116),Z6926,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3753,(R Z7777 u104 104),Z3753,Z3753⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5002 u14 14) u78 78),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1940,(R Z6034 u75 75),Z1940,Z1940⟩,⟨(R u57 Z2948 57),(R Z7124 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4073 u14 14) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1044,(R (R Z5040 u14 14) u78 78),Z1044,Z1044⟩,⟨(R u7 Z1996 7),(R Z6182 u75 75),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7195 u75 75),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4293 u90 90),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1205 u56 56),Z5261,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2262,(R Z6724 u68 68),Z2262,Z2262⟩,⟨Z3390,Z7405,Z3390,Z3390⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4746 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u91 Z1590 91),Z5527,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2472,(R (R (R Z6843 u28 28) u68 68) u104 104),Z2472,Z2472⟩,⟨Z3614,(R Z7608 u108 108),Z3614,Z3614⟩⟩,⟨⟨Z764,(R (R Z4929 u14 14) u78 78),Z764,Z764⟩,⟨Z1788,Z5746,Z1788,Z1788⟩,⟨(R u117 Z2761 117),(R Z6993 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4096 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1086,(R (R (R Z5075 u84 84) u90 90) u96 96),Z1086,Z1086⟩,⟨(R Z2054 u56 56),Z6322,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3205 126),(R Z7239 u75 75),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4428 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5328 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2339,(R (R Z6751 u68 68) u75 75),Z2339,Z2339⟩,⟨Z3446,(R Z7463 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z550,(R Z4785 u90 90),Z550,Z550⟩,⟨(R u1 Z1672 1),(R Z5598 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),(R Z6873 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3654,(R Z7674 u108 108),Z3654,Z3654⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,Z5822,Z1829,Z1829⟩,⟨(R Z2850 u56 56),(R Z7044 u75 75),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4135 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1116,(R Z5151 u84 84),Z1116,Z1116⟩,⟨Z2140,(R Z6434 u108 108),Z2140,Z2140⟩,⟨(R u126 Z3291 126),(R (R (R Z7283 u75 75) u104 104) u108 108),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4562,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1459,(R Z5356 u90 90),Z1459,Z1459⟩,⟨(R u126 Z2388 126),(R Z6787 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3515,Z7513,Z3515,Z3515⟩⟩,⟨⟨Z599,Z4843,Z599,Z599⟩,⟨Z1724,Z5664,Z1724,Z1724⟩,⟨Z2585,(R Z6896 u104 104),Z2585,Z2585⟩,⟨Z3713,(R (R Z7723 u104 104) u108 108),Z3713,Z3713⟩⟩,⟨⟨Z873,(R (R (R Z4985 u14 14) u78 78) u96 96),Z873,Z873⟩,⟨(R u117 Z1911 117),(R Z5978 u68 68),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z7085 u28 28),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,Z3885⟩⟩,⟨⟨⟨Z160,Z4199,Z160,Z160⟩,⟨(R u7 Z1148 7),(R Z5206 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2188 u108 108),(R Z6586 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3351,(R Z7349 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4674,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R Z1495 u125 125),(R Z5381 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2435,(R Z6818 u68 68),Z2435,Z2435⟩,⟨Z3564,(R Z7568 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z4908 u14 14) u78 78) u84 84) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1753,Z5700,Z1753,Z1753⟩,⟨(R u116 Z2649 116),Z6947,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3758,Z7784,Z3758,Z3758⟩⟩,⟨⟨Z924,(R (R Z5007 u14 14) u78 78),Z924,Z924⟩,⟨Z1957,(R Z6062 u28 28),Z1957,Z1957⟩,⟨(R u121 Z2961 121),(R (R Z7133 u28 28) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4050 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4077 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1051,(R (R Z5046 u14 14) u78 78),Z1051,Z1051⟩,⟨(R u71 Z2019 71),(R Z6198 u75 75),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7207 u75 75),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨Z286,(R Z4311 u90 90),Z286,Z286⟩,⟨(R (R Z1229 u84 84) u96 96),Z5271,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2308,(R (R Z6731 u68 68) u75 75),Z2308,Z2308⟩,⟨Z3422,Z7417,Z3422,Z3422⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4752 u84 84) u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1595,Z5540,Z1595,Z1595⟩,⟨(R Z2480 u64 64),(R (R Z6851 u68 68) u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3619,(R Z7619 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4935 u14 14) u78 78),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u107 Z1796 107),Z5767,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7004 u104 104),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4103 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1098 u30 30),(R (R Z5087 u84 84) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2089 57),(R Z6362 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3211,(R (R Z7251 u28 28) u75 75),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z319 71),Z4474,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1368 91),(R Z5333 u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2346 u125 125),(R (R Z6757 u68 68) u75 75),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3472,(R Z7475 u108 108),Z3472,Z3472⟩⟩,⟨⟨Z557,(R Z4792 u90 90),Z557,Z557⟩,⟨(R u65 Z1695 65),(R Z5610 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),(R Z6884 u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3665,Z7699,Z3665,Z3665⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4969 u14 14) u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1839 u52 52),Z5842,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7055,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4147 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1126 u118 118),(R Z5171 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2151,Z6509,Z2151,Z2151⟩,⟨(R u126 Z3302 126),Z7301,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4570,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1470 u30 30),(R Z5362 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2403,(R (R Z6796 u28 28) u68 68),Z2403,Z2403⟩,⟨Z3522,(R Z7525 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R Z623 u14 14),Z4852,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1734,Z5670,Z1734,Z1734⟩,⟨Z2596,(R Z6903 u75 75),Z2596,Z2596⟩,⟨Z3729,(R (R Z7743 u28 28) u104 104),Z3729,Z3729⟩⟩,⟨⟨Z882,(R (R Z4991 u14 14) u78 78),Z882,Z882⟩,⟨Z1925,(R Z5994 u68 68),Z1925,Z1925⟩,⟨(R u57 Z2940 57),(R Z7097 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z3975 u14 14) u78 78)⟩⟩,⟨⟨⟨Z164,Z4223,Z164,Z164⟩,⟨(R u71 Z1163 71),Z5233,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R Z6614 u108 108),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,⟨Z3357,Z7364,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z398 1),Z4706,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1499 u125 125),(R Z5396 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2440 107),(R (R Z6824 u68 68) u104 104),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3570,Z7582,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,Z5712,Z1758,Z1758⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6955 u108 108),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3763,(R Z7799 u108 108),Z3763,Z3763⟩⟩,⟨⟨(R Z942 u27 27),(R (R Z5014 u14 14) u78 78),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6098,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2965,(R Z7148 u108 108),Z2965,Z2965⟩,(R (R Z4055 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4082 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u117 Z1062 117),(R Z5059 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2024 u104 104),(R Z6230 u75 75),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u62 Z3181 62),(R Z7221 u75 75),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z295 u78 78),Z4391,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u57 Z1245 57),Z5292,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2319,(R Z6735 u68 68),Z2319,Z2319⟩,⟨Z3428,Z7437,Z3428,Z3428⟩⟩,⟨⟨(R Z514 u27 27),(R Z4766 u84 84),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1614,Z5561,Z1614,Z1614⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6858 u68 68) u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3635,(R Z7638 u104 104),Z3635,Z3635⟩⟩,⟨⟨Z802,(R (R (R Z4940 u14 14) u78 78) u90 90),Z802,Z802⟩,⟨Z1814,Z5774,Z1814,Z1814⟩,⟨(R u62 Z2790 62),(R Z7018 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4115 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1103,(R Z5109 u84 84),Z1103,Z1103⟩,⟨(R u121 Z2117 121),(R Z6382 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3234 u64 64),(R Z7266 u75 75),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4487,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5342 u90 90) u96 96),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u62 Z2356 62),(R (R Z6761 u68 68) u75 75),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3498,(R Z7497 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z569 u28 28),(R Z4798 u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u65 Z1703 65),(R Z5636 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6888,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3690,(R Z7708 u108 108),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4974 u14 14) u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,Z5856,Z1871,Z1871⟩,⟨(R u120 Z2860 120),Z7062,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3876⟩⟩,⟨⟨⟨Z88,(R Z4162 u84 84),Z88,Z88⟩,⟨(R u7 Z1132 7),(R Z5182 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2161,(R Z6518 u108 108),Z2161,Z2161⟩,⟨Z3321,Z7323,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z340 7),Z4587,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1475,(R Z5368 u90 90),Z1475,Z1475⟩,⟨(R Z2423 u43 43),(R (R Z6801 u68 68) u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3530,Z7539,Z3530,Z3530⟩⟩,⟨⟨(R Z646 u78 78),Z4866,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1741,Z5685,Z1741,Z1741⟩,⟨Z2632,(R (R Z6912 u75 75) u104 104),Z2632,Z2632⟩,⟨Z3737,(R (R (R Z7759 u28 28) u104 104) u108 108),Z3737,Z3737⟩⟩,⟨⟨Z909,(R (R Z4996 u14 14) u78 78),Z909,Z909⟩,⟨Z1931,(R (R Z6010 u68 68) u104 104),Z1931,Z1931⟩,⟨(R u57 Z2944 57),Z7112,(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4002⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4251,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5246 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,(R Z6653 u104 104),Z2254,Z2254⟩,⟨Z3375,(R Z7383 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4737 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1555,(R Z5406 u90 90),Z1555,Z1555⟩,⟨Z2451,(R Z6830 u68 68),Z2451,Z2451⟩,⟨Z3595,(R Z7591 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4919 u14 14) u78 78) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1762,Z5730,Z1762,Z1762⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6966 u104 104),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3778,(R Z7818 u104 104),Z3778,Z3778⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5020 u14 14) u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,Z6126,Z1977,Z1977⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7159 u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R (R Z4060 u14 14) u78 78) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4070 u14 14) u78 78) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5035 u14 14) u78 78),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1990 7),(R Z6170 u75 75),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),(R Z7182 u75 75),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4283 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1187,Z5256,Z1187,Z1187⟩,⟨Z2259,(R Z6717 u68 68),Z2259,Z2259⟩,⟨Z3385,(R Z7394 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z456,(R (R Z4743 u14 14) u78 78),Z456,Z456⟩,⟨Z1569,Z5524,Z1569,Z1569⟩,⟨Z2463,(R (R Z6835 u68 68) u108 108),Z2463,Z2463⟩,⟨Z3611,Z7599,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4925 u14 14) u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1768,Z5738,Z1768,Z1768⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6986,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4093 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1077,(R Z5071 u84 84),Z1077,Z1077⟩,⟨Z2048,Z6294,Z2048,Z2048⟩,⟨(R u126 Z3200 126),(R (R Z7233 u75 75) u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4419,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1279 121),Z5302,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2326,(R (R Z6743 u68 68) u104 104),Z2326,Z2326⟩,⟨Z3441,(R (R Z7449 u28 28) u108 108),Z3441,Z3441⟩⟩,⟨⟨Z546,Z4777,Z546,Z546⟩,⟨Z1659,(R Z5592 u96 96),Z1659,Z1659⟩,⟨Z2507,(R (R Z6869 u68 68) u104 104),Z2507,Z2507⟩,⟨Z3647,Z7654,Z3647,Z3647⟩⟩,⟨⟨(R Z809 u96 96),(R (R (R Z4946 u14 14) u78 78) u90 90),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1823,Z5817,Z1823,Z1823⟩,⟨Z2843,(R Z7038 u75 75),Z2843,Z2843⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4126 u84 84) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1110,(R Z5138 u84 84),Z1110,Z1110⟩,⟨(R u121 Z2126 121),Z6418,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3259 u123 123) u125 125),(R (R Z7279 u75 75) u108 108),(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4523,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1430 91),(R Z5352 u90 90),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u126 Z2380 126),(R (R Z6774 u68 68) u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3508,(R Z7507 u104 104),Z3508,Z3508⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),Z4838,(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨Z1714,Z5657,Z1714,Z1714⟩,⟨(R Z2581 u52 52),Z6893,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3708,(R Z7719 u108 108),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4981 u14 14) u78 78) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1902,(R Z5966 u68 68),Z1902,Z1902⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7075,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4186 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5198 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2185 u108 108),(R Z6566 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3333,Z7337,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z362 71),Z4651,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1485,(R Z5376 u90 90),Z1485,Z1485⟩,⟨(R u107 Z2432 107),(R Z6812 u68 68),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3547,(R Z7553 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z705,(R (R (R Z4904 u14 14) u78 78) u84 84),Z705,Z705⟩,⟨Z1750,Z5692,Z1750,Z1750⟩,⟨(R u116 Z2643 116),(R Z6928 u108 108),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3754,(R Z7778 u108 108),Z3754,Z3754⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5004 u14 14) u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1945,Z6042,Z1945,Z1945⟩,⟨(R u121 Z2951 121),(R Z7130 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4074 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1046 u53 53),(R (R Z5041 u14 14) u78 78),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1997 7),(R Z6186 u75 75),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7196 u75 75),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4294 u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1207 u56 56),Z5266,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2264 u43 43),(R Z6725 u68 68),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3412,(R Z7407 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z470,(R (R Z4749 u14 14) u78 78),Z470,Z470⟩,⟨(R u91 Z1591 91),Z5530,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2475 u64 64),(R (R (R Z6844 u28 28) u68 68) u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3615,(R Z7613 u104 104),Z3615,Z3615⟩⟩,⟨⟨Z768,(R (R Z4930 u14 14) u78 78),Z768,Z768⟩,⟨(R Z1790 u43 43),Z5752,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u117 Z2764 117),(R Z6995 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4097 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,(R (R Z5078 u84 84) u90 90),Z1088,Z1088⟩,⟨(R Z2055 u56 56),(R Z6330 u104 104),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3206 126),(R Z7242 u75 75),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4430 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5329 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2342 u125 125),(R (R Z6752 u68 68) u75 75),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3469,(R Z7469 u104 104),Z3469,Z3469⟩⟩,⟨⟨Z551,(R Z4787 u90 90),Z551,Z551⟩,⟨(R u65 Z1689 65),(R Z5601 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),(R (R (R Z6874 u68 68) u104 104) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3656,(R (R Z7678 u104 104) u108 108),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4966 u14 14) u78 78) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,Z5827,Z1831,Z1831⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7047 u75 75),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4138 u84 84) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1119,(R Z5155 u84 84),Z1119,Z1119⟩,⟨Z2141,(R Z6478 u108 108),Z2141,Z2141⟩,⟨(R u126 (R u120 Z3292 120) 126),(R (R Z7287 u75 75) u108 108),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4566,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1461,(R Z5357 u90 90),Z1461,Z1461⟩,⟨(R u126 Z2391 126),(R (R Z6789 u68 68) u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3517,Z7516,Z3517,Z3517⟩⟩,⟨⟨Z615,Z4844,Z615,Z615⟩,⟨Z1726,Z5665,Z1726,Z1726⟩,⟨(R Z2586 u52 52),(R Z6897 u108 108),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3715,(R Z7735 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z875,(R (R (R Z4986 u14 14) u78 78) u96 96),Z875,Z875⟩,⟨(R u117 Z1914 117),(R Z5982 u68 68),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z7088,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,Z3886⟩⟩,⟨⟨⟨Z161,Z4207,Z161,Z161⟩,⟨(R u7 Z1149 7),(R Z5207 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2226 107),Z6602,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3352,(R Z7356 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z387,Z4690,Z387,Z387⟩,⟨(R Z1496 u125 125),(R Z5390 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2437,(R Z6820 u68 68),Z2437,Z2437⟩,⟨Z3566,Z7572,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4909 u14 14) u78 78) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1755,Z5701,Z1755,Z1755⟩,⟨Z2655,Z6950,Z2655,Z2655⟩,⟨Z3759,Z7786,Z3759,Z3759⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z5010 u14 14) u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1959,Z6074,Z1959,Z1959⟩,⟨(R u121 Z2962 121),(R Z7134 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4051 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4079 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1053 117),(R (R Z5049 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2021 71),(R Z6202 u75 75),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7209 u75 75),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z289,Z4379,Z289,Z289⟩,⟨Z1235,Z5272,Z1235,Z1235⟩,⟨Z2310,(R Z6732 u68 68),Z2310,Z2310⟩,⟨Z3424,(R Z7418 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R Z490 u90 90),(R Z4756 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u91 Z1597 91),Z5544,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2484,(R (R Z6852 u68 68) u108 108),Z2484,Z2484⟩,⟨Z3620,Z7622,Z3620,Z3620⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4936 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u107 Z1799 107),Z5768,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7005 u108 108),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4104 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1100 u30 30),(R Z5103 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2102 57),Z6370,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3231,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z320 71),Z4475,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1369 91),(R Z5334 u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2348,(R (R Z6758 u68 68) u75 75),Z2348,Z2348⟩,⟨Z3475,Z7478,Z3475,Z3475⟩⟩,⟨⟨Z559,(R Z4793 u90 90),Z559,Z559⟩,⟨(R u65 Z1698 65),(R Z5611 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6885,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3672,(R Z7701 u108 108),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4971 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1844 u52 52),Z5846,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u120 Z2856 120),Z7057,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4151 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1127 u118 118),(R Z5172 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2157,Z6510,Z2157,Z2157⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7314,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4572,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1471 u30 30),(R Z5363 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2404,(R Z6798 u68 68),Z2404,Z2404⟩,⟨Z3524,(R (R Z7527 u28 28) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z625,Z4861,Z625,Z625⟩,⟨Z1735,Z5671,Z1735,Z1735⟩,⟨(R u116 Z2602 116),(R Z6906 u75 75),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3732,(R (R Z7749 u28 28) u104 104),Z3732,Z3732⟩⟩,⟨⟨Z884,(R (R Z4992 u14 14) u78 78),Z884,Z884⟩,⟨Z1927,(R Z5998 u68 68),Z1927,Z1927⟩,⟨(R u57 Z2941 57),Z7101,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z3976 u14 14) u78 78)⟩⟩,⟨⟨⟨Z166,Z4227,Z166,Z166⟩,⟨(R u71 Z1165 71),(R Z5237 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),Z6626,(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,⟨Z3359,(R Z7365 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4733 u14 14) u78 78) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1535 126),(R Z5397 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2441,(R (R Z6825 u68 68) u108 108),Z2441,Z2441⟩,⟨Z3589,(R Z7588 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1759,Z5715,Z1759,Z1759⟩,⟨(R u116 Z2694 116),Z6958,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3764,(R Z7803 u104 104),Z3764,Z3764⟩⟩,⟨⟨(R Z943 u27 27),(R (R Z5015 u14 14) u78 78),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6102 u75 75),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7153 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R (R Z4057 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4083 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1064 117),(R (R Z5060 u84 84) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2031,Z6238,Z2031,Z2031⟩,⟨(R u62 Z3182 62),(R (R Z7223 u75 75) u108 108),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z297 u78 78),Z4399,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u57 Z1253 57),Z5293,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2320,(R (R Z6738 u28 28) u68 68),Z2320,Z2320⟩,⟨Z3430,Z7438,Z3430,Z3430⟩⟩,⟨⟨(R Z515 u43 43),(R Z4768 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1627 u28 28) u30 30),Z5579,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R Z2503 u108 108),(R (R Z6859 u68 68) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3641,(R Z7639 u108 108),Z3641,Z3641⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z4941 u14 14) u78 78) u90 90),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1818,Z5777,Z1818,Z1818⟩,⟨(R u62 Z2792 62),(R Z7022 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4116 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1104,(R (R Z5117 u84 84) u96 96),Z1104,Z1104⟩,⟨(R u121 Z2119 121),(R Z6386 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3235 u64 64),(R (R Z7267 u75 75) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4488,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R Z5344 u90 90) u96 96),(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R u91 (R Z1390 u75 75) 91) u123 123)⟩,⟨(R u62 Z2360 62),(R Z6767 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3500,Z7501,Z3500,Z3500⟩⟩,⟨⟨(R Z571 u28 28),Z4814,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u65 Z1704 65),(R Z5645 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6889,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3691,Z7712,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4977 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,Z5923,Z1893,Z1893⟩,⟨(R u117 Z2862 117),(R Z7063 u104 104),(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4166 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5194 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2162,(R Z6538 u28 28),Z2162,Z2162⟩,⟨Z3322,Z7326,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z341 7),Z4588,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1476,(R Z5371 u90 90),Z1476,Z1476⟩,⟨(R Z2426 u43 43),(R (R Z6802 u68 68) u108 108),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3531,(R Z7541 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R Z647 u78 78),Z4867,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1743,Z5686,Z1743,Z1743⟩,⟨(R Z2634 u52 52),(R (R Z6913 u75 75) u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3739,(R (R Z7763 u28 28) u108 108),Z3739,Z3739⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4997 u14 14) u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1934,(R (R Z6014 u68 68) u108 108),Z1934,Z1934⟩,⟨(R u57 Z2945 57),(R Z7114 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4259 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),Z5247,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2255,(R Z6658 u108 108),Z2255,Z2255⟩,⟨Z3378,(R Z7384 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4738 u14 14) u78 78) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1556,(R Z5407 u90 90),Z1556,Z1556⟩,⟨Z2454,(R Z6831 u68 68),Z2454,Z2454⟩,⟨Z3596,(R (R Z7592 u28 28) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1763,Z5731,Z1763,Z1763⟩,⟨(R u116 Z2700 116),Z6976,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3780,(R (R Z7823 u104 104) u108 108),Z3780,Z3780⟩⟩,⟨⟨Z971,(R (R Z5029 u14 14) u78 78),Z971,Z971⟩,⟨(R u7 Z1981 7),(R Z6130 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7163 u104 104) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4065 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4071 u14 14) u78 78) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5036 u14 14) u78 78),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),(R Z6174 u75 75),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),(R (R Z7184 u75 75) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4284 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1193,Z5257,Z1193,Z1193⟩,⟨Z2260,(R Z6720 u68 68),Z2260,Z2260⟩,⟨Z3386,(R Z7401 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z460,(R (R Z4744 u14 14) u78 78),Z460,Z460⟩,⟨(R Z1574 u27 27),Z5525,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2467,(R (R Z6841 u28 28) u68 68),Z2467,Z2467⟩,⟨Z3612,(R Z7601 u108 108),Z3612,Z3612⟩⟩,⟨⟨(R Z754 u75 75),(R (R Z4926 u14 14) u78 78),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1771,Z5741,Z1771,Z1771⟩,⟨(R u117 Z2757 117),(R Z6987 u104 104),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4094 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1079,(R Z5072 u84 84),Z1079,Z1079⟩,⟨Z2052,(R Z6310 u28 28),Z2052,Z2052⟩,⟨(R u126 Z3202 126),(R (R Z7234 u75 75) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4420,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1280 121),Z5306,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2332,(R (R Z6744 u68 68) u108 108),Z2332,Z2332⟩,⟨Z3443,Z7455,Z3443,Z3443⟩⟩,⟨⟨Z547,Z4778,Z547,Z547⟩,⟨(R u1 Z1663 1),(R Z5596 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),(R (R Z6870 u68 68) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,Z7661,Z3649,Z3649⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4947 u14 14) u78 78) u90 90),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1825,Z5818,Z1825,Z1825⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7040 u75 75),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4127 u84 84) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1113,(R Z5146 u84 84),Z1113,Z1113⟩,⟨(R u121 Z2128 121),Z6426,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3260 u123 123) u125 125),(R Z7280 u75 75),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4531,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5353 u90 90),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u126 Z2382 126),(R (R Z6775 u68 68) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3509,(R Z7508 u108 108),Z3509,Z3509⟩⟩,⟨⟨(R (R (R Z596 u68 68) u75 75) u108 108),Z4839,(R (R (R Z596 u68 68) u75 75) u108 108),(R (R (R Z596 u68 68) u75 75) u108 108)⟩,⟨Z1720,Z5658,Z1720,Z1720⟩,⟨(R Z2582 u52 52),Z6894,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3710,Z7720,Z3710,Z3710⟩⟩,⟨⟨Z859,(R (R (R Z4983 u14 14) u78 78) u96 96),Z859,Z859⟩,⟨(R u117 Z1903 117),(R Z5970 u68 68),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7076,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4187 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5200 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2186 u108 108),Z6577,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3337,Z7344,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z363 71),Z4656,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1487,(R Z5377 u90 90),Z1487,Z1487⟩,⟨(R u107 Z2433 107),(R (R Z6813 u68 68) u104 104),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3550,Z7556,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1751,Z5693,Z1751,Z1751⟩,⟨(R u116 Z2645 116),(R Z6936 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3756,(R Z7782 u104 104),Z3756,Z3756⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5005 u14 14) u78 78),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1949,Z6046,Z1949,Z1949⟩,⟨(R u121 Z2952 121),(R Z7131 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4075 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1047 u53 53),(R (R Z5042 u14 14) u78 78),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u71 Z2016 71),(R Z6190 u75 75),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7198 u75 75) u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z270,(R Z4306 u90 90),Z270,Z270⟩,⟨(R u120 Z1212 120),Z5267,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2267 u43 43),(R (R Z6726 u68 68) u104 104),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3413,(R Z7413 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z481,(R (R Z4750 u14 14) u78 78),Z481,Z481⟩,⟨(R u91 Z1592 91),Z5532,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2477 u64 64),(R Z6849 u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3616,(R Z7614 u108 108),Z3616,Z3616⟩⟩,⟨⟨Z777,(R (R Z4931 u14 14) u78 78),Z777,Z777⟩,⟨(R Z1791 u43 43),Z5762,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z6996 u28 28) u104 104),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4099 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1089,(R (R Z5081 u84 84) u90 90),Z1089,Z1089⟩,⟨(R Z2056 u56 56),Z6350,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 Z3209 126),(R (R Z7243 u75 75) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4469,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1312 u28 28),(R Z5330 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2344 u125 125),(R (R Z6753 u68 68) u75 75),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3470,(R Z7470 u108 108),Z3470,Z3470⟩⟩,⟨⟨Z553,(R Z4789 u90 90),Z553,Z553⟩,⟨(R u65 Z1692 65),(R Z5603 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6878 u68 68) u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3661,(R Z7691 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4967 u14 14) u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1833,Z5831,Z1833,Z1833⟩,⟨(R u120 (R u117 Z2853 117) 120),(R (R Z7048 u75 75) u104 104),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4142 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1124 u118 118),(R Z5156 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2143,Z6490,Z2143,Z2143⟩,⟨(R u126 Z3293 126),(R (R Z7289 u75 75) u108 108),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z334,Z4567,Z334,Z334⟩,⟨Z1464,(R Z5358 u90 90),Z1464,Z1464⟩,⟨(R Z2396 u78 78),(R Z6793 u68 68),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3519,(R Z7517 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R Z620 u14 14),Z4847,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1729,Z5666,Z1729,Z1729⟩,⟨(R u116 Z2589 116),Z6898,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3725,(R (R Z7737 u28 28) u108 108),Z3725,Z3725⟩⟩,⟨⟨Z877,(R (R (R Z4989 u14 14) u78 78) u96 96),Z877,Z877⟩,⟨Z1919,(R Z5986 u68 68),Z1919,Z1919⟩,⟨(R u57 Z2938 57),Z7089,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨Z162,Z4211,Z162,Z162⟩,⟨(R u71 Z1158 71),Z5227,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6606,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3353,(R (R Z7358 u28 28) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z389 1),Z4691,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1497 u125 125),(R Z5391 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 Z2438 107),(R Z6822 u68 68),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3568,(R Z7574 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,Z5707,Z1756,Z1756⟩,⟨Z2658,Z6953,Z2658,Z2658⟩,⟨Z3760,(R (R Z7787 u104 104) u108 108),Z3760,Z3760⟩⟩,⟨⟨Z940,(R (R Z5011 u14 14) u78 78),Z940,Z940⟩,⟨Z1968,(R Z6082 u104 104),Z1968,Z1968⟩,⟨(R u121 Z2963 121),Z7139,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4052 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4080 u14 14) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1056 117),(R (R Z5050 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2022 71),(R (R Z6214 u75 75) u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7211 u75 75) u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z292,Z4383,Z292,Z292⟩,⟨(R u57 Z1242 57),Z5275,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2316,(R Z6733 u68 68),Z2316,Z2316⟩,⟨Z3425,(R Z7419 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4758 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u91 Z1598 91),Z5545,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2490,(R Z6856 u68 68),Z2490,Z2490⟩,⟨Z3632,(R (R Z7623 u104 104) u108 108),Z3632,Z3632⟩⟩,⟨⟨Z783,(R (R (R Z4938 u14 14) u78 78) u90 90),Z783,Z783⟩,⟨(R u107 Z1805 107),Z5772,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7010,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3830⟩⟩,⟨⟨⟨Z35,(R (R Z4113 u14 14) u78 78),Z35,Z35⟩,⟨(R Z1101 u30 30),(R Z5105 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6374,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z3232 u64 64),(R Z7259 u75 75),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4476,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1372 91),(R (R Z5340 u90 90) u96 96),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u62 Z2351 62),(R (R (R Z6759 u68 68) u75 75) u104 104),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3489,(R Z7491 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z561,(R Z4794 u90 90),Z561,Z561⟩,⟨(R u65 Z1700 65),(R Z5615 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z6886,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3677,Z7706,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4972 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1847 116),Z5852,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 Z2858 120),Z7059,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4152 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1128 u118 118),(R Z5176 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2159,Z6511,Z2159,Z2159⟩,⟨Z3318,Z7320,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z338 7),Z4582,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1472 u30 30),(R Z5365 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2409,(R Z6799 u68 68),Z2409,Z2409⟩,⟨Z3525,Z7533,Z3525,Z3525⟩⟩,⟨⟨Z641,Z4862,Z641,Z641⟩,⟨Z1739,Z5680,Z1739,Z1739⟩,⟨(R Z2611 u118 118),(R Z6909 u75 75),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3733,(R (R Z7754 u28 28) u104 104),Z3733,Z3733⟩⟩,⟨⟨Z887,(R (R Z4994 u14 14) u78 78),Z887,Z887⟩,⟨Z1928,(R Z6002 u68 68),Z1928,Z1928⟩,⟨(R u57 Z2942 57),(R Z7103 u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z3978 u84 84)⟩⟩,⟨⟨⟨Z194,Z4231,Z194,Z194⟩,⟨(R u71 Z1167 71),(R Z5240 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),(R Z6634 u104 104),(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,⟨Z3372,(R Z7366 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4734 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5401 u90 90),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u107 Z2444 107),(R Z6826 u68 68),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3591,(R Z7589 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1760,Z5716,Z1760,Z1760⟩,⟨(R u116 Z2695 116),(R Z6961 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3775,(R Z7804 u108 108),Z3775,Z3775⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z5016 u14 14) u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1975 u118 118),Z6114,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7154 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R (R Z4058 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4084 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1067 117),(R Z5063 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2032,Z6258,Z2032,Z2032⟩,⟨(R u62 Z3188 62),(R Z7227 u75 75),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R Z298 u78 78),Z4402,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5296,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2321,(R Z6739 u68 68),Z2321,Z2321⟩,⟨Z3433,(R Z7445 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4772,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5586,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u104 104),(R Z6863 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3642,(R Z7646 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R Z806 u78 78),(R (R (R Z4942 u14 14) u78 78) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1819,Z5778,Z1819,Z1819⟩,⟨(R (R Z2795 u53 53) u56 56),(R Z7023 u108 108),(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4117 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,(R (R Z5121 u84 84) u96 96),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6398,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3246,(R (R Z7273 u75 75) u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u71 Z326 71),Z4492,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R Z5345 u90 90) u96 96),(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R u91 (R Z1391 u75 75) 91) u123 123)⟩,⟨(R u62 Z2362 62),(R Z6770 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3501,Z7503,Z3501,Z3501⟩⟩,⟨⟨(R Z572 u28 28),Z4816,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1706,Z5653,Z1706,Z1706⟩,⟨Z2560,Z6890,Z2560,Z2560⟩,⟨Z3692,(R Z7713 u104 104),Z3692,Z3692⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4978 u14 14) u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1894 u53 53),(R Z5954 u68 68),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2863 117),(R Z7064 u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4170 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5195 u90 90) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2171,(R Z6542 u28 28),Z2171,Z2171⟩,⟨Z3325,(R Z7328 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z342 7),Z4624,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1478,(R Z5372 u90 90),Z1478,Z1478⟩,⟨(R u107 Z2428 107),(R (R Z6808 u28 28) u68 68),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3534,(R Z7547 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R Z649 u78 78),Z4883,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1744,Z5687,Z1744,Z1744⟩,⟨(R Z2635 u52 52),Z6918,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3741,Z7770,Z3741,Z3741⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5000 u14 14) u78 78),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1936,(R Z6026 u68 68),Z1936,Z1936⟩,⟨(R u57 Z2946 57),(R Z7118 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4022⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4260 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),Z5248,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2256,(R (R Z6674 u104 104) u108 108),Z2256,Z2256⟩,⟨Z3380,Z7385,Z3380,Z3380⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4739 u14 14) u78 78),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1557,(R Z5411 u90 90),Z1557,Z1557⟩,⟨Z2455,(R Z6832 u68 68),Z2455,Z2455⟩,⟨Z3608,(R (R Z7593 u28 28) u108 108),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1764,Z5732,Z1764,Z1764⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6977 u104 104),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3782,(R (R Z7833 u104 104) u108 108),Z3782,Z3782⟩⟩,⟨⟨Z973,(R (R Z5030 u14 14) u78 78),Z973,Z973⟩,⟨(R u7 Z1984 7),Z6138,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7167 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4066 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4072 u14 14) u78 78) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R (R Z5037 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z6178 u75 75),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,(R (R Z7192 u28 28) u75 75),Z3071,Z3071⟩⟩,⟨⟨Z247,(R Z4291 u90 90),Z247,Z247⟩,⟨Z1199,Z5258,Z1199,Z1199⟩,⟨Z2261,(R Z6723 u68 68),Z2261,Z2261⟩,⟨Z3388,Z7404,Z3388,Z3388⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4745 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1579 u27 27),Z5526,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2469,(R (R Z6842 u28 28) u68 68),Z2469,Z2469⟩,⟨Z3613,(R Z7607 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z758,(R (R Z4927 u14 14) u78 78),Z758,Z758⟩,⟨(R Z1787 u43 43),Z5742,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u117 Z2758 117),(R Z6988 u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4095 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,(R (R Z5074 u84 84) u90 90),Z1082,Z1082⟩,⟨(R Z2053 u56 56),Z6318,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 Z3203 126),(R Z7235 u75 75),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4422 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1296,(R (R Z5327 u90 90) u96 96),Z1296,Z1296⟩,⟨Z2336,(R (R Z6749 u68 68) u75 75),Z2336,Z2336⟩,⟨Z3445,Z7461,Z3445,Z3445⟩⟩,⟨⟨Z548,Z4783,Z548,Z548⟩,⟨(R u1 Z1666 1),(R Z5597 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2521 57),(R Z6871 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3651,(R Z7673 u104 104),Z3651,Z3651⟩⟩,⟨⟨Z811,(R (R (R Z4950 u14 14) u78 78) u90 90),Z811,Z811⟩,⟨Z1827,Z5821,Z1827,Z1827⟩,⟨(R (R Z2849 u53 53) u56 56),(R (R Z7043 u28 28) u75 75),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4134 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,(R Z5150 u84 84),Z1114,Z1114⟩,⟨Z2136,(R Z6430 u104 104),Z2136,Z2136⟩,⟨(R Z3261 u125 125),(R Z7282 u75 75),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4534,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1447,(R Z5355 u90 90),Z1447,Z1447⟩,⟨(R u126 Z2386 126),(R (R Z6783 u28 28) u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3512,(R Z7512 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R (R (R Z597 u68 68) u75 75) u108 108),Z4842,(R (R (R Z597 u68 68) u75 75) u108 108),(R (R (R Z597 u68 68) u75 75) u108 108)⟩,⟨Z1723,Z5662,Z1723,Z1723⟩,⟨(R Z2584 u52 52),Z6895,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3712,Z7722,Z3712,Z3712⟩⟩,⟨⟨Z864,(R (R (R Z4984 u14 14) u78 78) u96 96),Z864,Z864⟩,⟨(R u117 Z1905 117),(R Z5974 u68 68),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2913 120),(R Z7078 u108 108),(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z3883⟩⟩,⟨⟨⟨Z159,(R Z4191 u90 90),Z159,Z159⟩,⟨(R u7 Z1146 7),(R Z5201 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2187,Z6579,Z2187,Z2187⟩,⟨Z3341,Z7347,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z368 71),Z4666,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1490,(R Z5380 u90 90),Z1490,Z1490⟩,⟨(R u107 Z2434 107),(R (R Z6814 u68 68) u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3563,(R (R Z7557 u104 104) u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4907 u14 14) u78 78) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1752,Z5696,Z1752,Z1752⟩,⟨(R u116 Z2646 116),Z6939,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3757,(R Z7783 u108 108),Z3757,Z3757⟩⟩,⟨⟨Z917,(R (R Z5006 u14 14) u78 78),Z917,Z917⟩,⟨Z1955,Z6050,Z1955,Z1955⟩,⟨(R u121 Z2953 121),(R (R Z7132 u28 28) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4049 u14 14) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4076 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1049 u53 53),(R (R Z5045 u14 14) u78 78),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2018 71),(R (R Z6194 u28 28) u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7204 u75 75),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4310 u90 90),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u120 Z1224 120),Z5270,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2295,(R (R Z6727 u68 68) u108 108),Z2295,Z2295⟩,⟨Z3415,Z7416,Z3415,Z3415⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4751 u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1594,Z5535,Z1594,Z1594⟩,⟨(R Z2479 u64 64),(R Z6850 u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3618,(R Z7618 u104 104),Z3618,Z3618⟩⟩,⟨⟨Z778,(R (R Z4932 u14 14) u78 78),Z778,Z778⟩,⟨(R u107 Z1793 107),Z5766,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7003,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4100 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1097 u30 30),(R (R Z5086 u84 84) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2083,Z6358,Z2083,Z2083⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z7244 u75 75) u108 108),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4472,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5332 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2345 u125 125),(R (R (R Z6754 u28 28) u68 68) u75 75),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3471,(R Z7474 u104 104),Z3471,Z3471⟩⟩,⟨⟨Z555,(R Z4791 u90 90),Z555,Z555⟩,⟨(R u65 Z1694 65),(R Z5606 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),(R (R Z6880 u68 68) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,(R (R Z7693 u28 28) u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4968 u14 14) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1836,Z5838,Z1836,Z1836⟩,⟨(R u120 (R u117 Z2854 117) 120),(R (R Z7049 u75 75) u108 108),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4146 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1125 u118 118),(R Z5165 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2149,Z6502,Z2149,Z2149⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7295,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4568,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1469 u30 30),(R Z5361 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2401,(R Z6795 u68 68),Z2401,Z2401⟩,⟨Z3521,(R Z7518 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R Z621 u14 14),Z4848,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1732,Z5667,Z1732,Z1732⟩,⟨(R u116 Z2590 116),Z6900,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3727,(R Z7742 u28 28),Z3727,Z3727⟩⟩,⟨⟨Z879,(R (R (R Z4990 u14 14) u78 78) u96 96),Z879,Z879⟩,⟨Z1924,(R (R Z5990 u28 28) u68 68),Z1924,Z1924⟩,⟨(R u57 Z2939 57),(R Z7091 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z3974 u14 14) u78 78)⟩⟩,⟨⟨⟨Z163,Z4215,Z163,Z163⟩,⟨(R u71 Z1161 71),Z5229,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R Z6610 u104 104),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,⟨Z3355,Z7362,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z392 1),Z4702,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1498 u125 125),(R Z5392 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u107 Z2439 107),(R Z6823 u68 68),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3569,(R Z7578 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,Z5711,Z1757,Z1757⟩,⟨(R Z2665 u123 123),(R Z6954 u104 104),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3762,(R Z7798 u104 104),Z3762,Z3762⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z5013 u14 14) u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6086 u108 108),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7141 u108 108),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,(R (R Z4053 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4081 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1058 117),(R (R Z5056 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2023 71),(R (R Z6218 u75 75) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7217 u28 28) u75 75),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z294 u78 78),Z4384,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u57 Z1244 57),Z5285,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2318,(R Z6734 u68 68),Z2318,Z2318⟩,⟨Z3427,Z7428,Z3427,Z3427⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4762 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1603 u96 96),Z5560,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6857 u68 68),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3633,Z7637,Z3633,Z3633⟩⟩,⟨⟨Z791,(R (R (R (R Z4939 u14 14) u78 78) u90 90) u96 96),Z791,Z791⟩,⟨(R u107 Z1808 107),Z5773,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u62 Z2789 62),(R Z7017 u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4114 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1102 u30 30),(R Z5107 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2115 121),Z6378,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3233 u64 64),(R (R Z7261 u75 75) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4486,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1378 91),(R (R Z5341 u90 90) u96 96),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u62 Z2354 62),(R (R (R Z6760 u68 68) u75 75) u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3491,Z7495,Z3491,Z3491⟩⟩,⟨⟨Z564,(R Z4797 u90 90),Z564,Z564⟩,⟨(R u65 Z1701 65),(R Z5632 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z6887,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,(R Z7707 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4973 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5855,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u120 Z2859 120),Z7060,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3875⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4159 u84 84),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1129,(R Z5181 u84 84),Z1129,Z1129⟩,⟨Z2160,(R Z6514 u104 104),Z2160,Z2160⟩,⟨Z3319,(R Z7322 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z339 7),Z4586,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1474,(R Z5366 u90 90),Z1474,Z1474⟩,⟨Z2415,(R Z6800 u68 68),Z2415,Z2415⟩,⟨Z3528,(R Z7534 u104 104),Z3528,Z3528⟩⟩,⟨⟨Z644,Z4863,Z644,Z644⟩,⟨Z1740,Z5681,Z1740,Z1740⟩,⟨Z2613,(R Z6911 u75 75),Z2613,Z2613⟩,⟨Z3735,(R (R Z7755 u28 28) u108 108),Z3735,Z3735⟩⟩,⟨⟨Z897,(R (R Z4995 u14 14) u78 78),Z897,Z897⟩,⟨Z1930,(R Z6006 u68 68),Z1930,Z1930⟩,⟨(R u57 Z2943 57),(R Z7108 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z3986 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4234,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5241 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2253,(R Z6638 u108 108),Z2253,Z2253⟩,⟨Z3373,Z7377,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,(R Z5402 u90 90),Z1553,Z1553⟩,⟨(R u107 Z2446 107),(R (R Z6829 u28 28) u68 68),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3593,(R Z7590 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4916 u14 14) u78 78) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1761,Z5726,Z1761,Z1761⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6965,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3776,(R (R Z7808 u104 104) u108 108),Z3776,Z3776⟩⟩,⟨⟨(R u91 Z961 91),(R (R Z5019 u14 14) u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6118,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7158 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R (R Z4059 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4089 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1070,(R Z5066 u84 84),Z1070,Z1070⟩,⟨Z2035,Z6262,Z2035,Z2035⟩,⟨(R u62 Z3191 62),(R Z7229 u75 75),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4414,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5297,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2323,(R Z6741 u68 68),Z2323,Z2323⟩,⟨Z3437,(R Z7447 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4774,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5588 u96 96),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6864 u68 68) u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3644,(R (R Z7648 u28 28) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R (R Z4944 u14 14) u78 78) u90 90),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1820,Z5782,Z1820,Z1820⟩,⟨Z2825,Z7026,Z2825,Z2825⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4119 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1107,(R (R Z5126 u84 84) u96 96),Z1107,Z1107⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6406,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3257,(R (R Z7274 u75 75) u108 108),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z327 71),Z4508,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R Z5346 u90 90) u96 96),(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R u91 (R Z1392 u75 75) 91) u123 123)⟩,⟨(R u62 Z2365 62),(R Z6772 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3503,Z7504,Z3503,Z3503⟩⟩,⟨⟨Z584,(R Z4826 u96 96),Z584,Z584⟩,⟨Z1712,Z5655,Z1712,Z1712⟩,⟨Z2567,(R Z6891 u28 28),Z2567,Z2567⟩,⟨Z3696,(R Z7714 u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4979 u14 14) u78 78) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1899,(R Z5958 u68 68),Z1899,Z1899⟩,⟨(R u117 Z2864 117),Z7068,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5196 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2180,(R (R Z6550 u28 28) u104 104),Z2180,Z2180⟩,⟨Z3326,Z7332,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z343 7),Z4626,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1481,(R Z5374 u90 90),Z1481,Z1481⟩,⟨Z2429,(R Z6810 u68 68),Z2429,Z2429⟩,⟨Z3545,(R Z7548 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R Z650 u78 78),Z4884,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1746,Z5688,Z1746,Z1746⟩,⟨(R Z2637 u52 52),Z6920,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3750,Z7776,Z3750,Z3750⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5001 u14 14) u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1937,Z6030,Z1937,Z1937⟩,⟨(R u57 Z2947 57),Z7122,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4026⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4275 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),Z5251,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2257,(R Z6686 u104 104),Z2257,Z2257⟩,⟨Z3382,Z7387,Z3382,Z3382⟩⟩,⟨⟨Z440,(R (R Z4740 u14 14) u78 78),Z440,Z440⟩,⟨Z1562,Z5521,Z1562,Z1562⟩,⟨Z2458,(R Z6833 u68 68),Z2458,Z2458⟩,⟨Z3609,(R Z7594 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4923 u14 14) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,Z5736,Z1765,Z1765⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6978 u108 108),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3783,(R Z7836 u104 104),Z3783,Z3783⟩⟩,⟨⟨Z976,(R (R Z5031 u14 14) u78 78),Z976,Z976⟩,⟨(R u7 Z1986 7),(R Z6150 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7169 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4067 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30800 ok30800)
