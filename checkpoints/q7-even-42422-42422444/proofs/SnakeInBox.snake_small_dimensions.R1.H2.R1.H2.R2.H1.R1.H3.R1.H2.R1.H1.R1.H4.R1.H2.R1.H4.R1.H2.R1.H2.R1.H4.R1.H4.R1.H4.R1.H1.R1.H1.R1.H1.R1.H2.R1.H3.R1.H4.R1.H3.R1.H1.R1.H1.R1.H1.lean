import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s35007 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457387) (lf 101166210547750) (lf 90117)) (node (lf 88859811120685952419553286) (lf 1026915279751823404) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 50033081294923) (lf 16845438984) (lf 50033081294923) (lf 50033081294923)) (node (lf 13503584176538181550126) (lf 138004682096728) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 900799099506311300) (lf 1116992772475125814) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702695) (lf 918834386655871030) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412361) (lf 1130517865612050452) (lf 53331750412361) (lf 53331750412361)) (node (lf 206716307161176) (lf 936849886690279432) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 936845489248239752) (lf 1144037459110920203) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 9076626847213796245654) (lf 1144040757645852730) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956382669815962) (lf 16846143582) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3514795) (lf 91269397528596) (lf 3514795) (lf 3514795))) (node (node (lf 86871821664394) (lf 981884780365135912) (lf 86871821664394) (lf 86871821664394)) (node (lf 5570601027) (lf 9371927886321861476428) (lf 5570601027) (lf 5570601027)) (node (lf 1603340847750348836) (lf 1130512369932877872) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3359031) (lf 7453376403172240179226) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204359) (lf 3506553) (lf 909828291610361904) (lf 1204359)) (node (lf 1333091880732491784) (lf 918828889097732140) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 981897982089117834) (lf 1130512367248523272) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2105553) (lf 7231790284410349322248) (lf 2105553) (lf 2105553))) (node (node (lf 95117487743109) (lf 12886040640) (lf 95117487743109) (lf 95117487743109)) (node (lf 91880723694654925561987088) (lf 8412724203990356328502) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101206729) (lf 1130512368188047382) (lf 15101206729) (lf 15101206729)) (node (lf 2056381) (lf 936823495189987336) (lf 2056381) (lf 2056381))) (node (node (lf 14161240211) (lf 7527091320773662916632) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909018) (lf 8265123235300205346880) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913153249393756454942) (lf 1130514568150859812) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260687) (lf 6494019607249497178132) (lf 3260687) (lf 3260687))) (node (node (lf 6375596055) (lf 1026926274868150312) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 136354072559706) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577781959) (lf 134703731900490) (lf 16577781959) (lf 16577781959)) (node (lf 3408193) (lf 12752191550) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3506559) (lf 936856486981271620) (lf 4630618117)) (node (lf 59926403964965) (lf 8412724198492798189612) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724033677) (lf 1103473177566429196) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007219) (lf 91268592222216) (lf 2007219) (lf 2007219))) (node (node (lf 385055) (lf 1117004867103031372) (lf 385055) (lf 385055)) (node (lf 483379) (lf 1144019866924613690) (lf 483379) (lf 483379)) (node (lf 14966907031) (lf 138001058578458) (lf 14966907031) (lf 14966907031)) (node (lf 69826438225983) (lf 96766418878476) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256632915856673923078) (lf 9371846792941266337816) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 106115691372719) (lf 8043699260418551283784) (lf 106115691372719) (lf 106115691372719)) (node (lf 17114587343) (lf 1130512369261789222) (lf 17114587343) (lf 17114587343)) (node (lf 3522845) (lf 10067050518) (lf 3522845) (lf 3522845))) (node (node (lf 11208532131) (lf 14630469672) (lf 11208532131) (lf 11208532131)) (node (lf 12027736542807803314182) (lf 139654620758136) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61030211084363) (lf 1130534361105285182) (lf 61030211084363) (lf 61030211084363)) (node (lf 3178833) (lf 7305658340891777351716) (lf 3178833) (lf 3178833)))) (node (node (node (lf 319495) (lf 819749699509993516) (lf 936857580050448454) (lf 319495)) (node (lf 8707655931444491223180) (lf 100062672142390) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989323) (lf 1130525561656688652) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 7674593206973476683784) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695903) (lf 16643981323) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503480342) (lf 15033172026) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232909905995) (lf 16443113520) (lf 52232909905995) (lf 52232909905995)) (node (lf 17249018081) (lf 792710506137124876) (lf 17249018081) (lf 17249018081))) (node (node (lf 84122774184073) (lf 1026904285038542872) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691421881) (lf 9150620998433449492552) (lf 106115691421881) (lf 106115691421881)) (node (lf 140752589652176) (lf 1130511270018580522) (lf 140752589652176) (lf 140752589652176)) (node (lf 3309867) (lf 10335485978) (lf 3309867) (lf 3309867))) (node (node (lf 6778331173) (lf 125351439925288) (lf 6778331173) (lf 6778331173)) (node (lf 48933166964745) (lf 1117015860944126048) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693645) (lf 1130525565549002822) (lf 7315693645) (lf 7315693645)) (node (lf 3490145) (lf 936849888569327652) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 155659) (lf 3309935) (lf 7674728331454972461094) (lf 155659)) (node (lf 127005875364007) (lf 105564659515436) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979607107) (lf 1130494775062216712) (lf 58829979607107) (lf 58829979607107)) (node (lf 17114718415) (lf 6124949611188743929864) (lf 17114718415) (lf 17114718415))) (node (node (lf 106507) (lf 1138746) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 123157516910646) (lf 12819226795) (lf 12819226795)) (node (lf 12396576851988690042896) (lf 16442900502) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1040507) (lf 7305766411889671651336) (lf 1040507) (lf 1040507))) (node (node (lf 5570207763) (lf 136348770959466) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184567) (lf 109964048269376) (lf 136902151184567) (lf 136902151184567)) (node (lf 761947) (lf 1130494776941264932) (lf 761947) (lf 761947)) (node (lf 3211529) (lf 107762072190996) (lf 3211529) (lf 3211529))) (node (node (lf 981871590588432522) (lf 1116992771199516712) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 6644392003) (lf 1026932872340865100) (lf 6644392003) (lf 6644392003)) (node (lf 15369543845) (lf 1130517867491098672) (lf 15369543845) (lf 15369543845)) (node (lf 3522871) (lf 107763145932836) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335435) (lf 3375485) (lf 882802289893998640) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 123156845821996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162635) (lf 1130517864806744072) (lf 59928820162635) (lf 59928820162635)) (node (lf 1007735) (lf 666607517547266056) (lf 1007735) (lf 1007735))) (node (node (lf 774698310208405636) (lf 105562445267008) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11215908654132681310224) (lf 9371972910223507357750) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1728595) (lf 1130517865746268182) (lf 1728595) (lf 1728595)) (node (lf 2105533) (lf 7674512144379207122956) (lf 2105533) (lf 2105533))) (node (node (lf 204821) (lf 10201022488) (lf 204821) (lf 204821)) (node (lf 12886450348) (lf 9150566950839874437184) (lf 12886450348) (lf 12886450348)) (node (lf 140202833862875) (lf 1103503965503078436) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211543) (lf 882806691967041556) (lf 3211543) (lf 3211543))) (node (node (lf 14966579355) (lf 1144019866924613672) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311491) (lf 15033253984) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 16443179096) (lf 135805189808295) (lf 135805189808295)) (node (lf 3547567) (lf 108864402407486) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 10201653272) (lf 936859785516154954) (lf 9463472261)) (node (lf 11068532859376786243596) (lf 1026915280154820652) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8707854109071898132676) (lf 1103478675124649996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023603) (lf 114358336749576) (lf 2023603) (lf 2023603))) (node (node (lf 1187979) (lf 15033171979) (lf 1187979) (lf 1187979)) (node (lf 12282388627) (lf 109958276907066) (lf 12282388627) (lf 12282388627)) (node (lf 135254830104726) (lf 1130512368456482842) (lf 135254830104726) (lf 135254830104726)) (node (lf 14093884496544365527102) (lf 108861046964236) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 100615985504407) (lf 123155503644696) (lf 100615985504407) (lf 100615985504407)) (node (lf 140200686117023) (lf 119860189937736) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690018385) (lf 1130517866820010022) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211559) (lf 6494019608349008805910) (lf 3211559) (lf 3211559))) (node (node (lf 11476983971) (lf 868392) (lf 11476983971) (lf 11476983971)) (node (lf 13490512067) (lf 8486529214475047567450) (lf 13490512067) (lf 13490512067)) (node (lf 59930564976683) (lf 1103496271069052996) (lf 59930564976683) (lf 59930564976683)) (node (lf 3211609) (lf 7674611236765148987428) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1368199) (lf 981879286095626284) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 8043645207327418089526) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 16442884116) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 7231889363602151653384) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140957193) (lf 1008926172627337306) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091751) (lf 16643981370) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961242) (lf 16845881406) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17248821441) (lf 936849886958714892) (lf 17248821441) (lf 17248821441))) (node (node (lf 828746454143238280) (lf 864785690750451752) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 141300197744817) (lf 119860458373196) (lf 141300197744817) (lf 141300197744817)) (node (lf 7181492323) (lf 1130517867088445482) (lf 7181492323) (lf 7181492323)) (node (lf 3522861) (lf 7453223280784909303834) (lf 3522861) (lf 3522861))) (node (node (lf 125905692565637) (lf 1117019159478976552) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852041) (lf 1144039658134257764) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941709) (lf 138002265997386) (lf 1941709) (lf 1941709)) (node (lf 3424613) (lf 882795692824231972) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548883) (lf 3391859) (lf 828759099868315690) (lf 548883)) (node (lf 1035927981531652230) (lf 8486403088396713525292) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291233317385788735498) (lf 1130500272620437512) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1144045712428351662) (lf 7305541231908302716936) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1155211) (lf 125351036928011) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 136351656640566) (lf 16040583343) (lf 16040583343)) (node (lf 14027448525) (lf 1130494776001740822) (lf 14027448525) (lf 14027448525)) (node (lf 2089211) (lf 882780299661443080) (lf 2089211) (lf 2089211))) (node (node (lf 10134659219) (lf 10200875032) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 9150503900445091135552) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305051) (lf 134702523777060) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 9932832788) (lf 3326217) (lf 3326217))) (node (node (lf 156136825372684) (lf 119852807700520) (lf 156136825372684) (lf 156136825372684)) (node (lf 15235326147) (lf 9371981929517390020684) (lf 15235326147) (lf 15235326147)) (node (lf 65427854647335) (lf 1130525564072607792) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473723) (lf 12349390886) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597603) (lf 3473789) (lf 8781541988576371720240) (lf 1597603)) (node (lf 783720904639398026) (lf 136350985551916) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 59928820162573) (lf 1103512759717183496) (lf 59928820162573) (lf 59928820162573)) (node (lf 1007715) (lf 6124994647185017716744) (lf 1007715) (lf 1007715))) (node (node (lf 918828891447050372) (lf 13422878792) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953460911) (lf 1144014369366818870) (lf 12953460911) (lf 12953460911)) (node (lf 1794259) (lf 16845586458) (lf 1794259) (lf 1794259)) (node (lf 1941725) (lf 84671790792716) (lf 1941725) (lf 1941725))) (node (node (lf 10201768082) (lf 8043645190834743672856) (lf 10201768082) (lf 10201768082)) (node (lf 35738356244511) (lf 9150593972437638709312) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321375) (lf 1130496976098770982) (lf 15101321375) (lf 15101321375)) (node (lf 3326231) (lf 882786896731209748) (lf 3326231) (lf 3326231))) (node (node (lf 999903581552459926) (lf 1117002666804314152) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 918844288368394372) (lf 15301689444) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15504023753) (lf 1130511271360757822) (lf 15504023753) (lf 15504023753)) (node (lf 3211591) (lf 111063962566726) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 327691) (lf 936853182003937342) (lf 10000375941)) (node (lf 103915460059277) (lf 1144008871808679980) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854107422429315212) (lf 1130511268005314572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859795) (lf 828752500516749320) (lf 1859795) (lf 1859795))) (node (node (lf 1695889) (lf 15301640203) (lf 1695889) (lf 1695889)) (node (lf 20669939732) (lf 981896874993221690) (lf 20669939732) (lf 20669939732)) (node (lf 66526963769417) (lf 134700509888538) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445881521099733975230) (lf 6125057699778824273932) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12282224791) (lf 136349643374616) (lf 12282224791) (lf 12282224791)) (node (lf 1144019871287656622) (lf 13422641224) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1585320401323098192) (lf 1103512761730449446) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326247) (lf 91269800181786) (lf 3326247) (lf 3326247))) (node (node (lf 15235113123) (lf 1026940568519524392) (lf 15235113123) (lf 15235113123)) (node (lf 15503843527) (lf 1035947768177016922) (lf 15503843527) (lf 15503843527)) (node (lf 109412288176133265261609034) (lf 1130525565414785092) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3473755) (lf 7231916400593078714404) (lf 3473755) (lf 3473755)))) (node (node (node (lf 40134926082057) (lf 100064886734902) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449485359) (lf 9371810780636921724982) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 1103478675661520916) (lf 16040730831) (lf 16040730831)) (node (lf 17114783975) (lf 828759097586614280) (lf 17114783975) (lf 17114783975))) (node (node (lf 5435957257) (lf 1117012563684425818) (lf 5435957257) (lf 5435957257)) (node (lf 135802102669463) (lf 1035947767908483130) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733439131) (lf 16845946950) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227907) (lf 7453376395475658784780) (lf 3227907) (lf 3227907))) (node (node (lf 101165338640520) (lf 1008900880973791272) (lf 101165338640520) (lf 101165338640520)) (node (lf 9445602264933595545776) (lf 13691076684) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007363) (lf 1103512761998884906) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 7231889373497756303386) (lf 3309873) (lf 3309873))) (node (node (lf 125355399856260) (lf 7527091331768779194412) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455614601) (lf 134703328747588) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906480301) (lf 134704133767248) (lf 15906480301) (lf 15906480301)) (node (lf 3359079) (lf 828755801064947750) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 7305793452179133595690) (lf 1138821)) (node (lf 26940786663433) (lf 112161729380396) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043708269824413548682) (lf 1130507969201946632) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958065) (lf 6124985639985762959368) (lf 1958065) (lf 1958065))) (node (node (lf 1155085) (lf 7114014731) (lf 1155085) (lf 1155085)) (node (lf 35737416605737) (lf 8486484158687564480566) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027432137) (lf 134702523662358) (lf 14027432137) (lf 14027432137)) (node (lf 208915397443676) (lf 7674737322161552801800) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10403111059) (lf 1116976278524985368) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115739) (lf 126456722931776) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 1103489671851704356) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 738671708655091732) (lf 3326221) (lf 3326221))) (node (node (lf 2080595991) (lf 136347495383080) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 123159932829786) (lf 14161633475) (lf 14161633475)) (node (lf 15504007367) (lf 138001461477438) (lf 15504007367) (lf 15504007367)) (node (lf 3244351) (lf 107763951239216) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 936853188446388286) (lf 1409359877)) (node (lf 1417261) (lf 8486484153190006341676) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 16442818572) (lf 121509793849541) (lf 121509793849541)) (node (lf 13651140118577370775602) (lf 6051225685288554807304) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 647185) (lf 13690830859) (lf 647185) (lf 647185)) (node (lf 12953460881) (lf 981890277923356730) (lf 12953460881) (lf 12953460881)) (node (lf 14967005383) (lf 1103475377529241626) (lf 14967005383) (lf 14967005383)) (node (lf 2089087) (lf 8781343810401557757964) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 7527172385566955733016) (lf 1237015) (lf 1237015)) (node (lf 69823216672799) (lf 1116998268758081600) (lf 69823216672799) (lf 69823216672799)) (node (lf 17114587355) (lf 1103486373450989606) (lf 17114587355) (lf 17114587355)) (node (lf 3375389) (lf 6272586621870053474326) (lf 3375389) (lf 3375389))) (node (node (lf 2886000675) (lf 1008918473160097832) (lf 2886000675) (lf 2886000675)) (node (lf 1026932878649892996) (lf 136354877866086) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1876169) (lf 1130517868430622782) (lf 1876169) (lf 1876169)) (node (lf 3342663) (lf 130855172161606) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221666949) (lf 7113867275) (lf 936856480538820676) (lf 13221666949)) (node (lf 103915460010125) (lf 12214288438) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 1130514566540247052) (lf 5436465223) (lf 5436465223)) (node (lf 2040053) (lf 738665111585325064) (lf 2040053) (lf 2040053))) (node (node (lf 1302663) (lf 868363) (lf 1302663) (lf 1302663)) (node (lf 11437260579116744491030) (lf 112157300195386) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1549304248956297240) (lf 16845668388) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 2105599) (lf 738667310608580620) (lf 2105599) (lf 2105599))) (node (node (lf 48929945346069) (lf 981868288764755992) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581121) (lf 9150566955237920948296) (lf 1581121) (lf 1581121)) (node (lf 123709958095056) (lf 134702523826218) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162411) (lf 107762474844186) (lf 3162411) (lf 3162411))) (node (node (lf 6778298403) (lf 1144034160575987752) (lf 6778298403) (lf 6778298403)) (node (lf 48933166964805) (lf 9372063002007264231514) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 1103496271203270726) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 792723700276658212) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605869320014209030) (lf 12214951990) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 4228243495) (lf 8043699250522946633782) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 882786899080019988) (lf 14966972615) (lf 14966972615)) (node (lf 2023607) (lf 855785093397463048) (lf 2023607) (lf 2023607))) (node (node (lf 14026940557) (lf 1035951068658057312) (lf 14026940557) (lf 14026940557)) (node (lf 135802505322647) (lf 125351439925306) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224371956933029675210) (lf 16846028880) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3318163) (lf 6124994653782087483412) (lf 3318163) (lf 3318163))) (node (node (lf 6107127827) (lf 1116987273641295912) (lf 6107127827) (lf 6107127827)) (node (lf 1153027620096901296) (lf 8412697194487219961932) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1603340847750594628) (lf 1103486374122078256) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3424565) (lf 7305703371390492999706) (lf 3424565) (lf 3424565))) (node (node (lf 56628540137507) (lf 819749697295401004) (lf 56628540137507) (lf 56628540137507)) (node (lf 13490495625) (lf 1130484879457419272) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324303) (lf 1130534362313244752) (lf 69826438324303) (lf 69826438324303)) (node (lf 3539303) (lf 7305703377987562766374) (lf 3539303) (lf 3539303)))))) (node (node (node (node (node (lf 155653) (lf 3539307) (lf 1071957877524906022) (lf 155653)) (node (lf 88859811120685952352403462) (lf 94565114003500) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50032947060803) (lf 1103472077786349576) (lf 50032947060803) (lf 50032947060803)) (node (lf 17114718439) (lf 1130534363252768862) (lf 17114718439) (lf 17114718439))) (node (node (lf 900803497552822404) (lf 1144014370239397942) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819243183) (lf 9150503894947532996662) (lf 12819243183) (lf 12819243183)) (node (lf 53331750395977) (lf 134700107235348) (lf 53331750395977) (lf 53331750395977)) (node (lf 25233924184) (lf 101164197281800) (lf 25233924184) (lf 25233924184))) (node (node (lf 1204243) (lf 125351439925259) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 136347495776314) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 16443621486) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 93468420816916) (lf 3547567) (lf 3547567))) (node (node (lf 981871590588432522) (lf 1026920777309929512) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033746499) (lf 8412724216084984234060) (lf 5033746499) (lf 5033746499)) (node (lf 15369789637) (lf 1103492971191943216) (lf 15369789637) (lf 15369789637)) (node (lf 3408183) (lf 91270471270436) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335431) (lf 3539321) (lf 1071957878195994672) (lf 1335431)) (node (lf 1400875) (lf 9150503889449974857772) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1103492968507588616) (lf 1679437) (lf 1679437)) (node (lf 2105521) (lf 7305577260705321746440) (lf 2105521) (lf 2105521))) (node (node (lf 112709673787525) (lf 981890281211904064) (lf 112709673787525) (lf 112709673787525)) (node (lf 11215908654132681343016) (lf 9150593966940080570422) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14027399313) (lf 1103492969447112726) (lf 14027399313) (lf 14027399313)) (node (lf 2105589) (lf 81373255860236) (lf 2105589) (lf 2105589))) (node (node (lf 7748434236364146507923) (lf 100065759117336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532957843482) (lf 8412697187890150195264) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 105785658228184424664121374) (lf 1103496268921569316) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293455) (lf 765693306419363860) (lf 3293455) (lf 3293455))) (node (node (lf 6375858207) (lf 1035933474257109032) (lf 6375858207) (lf 6375858207)) (node (lf 55530236715013) (lf 139652607492186) (lf 55530236715013) (lf 55530236715013)) (node (lf 15503777959) (lf 138002266783818) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 13289062470) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483200005) (lf 3539327) (lf 107764488273988) (lf 2483200005)) (node (lf 26941055082509) (lf 1008900881645305900) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 1130494775330652172) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056439) (lf 96766150443016) (lf 2056439) (lf 2056439))) (node (node (lf 647199) (lf 14630469643) (lf 647199) (lf 647199)) (node (lf 417811) (lf 13422362682) (lf 417811) (lf 417811)) (node (lf 16577519767) (lf 1130507970409906202) (lf 16577519767) (lf 16577519767)) (node (lf 14093884496544902529118) (lf 12349177868) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10256632915856606773254) (lf 112160387203096) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691372703) (lf 918844282260521032) (lf 106115691372703) (lf 106115691372703)) (node (lf 17114587295) (lf 1103492970520854566) (lf 17114587295) (lf 17114587295)) (node (lf 3195173) (lf 6272631657866327261206) (lf 3195173) (lf 3195173))) (node (node (lf 11476967587) (lf 15033172008) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106405347334) (lf 8412724223781565628506) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61030211084331) (lf 1103490773510832196) (lf 61030211084331) (lf 61030211084331)) (node (lf 3244369) (lf 747687704002871332) (lf 3244369) (lf 3244369)))) (node (node (node (lf 581639) (lf 864785695783780396) (lf 8191291226307494019142) (lf 581639)) (node (lf 8707709976289488486540) (lf 1116992771199549494) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731147) (lf 1103512759985618956) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 747672310840082440) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695919) (lf 16644137080) (lf 1695919) (lf 1695919)) (node (lf 105015777091763) (lf 15301640250) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909840411) (lf 16845766704) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018049) (lf 882806691430170636) (lf 17249018049) (lf 17249018049))) (node (node (lf 101715094462613) (lf 1143997876692402200) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115691421873) (lf 9371981927318366765128) (lf 106115691421873) (lf 106115691421873)) (node (lf 1859683) (lf 1130512369530224682) (lf 1859683) (lf 1859683)) (node (lf 3326251) (lf 130852219371546) (lf 3326251) (lf 3326251))) (node (node (lf 6778363941) (lf 1117018059967332392) (lf 6778363941) (lf 6778363941)) (node (lf 48933703852101) (lf 1144037459111002208) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693613) (lf 1130534361642156102) (lf 7315693613) (lf 7315693613)) (node (lf 3514795) (lf 101166076330020) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3342703) (lf 882796792335859750) (lf 286731)) (node (lf 819750800901554310) (lf 8412580083304722071596) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99739700883462732043010058) (lf 1103475376321282056) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114718383) (lf 6272523563778688778248) (lf 17114718383) (lf 17114718383))) (node (node (lf 221195) (lf 119855827861562) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 125356540198966) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502292496) (lf 16845553686) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1007723) (lf 855758701897170952) (lf 1007723) (lf 1007723))) (node (node (lf 1812127763) (lf 139646433312779) (lf 1812127763) (lf 1812127763)) (node (lf 136901614297241) (lf 9150485886046581620800) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510321741) (lf 1103475378200330276) (lf 6510321741) (lf 6510321741)) (node (lf 3227913) (lf 108861583835156) (lf 3227913) (lf 3227913))) (node (node (lf 1812111373) (lf 1144014369366392872) (lf 1812111373) (lf 1812111373)) (node (lf 13356277955) (lf 9150611993433217990732) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 134701986283568) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359035) (lf 108862657576996) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3391869) (lf 7453376415266868084784) (lf 1597579)) (node (lf 90068884532267570048622602) (lf 125355869110316) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388921869) (lf 134699301928968) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 8781316786604770230280) (lf 974947) (lf 974947))) (node (node (lf 918813498284261508) (lf 1116998270033264704) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11215908654132547092496) (lf 1035927976967716918) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 6107586627) (lf 134700241453078) (lf 6107586627) (lf 6107586627)) (node (lf 2007277) (lf 6051207673089068548108) (lf 2007277) (lf 2007277))) (node (node (lf 172037) (lf 83569997725720) (lf 172037) (lf 172037)) (node (lf 1564735) (lf 9371927879724791709760) (lf 1564735) (lf 1564735)) (node (lf 123710025195679) (lf 1130525563267301412) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227927) (lf 7305793440084505690132) (lf 3227927) (lf 3227927))) (node (node (lf 12819095703) (lf 918844280247222312) (lf 12819095703) (lf 12819095703)) (node (lf 125907840344261) (lf 136354475212896) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 16845832280) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195205) (lf 12751405118) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 10200743947) (lf 7305793463174249873470) (lf 10000343173)) (node (lf 97318390292645) (lf 9150611975841031946284) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 134702523580428) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056419) (lf 9127526408) (lf 2056419) (lf 2056419))) (node (node (lf 1187975) (lf 15033524320) (lf 1187975) (lf 1187975)) (node (lf 100067571941522) (lf 1117002666804314170) (lf 100067571941522) (lf 100067571941522)) (node (lf 135254024700054) (lf 1103492969715548186) (lf 135254024700054) (lf 135254024700054)) (node (lf 140203773386943) (lf 111060070252556) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10671562903) (lf 125354526933016) (lf 10671562903) (lf 10671562903)) (node (lf 140200551833775) (lf 123158724870216) (lf 140200551833775) (lf 140200551833775)) (node (lf 12986944728738600517712) (lf 134701315194918) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227943) (lf 7453250300183650320406) (lf 3227943) (lf 3227943))) (node (node (lf 12013854883) (lf 16643981352) (lf 12013854883) (lf 12013854883)) (node (lf 13893181639) (lf 1026940568922259546) (lf 13893181639) (lf 13893181639)) (node (lf 61030076801099) (lf 1130517868833275972) (lf 61030076801099) (lf 61030076801099)) (node (lf 3359067) (lf 765702102512386084) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1630343) (lf 94567328989228) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 8412580088802280210486) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 16845537300) (lf 14027448523) (lf 14027448523)) (node (lf 17114800375) (lf 7305676339897124077576) (lf 17114800375) (lf 17114800375))) (node (node (lf 3288473613) (lf 1035947770123173978) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091735) (lf 17046683706) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357895706) (lf 16443277380) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162371) (lf 101164465717260) (lf 3162371) (lf 3162371))) (node (node (lf 84122707067016) (lf 918828887084204072) (lf 84122707067016) (lf 84122707067016)) (node (lf 106115557171377) (lf 123158993305676) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 134701583630378) (lf 15504023779) (lf 15504023779)) (node (lf 3178801) (lf 6272640667264605274138) (lf 3178801) (lf 3178801))) (node (node (lf 94569074278532) (lf 136347495776296) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455614661) (lf 9372063007504822370404) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941677) (lf 1130525565817438282) (lf 1941677) (lf 1941677)) (node (lf 3457381) (lf 7674737337554715590692) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548899) (lf 3424627) (lf 7305703380186586021930) (lf 548899)) (node (lf 8486322024707295297670) (lf 900814490588217388) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455107) (lf 134702523547656) (lf 113813212455107) (lf 113813212455107)) (node (lf 1958125) (lf 630578720528236552) (lf 1958125) (lf 1958125))) (node (node (lf 1269899) (lf 126453166161978) (lf 1269899) (lf 1269899)) (node (lf 8781505959783715651750) (lf 139650191573046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448521) (lf 1130496975025029142) (lf 14027448521) (lf 14027448521)) (node (lf 2056411) (lf 8191237149027105013768) (lf 2056411) (lf 2056411))) (node (node (lf 10403094675) (lf 981868287690604568) (lf 10403094675) (lf 10403094675)) (node (lf 1116998273120780440) (lf 119859653066816) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14832853197) (lf 138001058660388) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 6125057704176870785044) (lf 3178765) (lf 3178765))) (node (node (lf 1279072873453092876) (lf 125351036928040) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 13624729795) (lf 1117004865827848268) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219142) (lf 1103512762401538096) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3506491) (lf 108862791794726) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 936845485422542896) (lf 7158066364012550996100)) (node (lf 95669055742090) (lf 139649520484396) (lf 95669055742090) (lf 95669055742090)) (node (lf 100344827939109294114947140) (lf 1130534357481406472) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007667) (lf 6493929528659879837704) (lf 1007667) (lf 1007667))) (node (node (lf 139275) (lf 13422911560) (lf 139275) (lf 139275)) (node (lf 106114751766673) (lf 9372062982216054931510) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728707) (lf 1103472078994309146) (lf 1728707) (lf 1728707)) (node (lf 1941693) (lf 6051225687487578062860) (lf 1941693) (lf 1941693))) (node (node (lf 83572884127876) (lf 8412580072309605793816) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823350956091) (lf 1026926275271098432) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202833862863) (lf 1103478676869480486) (lf 140202833862863) (lf 140202833862863)) (node (lf 3408153) (lf 7674737328758622568468) (lf 3408153) (lf 3408153))) (node (node (lf 1335331) (lf 1144024264971190312) (lf 1335331) (lf 1335331)) (node (lf 8412634141899923931268) (lf 136354743648356) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2040039) (lf 1130512370872401982) (lf 2040039) (lf 2040039)) (node (lf 3227975) (lf 114362497499206) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 1138728) (lf 7674737355146901635140) (lf 11074117765)) (node (lf 97318390243469) (lf 9372062976718496792620) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 1103490769752735756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859763) (lf 7231862342004387381256) (lf 1859763) (lf 1859763))) (node (node (lf 1302667) (lf 15301959780) (lf 1302667) (lf 1302667)) (node (lf 20669825044) (lf 1008918473160097850) (lf 20669825044) (lf 20669825044)) (node (lf 53332287234073) (lf 1130525562596212762) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445881521099197104318) (lf 828752500785184780) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6715326495144419672198) (lf 139648178307096) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1144019871287656606) (lf 136352864600136) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123710025212113) (lf 1130534359494672422) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408169) (lf 93468823470106) (lf 3408169) (lf 3408169))) (node (node (lf 8338730055520019054755) (lf 1035947767908483112) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 9371981937213971415130) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133265261609002) (lf 1103512763743715396) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3490139) (lf 7305703376888051138596) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79790579942186610048679940) (lf 864791193341919286) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154468903) (lf 109963377180726) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 134702523645972) (lf 13893198023) (lf 13893198023)) (node (lf 2089207) (lf 7231916385199915925512) (lf 2089207) (lf 2089207))) (node (node (lf 5436219409) (lf 1144034161180262490) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841239) (lf 119853881704506) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510733373595) (lf 16443326538) (lf 121510733373595) (lf 121510733373595)) (node (lf 3252619) (lf 891789697939456012) (lf 3252619) (lf 3252619))) (node (node (lf 101165338624136) (lf 1026915279751708712) (lf 101165338624136) (lf 101165338624136)) (node (lf 1153027620231151800) (lf 136353133035596) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15504007331) (lf 1130534359763107882) (lf 15504007331) (lf 15504007331)) (node (lf 3326257) (lf 7305676349792728727578) (lf 3326257) (lf 3326257))) (node (node (lf 125355869642884) (lf 100067101294636) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490512009) (lf 1103458883646619656) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 138002668650576) (lf 1957999) (lf 1957999)) (node (lf 3408231) (lf 7453250308979743342630) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 882798991359115306) (lf 1204357)) (node (lf 26940786647049) (lf 8043699245025388494892) (lf 26940786647049) (lf 26940786647049)) (node (lf 927853687049044106) (lf 1103489669972656136) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040730801) (lf 6272559592575707807752) (lf 16040730801) (lf 16040730801))) (node (node (lf 24740152582149) (lf 136348770959418) (lf 24740152582149) (lf 24740152582149)) (node (lf 26941055115281) (lf 981884781439172662) (lf 26941055115281) (lf 26941055115281)) (node (lf 15101206733) (lf 138001058545686) (lf 15101206733) (lf 15101206733)) (node (lf 2105595) (lf 891787498916200456) (lf 2105595) (lf 2105595))) (node (node (lf 12013723795) (lf 94568200896536) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 12885770304) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701915) (lf 1103490771363348516) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162383) (lf 6494001592850987663380) (lf 3162383) (lf 3162383))) (node (node (lf 4228112411) (lf 139646432919592) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 125358956118106) (lf 15235375299) (lf 15235375299)) (node (lf 15504007335) (lf 134703329247300) (lf 15504007335) (lf 15504007335)) (node (lf 3277119) (lf 108863462883376) (lf 3277119) (lf 3277119)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 104465953390654) (lf 2483101701)) (node (lf 26941055131685) (lf 981879283881033772) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 16845471756) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023669) (lf 6125012661583527231496) (lf 2023669) (lf 2023669))) (node (node (lf 253963) (lf 981896878281670732) (lf 253963) (lf 253963)) (node (lf 864788446912544912) (lf 1026926274868150330) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967005335) (lf 1130496975293464602) (lf 14967005335) (lf 14967005335)) (node (lf 69826975227999) (lf 90169349013516) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 84022336846697872777953286) (lf 109961363914776) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96111964126363120197550110) (lf 1144019866924957760) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14967070879) (lf 1130507971215212582) (lf 14967070879) (lf 14967070879)) (node (lf 3391773) (lf 7453178242589612261398) (lf 3391773) (lf 3391773))) (node (node (lf 3422871587) (lf 1026932871938015272) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 139653412798566) (lf 1630279) (lf 1630279)) (node (lf 16711983305) (lf 134702925807678) (lf 16711983305) (lf 16711983305)) (node (lf 3195211) (lf 13556711498) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221798021) (lf 9329000488) (lf 7674755370644922777670) (lf 13221798021)) (node (lf 130303739076749) (lf 981884780365168694) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 1103496267310956556) (lf 6376005711) (lf 6376005711)) (node (lf 2007269) (lf 828753600028393480) (lf 2007269) (lf 2007269))) (node (node (lf 1433735) (lf 1138794) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578662) (lf 1117004865827602490) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 16443031590) (lf 1794139) (lf 1794139)) (node (lf 17249067233) (lf 828755799320117260) (lf 17249067233) (lf 17249067233))) (node (node (lf 48929945346057) (lf 9150566928849641881624) (lf 48929945346057) (lf 48929945346057)) (node (lf 175926223028272) (lf 9371927884122838220872) (lf 175926223028272) (lf 175926223028272)) (node (lf 140752589668572) (lf 138001058709546) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195179) (lf 108861986488346) (lf 3195179) (lf 3195179))) (node (node (lf 3020234789) (lf 1026943867054456872) (lf 3020234789) (lf 3020234789)) (node (lf 40136939708425) (lf 8486529217773582450784) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742821) (lf 1130517868967493702) (lf 7315742821) (lf 7315742821)) (node (lf 3342687) (lf 855785095276511268) (lf 3342687) (lf 3342687)))) (node (node (node (lf 110511187435657) (lf 981884783653765174) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449468967) (lf 8265060179407863906358) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 1130511268542185492) (lf 16040714439) (lf 16040714439)) (node (lf 2039929) (lf 882806691161735176) (lf 2039929) (lf 2039929))) (node (node (lf 11879456905) (lf 123152416636939) (lf 11879456905) (lf 11879456905)) (node (lf 7010591510958326464662) (lf 1144039658134208570) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 2007128) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326211) (lf 675621313871790100) (lf 3326211) (lf 3326211))) (node (node (lf 6107389979) (lf 1144008871808172072) (lf 6107389979) (lf 6107389979)) (node (lf 1597507) (lf 8486484170782192386124) (lf 1597507) (lf 1597507)) (node (lf 1603340847750594596) (lf 1130507971886301232) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3473717) (lf 7453277323980437848090) (lf 3473717) (lf 3473717))) (node (node (lf 56628540203047) (lf 900814488306401324) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399305) (lf 1130485978969063432) (lf 14027399305) (lf 14027399305)) (node (lf 69826438291535) (lf 134705073340504) (lf 69826438291535) (lf 69826438291535)) (node (lf 3359083) (lf 792724799788285990) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 286725) (lf 3211631) (lf 855775194571587622) (lf 286725)) (node (lf 100617059360931) (lf 1116987273641410604) (lf 100617059360931) (lf 100617059360931)) (node (lf 58829979623499) (lf 1130493675550572552) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911055) (lf 76974940848136) (lf 16040911055) (lf 16040911055))) (node (node (lf 900803498022609030) (lf 1105978) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16040468655) (lf 9371864823832450269238) (lf 16040468655) (lf 16040468655)) (node (lf 53331750363153) (lf 1130534358286712852) (lf 53331750363153) (lf 53331750363153)) (node (lf 1153058410315284664) (lf 1071957875511640072) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1543675923) (lf 1144039658134208523) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 139646433312826) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321755) (lf 16846274670) (lf 6510321755) (lf 6510321755)) (node (lf 3383707) (lf 12349243412) (lf 3383707) (lf 3383707))) (node (node (lf 119857371897994) (lf 1035927976698888232) (lf 119857371897994) (lf 119857371897994)) (node (lf 5570617411) (lf 1008918473831350348) (lf 5570617411) (lf 5570617411)) (node (lf 15369789605) (lf 1130514568956166192) (lf 15369789605) (lf 15369789605)) (node (lf 3424567) (lf 96768029491236) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3187075) (lf 855780692129726512) (lf 1597575)) (node (lf 58827831877675) (lf 9371864818334892130348) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 1130514566271811592) (lf 44535388921925) (lf 44535388921925)) (node (lf 1712305) (lf 7453151213295266594824) (lf 1712305) (lf 1712305))) (node (node (lf 112711552868493) (lf 1035933476740448320) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215841098488869093392) (lf 8486529194683838267446) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101206673) (lf 1130514567211335702) (lf 15101206673) (lf 15101206673)) (node (lf 2105581) (lf 7231790286609372577804) (lf 2105581) (lf 2105581))) (node (node (lf 1220629) (lf 8043600154838469885976) (lf 1220629) (lf 1220629)) (node (lf 11585104749883086422042) (lf 8486484164185122619456) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12913288357382577569822) (lf 1130517866685792292) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326223) (lf 828759098391920660) (lf 3326223) (lf 3326223))) (node (node (lf 10671579287) (lf 105560230330408) (lf 10671579287) (lf 10671579287)) (node (lf 11953832472922519257092) (lf 125359358771296) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 127008828350631) (lf 134704134553680) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506497) (lf 13960151120) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630683653) (lf 1138695) (lf 936857586492899398) (lf 4630683653)) (node (lf 59926672416805) (lf 9150593961442522431532) (lf 59926672416805) (lf 59926672416805)) (node (lf 121509793800333) (lf 1103475376589717516) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023651) (lf 12349145096) (lf 2023651) (lf 2023651))) (node (node (lf 647215) (lf 14630871130) (lf 647215) (lf 647215)) (node (lf 3959873587) (lf 981894675969933370) (lf 3959873587) (lf 3959873587)) (node (lf 135254830104774) (lf 1103489671180615706) (lf 135254830104774) (lf 135254830104774)) (node (lf 14093884496544902529086) (lf 104463000387596) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 100615582834835) (lf 8486421091800106762264) (lf 100615582834835) (lf 100615582834835)) (node (lf 140200686117047) (lf 9150503904843137646664) (lf 140200686117047) (lf 140200686117047)) (node (lf 9371954918371161129118) (lf 1130514568285077542) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227941) (lf 6493992586751244533782) (lf 3227941) (lf 3227941))) (node (node (lf 12013838499) (lf 15301640232) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106338197510) (lf 8486511200076538052698) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 59930565173323) (lf 1130512371275055172) (lf 59930565173323) (lf 59930565173323)) (node (lf 3342673) (lf 828755800930730020) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122439) (lf 918828891312324652) (lf 8781650087062056714310) (lf 1122439)) (node (lf 8707709974640019669132) (lf 1144014369366425654) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989319) (lf 1130534357749841932) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 6494019600652427411464) (lf 8523800679) (lf 8523800679))) (node (node (lf 7600842271574581133446) (lf 17046683659) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107957927) (lf 15435874362) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033349713947) (lf 2007224) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105569) (lf 891813890684928012) (lf 2105569) (lf 2105569))) (node (node (lf 101715094462601) (lf 819749693805658152) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115691389105) (lf 1117002666804592712) (lf 106115691389105) (lf 106115691389105)) (node (lf 6913040483) (lf 1103492970789290026) (lf 6913040483) (lf 6913040483)) (node (lf 3440941) (lf 6125057707475405668378) (lf 3440941) (lf 3440941))) (node (node (lf 88255274378863047984037892) (lf 1144039658134208552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120437257) (lf 9371981942711529554020) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315497005) (lf 1130517869235929162) (lf 7315497005) (lf 7315497005)) (node (lf 3375461) (lf 1071957877390688292) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 891803991590617126) (lf 548875)) (node (lf 1035923583015338118) (lf 7527172396562072010796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 1130496974085505032) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773452495) (lf 6493884492663606050824) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 352267) (lf 119856096297018) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 126456051843126) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502259728) (lf 1103472078725873686) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007707) (lf 7305793433487435923464) (lf 1007707) (lf 1007707))) (node (node (lf 3422773267) (lf 1144050654123114616) (lf 3422773267) (lf 3422773267)) (node (lf 136902151184537) (lf 112163071557696) (lf 136902151184537) (lf 136902151184537)) (node (lf 794717) (lf 1103478676735262756) (lf 794717) (lf 794717)) (node (lf 3260681) (lf 111060607123476) (lf 3260681) (lf 3260681))) (node (node (lf 6241345557) (lf 109955995090984) (lf 6241345557) (lf 6241345557)) (node (lf 13624713411) (lf 9371972922318135263308) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 138000521166896) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 11006574628) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3416479) (lf 891809489148756016) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 126455380754476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 137997836812296) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 82472499068936) (lf 974931) (lf 974931))) (node (node (lf 7527046280383705464964) (lf 1144019867797536832) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751783085) (lf 9371981917422762115126) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107586579) (lf 1130525562327777302) (lf 6107586579) (lf 6107586579)) (node (lf 2007261) (lf 6272568601973985820684) (lf 2007261) (lf 2007261))) (node (node (lf 83572884127876) (lf 1143997876692008984) (lf 83572884127876) (lf 83572884127876)) (node (lf 35738356244535) (lf 8412724209487914467392) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321423) (lf 1130534359360454692) (lf 15101321423) (lf 15101321423)) (node (lf 3277079) (lf 7453367392674450538516) (lf 3277079) (lf 3277079))) (node (node (lf 14966579351) (lf 13422362664) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311429) (lf 139653010145376) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892581) (lf 138003608961118) (lf 1892581) (lf 1892581)) (node (lf 3227973) (lf 108864805060676) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 94560953106443) (lf 882809986475393086) (lf 11074084997)) (node (lf 97318390292621) (lf 9371972904725949218860) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 1130507969470382092) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056403) (lf 6272631650169745866760) (lf 2056403) (lf 2056403))) (node (node (lf 1302673) (lf 15301640199) (lf 1302673) (lf 1302673)) (node (lf 3422855189) (lf 1144024264971190330) (lf 3422855189) (lf 3422855189)) (node (lf 135254830006422) (lf 1130514567479771162) (lf 135254830006422) (lf 135254830006422)) (node (lf 9445881521099734106334) (lf 114358605185036) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12282175639) (lf 126454038577176) (lf 12282175639) (lf 12282175639)) (node (lf 140200551833759) (lf 125357748158536) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457348696) (lf 137999850078246) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3260711) (lf 792716003695263766) (lf 3260711) (lf 3260711))) (node (node (lf 15235080355) (lf 17046683688) (lf 15235080355) (lf 15235080355)) (node (lf 15503794375) (lf 9150612001129799385178) (lf 15503794375) (lf 15503794375)) (node (lf 61030076604459) (lf 134703328460868) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391835) (lf 8781415881189735350308) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 1116987274916986924) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 864791191127326774) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 1103472078591655956) (lf 14027448519) (lf 14027448519)) (node (lf 2040055) (lf 765686709349597192) (lf 2040055) (lf 2040055))) (node (node (lf 5435957261) (lf 1035947770391609434) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 1008926169741606970) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584816600607743361050) (lf 16845930564) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3187075) (lf 7305793435686459179020) (lf 3187075) (lf 3187075))) (node (node (lf 101165338640532) (lf 11543085096) (lf 101165338640532) (lf 101165338640532)) (node (lf 141300197695665) (lf 125358016593996) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789635) (lf 138000118513706) (lf 15369789635) (lf 15369789635)) (node (lf 3211569) (lf 7453232287984164061210) (lf 3211569) (lf 3211569))) (node (node (lf 125355869642914) (lf 139646433312808) (lf 125355869642914) (lf 125355869642914)) (node (lf 13490512069) (lf 1117019159479009382) (lf 13490512069) (lf 13490512069)) (node (lf 15906676941) (lf 1103512764146368586) (lf 15906676941) (lf 15906676941)) (node (lf 3506533) (lf 891802892078989348) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 792726998811541546) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 9150485875051465343020) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416455883) (lf 138001058430984) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105583) (lf 81372987424776) (lf 2105583) (lf 2105583))) (node (node (lf 1400971) (lf 7114014727) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 8265123229802647207990) (lf 1450033) (lf 1450033)) (node (lf 15101206735) (lf 1103478675795738646) (lf 15101206735) (lf 15101206735)) (node (lf 1007725) (lf 8781532959386884407304) (lf 1007725) (lf 1007725))) (node (node (lf 12013707411) (lf 1026904284635398168) (lf 12013707411) (lf 12013707411)) (node (lf 136351858475160) (lf 123158187999296) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101305037) (lf 1103486373316771876) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 6272631656766815633428) (lf 3195149) (lf 3195149))) (node (node (lf 156136825323532) (lf 126450682773544) (lf 156136825323532) (lf 156136825323532)) (node (lf 14161600707) (lf 1144026463994724428) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219110) (lf 1130534360165761072) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3522875) (lf 108863060230186) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3539325) (lf 882809992917844030) (lf 1089541)) (node (lf 94569476931722) (lf 8265123224305089069100) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912724082885) (lf 1130485979237498892) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 675614716802023432) (lf 811059) (lf 811059))) (node (node (lf 253969) (lf 1008916276754251848) (lf 253969) (lf 253969)) (node (lf 12953460909) (lf 918839882200645690) (lf 12953460909) (lf 12953460909)) (node (lf 1728659) (lf 1130493676758532122) (lf 1728659) (lf 1728659)) (node (lf 1810621) (lf 6272586616372495335436) (lf 1810621) (lf 1810621))) (node (node (lf 10000416900) (lf 864774698452910104) (lf 10000416900) (lf 10000416900)) (node (lf 69823350956087) (lf 9150611986836148224064) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862815) (lf 1130500274633703462) (lf 140202833862815) (lf 140202833862815)) (node (lf 3490073) (lf 7674755343157132083220) (lf 3490073) (lf 3490073))) (node (node (lf 2617548835) (lf 13690830888) (lf 2617548835) (lf 2617548835)) (node (lf 1026930679425286276) (lf 139653278580836) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892553) (lf 1103492972131467326) (lf 1892553) (lf 1892553)) (node (lf 3260743) (lf 13288276038) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 123154362794024) (lf 891820484265033796) (lf 13221601413)) (node (lf 103915728511117) (lf 864791188308705334) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 1130512367516958732) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 7305649318299359805448) (lf 1728691) (lf 1728691))) (node (node (lf 1433739) (lf 15435874315) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 1026932871938015290) (lf 1499191) (lf 1499191)) (node (lf 66526963769369) (lf 1130534358689366042) (lf 66526963769369) (lf 66526963769369)) (node (lf 9408965512754617893054) (lf 7453223273088327909388) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1253401) (lf 8412697165899917639704) (lf 1253401) (lf 1253401)) (node (lf 1144019871287591070) (lf 139651399532616) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 141302345490641) (lf 1103478677137915946) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457321) (lf 12349292570) (lf 3457321) (lf 3457321))) (node (node (lf 1351717) (lf 119853881704488) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1117012562409242714) (lf 1646665) (lf 1646665)) (node (lf 109412288167125515646877738) (lf 1130534361507938372) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539291) (lf 7453277329477995986980) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79791760533807327459983364) (lf 12214255623) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228243499) (lf 9150485880549023481910) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 1103486372243030036) (lf 14966972619) (lf 14966972619)) (node (lf 17114783927) (lf 7305703361494888349704) (lf 17114783927) (lf 17114783927))) (node (node (lf 9731940489) (lf 1144034161448697946) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 1117012562409111610) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245066907) (lf 16845979722) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260675) (lf 8781559983183671934988) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 1035922479140667432) (lf 1269787) (lf 1269787)) (node (lf 1153027620231151792) (lf 139651667968076) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1035953273856082082) (lf 134702523875376) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375413) (lf 7453250302382673575962) (lf 3375413) (lf 3375413))) (node (node (lf 1368103) (lf 8043600165833586163756) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 1130480481410842632) (lf 14027399365) (lf 14027399365)) (node (lf 69826438324327) (lf 1130525566220091472) (lf 69826438324327) (lf 69826438324327)) (node (lf 3424615) (lf 8781415882289246978086) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 891806190613872682) (lf 1335429)) (node (lf 1333091880732508196) (lf 8265060173910305767468) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 981897982156300426) (lf 1130511267736879112) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1941713) (lf 6493920521460625080328) (lf 1941713) (lf 1941713))) (node (node (lf 5167751181) (lf 12885426183) (lf 5167751181) (lf 5167751181)) (node (lf 35737416605713) (lf 9150566945342316298294) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085556881) (lf 1130507970141470742) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056429) (lf 8781541966586139164680) (lf 2056429) (lf 2056429))) (node (node (lf 14161207443) (lf 8043555118842196099096) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 136352327729216) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701855) (lf 1130512369127571492) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211535) (lf 828753600833699860) (lf 3211535) (lf 3211535))) (node (node (lf 6375596059) (lf 12885426216) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 126458467762266) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911047) (lf 134703463465030) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 114361021104176) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 891820490707484740) (lf 4630585349)) (node (lf 26941055131661) (lf 9150566939844758159404) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849485) (lf 1103472078054785036) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007267) (lf 6493947543058389352456) (lf 2007267) (lf 2007267))) (node (node (lf 385035) (lf 1035940073810214988) (lf 385035) (lf 385035)) (node (lf 1466419) (lf 105560230330426) (lf 1466419) (lf 1466419)) (node (lf 14161600663) (lf 1130500273828397082) (lf 14161600663) (lf 14161600663)) (node (lf 69826975227967) (lf 91268860657676) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10256524826167014998022) (lf 8043681219631762702360) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 96114251527134608588390430) (lf 9372062987713613070400) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202699612367) (lf 1103489671985922086) (lf 140202699612367) (lf 140202699612367)) (node (lf 3440925) (lf 12349259798) (lf 3440925) (lf 3440925))) (node (node (lf 3422904355) (lf 112157300195368) (lf 3422904355) (lf 3422904355)) (node (lf 12027628456416746422278) (lf 16643981418) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 2040009) (lf 138001460691006) (lf 2040009) (lf 2040009)) (node (lf 3244363) (lf 13959364688) (lf 3244363) (lf 3244363)))) (node (node (node (lf 73735) (lf 136348770959400) (lf 8191264204709729747014) (lf 73735)) (node (lf 6936768500368374268044) (lf 1026920777309962294) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449747535) (lf 1130517865075179532) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 7231871349203642138632) (lf 2023543) (lf 2023543))) (node (node (lf 1695879) (lf 16643981319) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578646) (lf 1144026463994478650) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52233044189259) (lf 16845684774) (lf 52233044189259) (lf 52233044189259)) (node (lf 17249067201) (lf 765688908372852748) (lf 17249067201) (lf 17249067201))) (node (node (lf 48929945329673) (lf 9371927857734559154200) (lf 48929945329673) (lf 48929945329673)) (node (lf 21475369022) (lf 9150593976835685220424) (lf 21475369022) (lf 21475369022)) (node (lf 1153045214564942032) (lf 1130507971483648042) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244331) (lf 111061009776666) (lf 3244331) (lf 3244331))) (node (node (lf 55528357437477) (lf 123152416636968) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852103) (lf 1026943867457142880) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742797) (lf 134703462678598) (lf 7315742797) (lf 7315742797)) (node (lf 3408225) (lf 882806693040783396) (lf 3408225) (lf 3408225)))) (node (node (node (lf 684626317392527492) (lf 1026920777309929483) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449600047) (lf 8412634131997808754742) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 1103490770289606676) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161176) (lf 891813890416492552) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14026940553) (lf 1117015861950873696) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651925158) (lf 126450951569466) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 2056280) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3350935) (lf 84672327663636) (lf 3350935) (lf 3350935))) (node (node (lf 50031738740763) (lf 100059450884136) (lf 50031738740763) (lf 50031738740763)) (node (lf 4765294659) (lf 981896876067078220) (lf 4765294659) (lf 4765294659)) (node (lf 1603336999258325028) (lf 1103489672657010736) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506485) (lf 855785094605422618) (lf 3506485) (lf 3506485))) (node (node (lf 88858040197222780681601030) (lf 11543199788) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 936859236700815496) (lf 1130488177992351752) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13503516619794991923246) (lf 138003608223832) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3391851) (lf 855785095410728998) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 548869) (lf 3285391) (lf 7305793449980110340134) (lf 548869)) (node (lf 127005875298467) (lf 1144008871808286764) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979639883) (lf 1103473177297993736) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 6051162634893771505672) (lf 16040911023) (lf 16040911023))) (node (node (lf 1138699) (lf 475147) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 119858981978166) (lf 11745452199) (lf 11745452199)) (node (lf 101553310987325458780586000) (lf 1130488178931875862) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056315) (lf 7231979435594699227144) (lf 2056315) (lf 2056315))) (node (node (lf 1812111379) (lf 1117019160754192486) (lf 1812111379) (lf 1812111379)) (node (lf 106115288719513) (lf 1144050653250650170) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241869901) (lf 1103473179177041956) (lf 6241869901) (lf 6241869901)) (node (lf 3178761) (lf 104463537258516) (lf 3178761) (lf 3178761))) (node (node (lf 119857170497674) (lf 100062672109608) (lf 119857170497674) (lf 119857170497674)) (node (lf 5570650179) (lf 9150593979034708475980) (lf 5570650179) (lf 5570650179)) (node (lf 15906676901) (lf 1103496269726875696) (lf 15906676901) (lf 15906676901)) (node (lf 3473719) (lf 12349374500) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1204363) (lf 3219847) (lf 7305793455477668479024) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 119858310889516) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132727140427) (lf 1103496267042521096) (lf 51132727140427) (lf 51132727140427)) (node (lf 1153052362329948336) (lf 7674512142180183867400) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 112711552835717) (lf 105560230330379) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681342992) (lf 1026920777712959542) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8265082710607389065360) (lf 1103496267982045206) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105565) (lf 7453151215494289850380) (lf 2105565) (lf 2105565))) (node (node (lf 172051) (lf 9150404799263056248856) (lf 172051) (lf 172051)) (node (lf 12953559213) (lf 981890278997311552) (lf 12953559213) (lf 12953559213)) (node (lf 15101321435) (lf 134701180977188) (lf 15101321435) (lf 15101321435)) (node (lf 3162391) (lf 792714904183635988) (lf 3162391) (lf 3162391))) (node (node (lf 12819095707) (lf 1116998268757737512) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342723) (lf 126458870415456) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407143297191) (lf 138002669437008) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522881) (lf 1507416) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 83572212318232) (lf 108863999901766) (lf 4630814725)) (node (lf 11068532859376786292772) (lf 8486529189186280128556) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130305886822541) (lf 1130496974353940492) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023635) (lf 108860778528776) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723245044590002182) (lf 15033171975) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 1035937872303685690) (lf 12282388643) (lf 12282388643)) (node (lf 122059885166742) (lf 1130511268944838682) (lf 122059885166742) (lf 122059885166742)) (node (lf 14093884496544902398014) (lf 107761535320076) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10268893331) (lf 119856968712216) (lf 10268893331) (lf 10268893331)) (node (lf 140200686117039) (lf 9371864833728054919240) (lf 140200686117039) (lf 140200686117039)) (node (lf 1843297) (lf 1103496269055787046) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 747680007421476886) (lf 3162407) (lf 3162407))) (node (node (lf 15235063971) (lf 15435874344) (lf 15235063971) (lf 15235063971)) (node (lf 113812943986883) (lf 9150593986731289870426) (lf 113812943986883) (lf 113812943986883)) (node (lf 59930565173291) (lf 1103492972534120516) (lf 59930565173291) (lf 59930565173291)) (node (lf 3342675) (lf 7453250307880231714852) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1237127) (lf 11543863340) (lf 8191291228506517274698) (lf 1237127)) (node (lf 8707709976289488437388) (lf 105565330604086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731143) (lf 1103464382010146836) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 828755799051681800) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187857) (lf 17046790270) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 868410) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961290) (lf 2056376) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105537) (lf 909828289194442764) (lf 2105537) (lf 2105537))) (node (node (lf 101715094446217) (lf 94561892663336) (lf 101715094446217) (lf 101715094446217)) (node (lf 141300197744825) (lf 9372062992111659581512) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181475939) (lf 1130514568553513002) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 6493992588950267789338) (lf 3457325) (lf 3457325))) (node (node (lf 125905692565667) (lf 126450951569448) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 1117018059967381604) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941733) (lf 134703731114058) (lf 1941733) (lf 1941733)) (node (lf 3391845) (lf 7305793448880598712356) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286739) (lf 3359091) (lf 936839987864404006) (lf 286739)) (node (lf 1035927981061849222) (lf 109962706092076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385855918090) (lf 1103478674856214536) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203773452463) (lf 7231754255613330292744) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 614411) (lf 123154362794042) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 12214681654) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 1130493676490096662) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007675) (lf 7674728314962298044424) (lf 1007675) (lf 1007675))) (node (node (lf 5570256915) (lf 774702701744554008) (lf 5570256915) (lf 5570256915)) (node (lf 105565532897432) (lf 8412634137495366893632) (lf 105565532897432) (lf 105565532897432)) (node (lf 761933) (lf 1130500274499485732) (lf 761933) (lf 761933)) (node (lf 3293449) (lf 114359142055956) (lf 3293449) (lf 3293449))) (node (node (lf 156136825372692) (lf 475176) (lf 156136825372692) (lf 156136825372692)) (node (lf 14161584323) (lf 1035940071595622476) (lf 14161584323) (lf 14161584323)) (node (lf 61029808136231) (lf 1103503966308384816) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440955) (lf 96768163708966) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 3441021) (lf 8191246178216592326704) (lf 1597587)) (node (lf 96218878664867) (lf 11543593004) (lf 96218878664867) (lf 96218878664867)) (node (lf 44535388872717) (lf 1130525561388253192) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 6051207670890045292552) (lf 974899) (lf 974899))) (node (node (lf 918828891648401546) (lf 13422362631) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879702701) (lf 1116992771199942710) (lf 11879702701) (lf 11879702701)) (node (lf 1522266157645053970) (lf 1130534358420930582) (lf 1522266157645053970) (lf 1522266157645053970)) (node (lf 2007229) (lf 6493929530858903093260) (lf 2007229) (lf 2007229))) (node (node (lf 83572884127876) (lf 105563317338136) (lf 83572884127876) (lf 83572884127876)) (node (lf 35738356244527) (lf 1008911876761583680) (lf 35738356244527) (lf 35738356244527)) (node (lf 17114603743) (lf 1103475378334548006) (lf 17114603743) (lf 17114603743)) (node (lf 3293463) (lf 7674728321559367811092) (lf 3293463) (lf 3293463))) (node (node (lf 14966841503) (lf 109958276907048) (lf 14966841503) (lf 14966841503)) (node (lf 1026932878649893058) (lf 126459138850916) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16711999717) (lf 134706147819630) (lf 16711999717) (lf 16711999717)) (node (lf 3162439) (lf 13154058308) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 327687) (lf 891817185730150462) (lf 13221568645)) (node (lf 95119232770189) (lf 1116987273641803820) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 1103489670241091596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056371) (lf 6493992579054663139336) (lf 2056371) (lf 2056371))) (node (node (lf 1433745) (lf 15301927012) (lf 1433745) (lf 1433745)) (node (lf 20669939748) (lf 13690830906) (lf 20669939748) (lf 20669939748)) (node (lf 1108007568218308758) (lf 1130517866014703642) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 9445881521099734106302) (lf 9395961868) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12282159251) (lf 10201415704) (lf 12282159251) (lf 12282159251)) (node (lf 864796144030826654) (lf 126457259802696) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457348688) (lf 1130525563401519142) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309863) (lf 90170288537626) (lf 3309863) (lf 3309863))) (node (node (lf 12013887651) (lf 1008926169741606952) (lf 12013887651) (lf 12013887651)) (node (lf 15503777987) (lf 9371972930014716657754) (lf 15503777987) (lf 15503777987)) (node (lf 58830516477995) (lf 1103503967650562116) (lf 58830516477995) (lf 58830516477995)) (node (lf 3440987) (lf 828759099465662500) (lf 3440987) (lf 3440987)))) (node (node (node (lf 40134926016521) (lf 100059450884103) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228259887) (lf 9150449851752004452406) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 1103473178103300116) (lf 14966989007) (lf 14966989007)) (node (lf 16712130743) (lf 8781415865796572561416) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473609) (lf 119856096428122) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669479) (lf 1026940568519524410) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610379350171) (lf 16443293766) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195139) (lf 882782498684698636) (lf 3195139) (lf 3195139))) (node (node (lf 828746454143238280) (lf 981879282806915112) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 869299194305118384) (lf 126457528238156) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369789603) (lf 1130525563669954602) (lf 15369789603) (lf 15369789603)) (node (lf 3244337) (lf 828755800259641370) (lf 3244337) (lf 3244337))) (node (node (lf 1026915284114751620) (lf 1144050653250650152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027399367) (lf 1144050653250650218) (lf 14027399367) (lf 14027399367)) (node (lf 15906676909) (lf 1130534361910591562) (lf 15906676909) (lf 15906676909)) (node (lf 3539301) (lf 936838888352776228) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 101166478983210) (lf 1106053)) (node (lf 22542605918217) (lf 9371846803936382615596) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410282221763) (lf 1103486371437723656) (lf 120410282221763) (lf 120410282221763)) (node (lf 1958097) (lf 6051198663690790535176) (lf 1958097) (lf 1958097))) (node (node (lf 1663115) (lf 9060565050) (lf 1663115) (lf 1663115)) (node (lf 35737416622121) (lf 8412697182392592056374) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085556937) (lf 1130500273559961622) (lf 123709085556937) (lf 123709085556937)) (node (lf 893021) (lf 7453376393276635529224) (lf 893021) (lf 893021))) (node (node (lf 14161191059) (lf 83569997578264) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261784) (lf 125357211287616) (lf 136352328261784) (lf 136352328261784)) (node (lf 123160135155916) (lf 1130507971080994852) (lf 123160135155916) (lf 123160135155916)) (node (lf 3244301) (lf 6493992585651732906004) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 7114014760) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 9372062994310682837068) (lf 15235342531) (lf 15235342531)) (node (lf 13208400238163494748198) (lf 134702926594110) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3211583) (lf 11409227818) (lf 3211583) (lf 3211583)))) (node (node (node (lf 872488965) (lf 3359103) (lf 909831590682116158) (lf 872488965)) (node (lf 95668988559498) (lf 8412697176895033917484) (lf 95668988559498) (lf 95668988559498)) (node (lf 114912724082829) (lf 1130488178260787212) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 84671522357256) (lf 679987) (lf 679987))) (node (node (lf 385041) (lf 1144024265844047944) (lf 385041) (lf 385041)) (node (lf 11879686289) (lf 12885426234) (lf 11879686289) (lf 11879686289)) (node (lf 14698569923) (lf 1130494776270176282) (lf 14698569923) (lf 14698569923)) (node (lf 9445858999802391134396) (lf 7453178237092054122508) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 10201768068) (lf 9150449835259330035736) (lf 10201768068) (lf 10201768068)) (node (lf 69823216705591) (lf 9371972915721065496640) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967070927) (lf 138001058676774) (lf 14967070927) (lf 14967070927)) (node (lf 3195163) (lf 909808494495481876) (lf 3195163) (lf 3195163))) (node (node (lf 2885984291) (lf 981896874993221672) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878448541828) (lf 15435907174) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2040037) (lf 1130514569895690302) (lf 2040037) (lf 2040037)) (node (lf 3293511) (lf 122059079008326) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074183301) (lf 126450682626059) (lf 7674755369545411149892) (lf 11074183301)) (node (lf 130304007577741) (lf 918834384642457654) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 1103492968776024076) (lf 5436465227) (lf 5436465227)) (node (lf 9224480056518695862450) (lf 7674584199774221926408) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695883) (lf 15436177510) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 1035940071326974010) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426767385) (lf 16443015204) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249067257) (lf 7674584201973245181964) (lf 17249067257) (lf 17249067257))) (node (node (lf 13745439023113) (lf 8486484142194890063896) (lf 13745439023113) (lf 13745439023113)) (node (lf 1144019320927797406) (lf 981894677043822664) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1153045214564942032) (lf 1130500274902138922) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522857) (lf 104463939911706) (lf 3522857) (lf 3522857))) (node (node (lf 2751766563) (lf 1117012562409111592) (lf 2751766563) (lf 2751766563)) (node (lf 44535120453701) (lf 1144034160576118874) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288176132714901618730) (lf 1130514570432561222) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3277151) (lf 7674638258362913259556) (lf 3277151) (lf 3277151)))) (node (node (node (lf 79791760605864921497911300) (lf 12214255627) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449468971) (lf 112162400469046) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 1103489670777962516) (lf 16040714443) (lf 16040714443)) (node (lf 2023655) (lf 792708307113869320) (lf 2023655) (lf 2023655))) (node (node (lf 11879456909) (lf 1026943869403299936) (lf 11879456909) (lf 11879456909)) (node (lf 105015642742935) (lf 1144034160575987770) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245001371) (lf 16443375696) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293443) (lf 82473304375316) (lf 3293443) (lf 3293443))) (node (node (lf 6107160603) (lf 94565113888808) (lf 6107160603) (lf 6107160603)) (node (lf 1153027620231119024) (lf 8265123241897275113548) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876069) (lf 138001058758704) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 7674611231267590848538) (lf 3391797) (lf 3391797))) (node (node (lf 56628540153895) (lf 8412535047308448284716) (lf 56628540153895) (lf 56628540153895)) (node (lf 114912455598217) (lf 1103463281693196296) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030076833871) (lf 1103512764549021776) (lf 61030076833871) (lf 61030076833871)) (node (lf 3457383) (lf 828759099599880230) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 891813893100847152) (lf 1597573)) (node (lf 1333088032240467976) (lf 8412634126500250615852) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 981896882577490058) (lf 1103490769484300296) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1941681) (lf 828743704423596040) (lf 1941681) (lf 1941681))) (node (node (lf 81000834017446539126980612) (lf 12885426187) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416572945) (lf 9371927874227233570870) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027432081) (lf 1103489670912180246) (lf 14027432081) (lf 14027432081)) (node (lf 2056413) (lf 909801897425715208) (lf 2056413) (lf 2056413))) (node (node (lf 12013756563) (lf 8412490000317058220056) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909034) (lf 139650862661696) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451359) (lf 1103492970386636836) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244303) (lf 747678907909849108) (lf 3244303) (lf 3244303))) (node (node (lf 4228112407) (lf 981890277923356712) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 14630600794) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 138001998348358) (lf 16040911015) (lf 16040911015)) (node (lf 3375425) (lf 11811881008) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 3473791) (lf 909834889216999492) (lf 2483134469)) (node (lf 24741897609229) (lf 9371927868729675431980) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 1130493675819008012) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007251) (lf 90169080578056) (lf 2007251) (lf 2007251))) (node (node (lf 647179) (lf 112159515033676) (lf 647179) (lf 647179)) (node (lf 450611) (lf 1116998268757737530) (lf 450611) (lf 450611)) (node (lf 16577716423) (lf 134702523695130) (lf 16577716423) (lf 16577716423)) (node (lf 69826975096895) (lf 93467883945996) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10256632912558071889926) (lf 900803495471939608) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 96114251522628260181950494) (lf 112163608428616) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202699612319) (lf 1130511269750145062) (lf 140202699612319) (lf 140202699612319)) (node (lf 3490077) (lf 108861718052886) (lf 3490077) (lf 3490077))) (node (node (lf 6644129827) (lf 1117004865827602472) (lf 6644129827) (lf 6644129827)) (node (lf 98531217785703672605851654) (lf 17046683754) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136354878750920) (lf 1130525565012131902) (lf 136354878750920) (lf 136354878750920)) (node (lf 3490125) (lf 828753601907441700) (lf 3490125) (lf 3490125)))) (node (node (node (lf 188423) (lf 139646432772107) (lf 8781560015069509140550) (lf 188423)) (node (lf 8707709976289488486564) (lf 1035927976698921014) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302214727) (lf 1103503963892465676) (lf 5302214727) (lf 5302214727)) (node (lf 8523817079) (lf 7305658325498614562824) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433759) (lf 16644104312) (lf 1433759) (lf 1433759)) (node (lf 11437512780695877238806) (lf 14630469690) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51133398212635) (lf 16845717546) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105593) (lf 828759097855049740) (lf 2105593) (lf 2105593))) (node (node (lf 1261056275853246472) (lf 1008889886529028120) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 21475369008) (lf 1035937872572366920) (lf 21475369008) (lf 21475369008)) (node (lf 140752589668560) (lf 1103489672254357546) (lf 140752589668560) (lf 140752589668560)) (node (lf 3260715) (lf 114359544709146) (lf 3260715) (lf 3260715))) (node (node (lf 2751766533) (lf 1117015860944044072) (lf 2751766533) (lf 2751766533)) (node (lf 44535120453641) (lf 9150621011627589025888) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742765) (lf 1103503967784779846) (lf 7315742765) (lf 7315742765)) (node (lf 3440993) (lf 891813892295540772) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7379382255801213173892) (lf 100064887128118) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702699) (lf 8486421108292781178934) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 1103496267847827476) (lf 1712209) (lf 1712209)) (node (lf 25233924214) (lf 909828288926007304) (lf 25233924214) (lf 25233924214))) (node (node (lf 14027202705) (lf 1117015862219309152) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 1117019159478976570) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224362949183415074970) (lf 16443490398) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3449251) (lf 90169885884436) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897410068490) (lf 12214255656) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033730115) (lf 9150566957436944203852) (lf 5033730115) (lf 5033730115)) (node (lf 13134568224772871192612) (lf 1103490772168654896) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3522869) (lf 101165405241370) (lf 3522869) (lf 3522869))) (node (node (lf 88859811084653856798556166) (lf 981879282807029804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 16442785800) (lf 1663051) (lf 1663051)) (node (lf 13503584176538449985582) (lf 134706147213400) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3441003) (lf 909828290939273254) (lf 3441003) (lf 3441003)))))))
set_option maxRecDepth 524288 in
private def p35007 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47262c791c4a2c702443499162a38f1a8434d86910c9e190c180837906a147161c183c4a38701840fe914f0366355c1448236a3831a4c2318467237f36148678d808313024c0c451bda19e37828d3c103021645cc65d51979a0a465c8d38ce6a37701cc001813aa373013485351b781e611748d451b58e2a209c3b651ad809601f28d3d18703e60a3403486930d220ba41ab820b01a603840d781a7006207042108ce319be33d48d3823b047a30fa8cbc28d00d2465c0e091ad19cd46ce40a871ea357031c38f86f30e56050a8d4c0c70e460a9c3b8c6f90ee1468e0cc819d1959468600383bea33f022c0468cbaa33b014c0f55197851a02448cb80691a0a1a8434e86910c9e193412f91a9233e0d541ab835905d20bdc8ce80e522aa46848d581232346356c64d8d77198209dc0cc808b08aa0244326864b00be453407980ef1b4e3054024846b08da02b485d84410739468e6bb91a31a2546ae0489146a34708ec6ad4727904a1c9a8d0c691051a0d5c17491a3009246828cfd1a90d421a741468091232e097c03480cd19b246ac10582e9233e46c602480a8a35746ac671514980e6031c8a48706a35734141468091232e46a48d581a7035606bc0cb80e10d421a7412f8069047646b48d880910d2603cc8d38cf922c633d28d8c277011a46c43b586ed0e36326c6d6805f08d2031a8d8c277054946be1468069235b0ba410551ab851a01a410582e91ab546a6350869d051a02448cb825f003a468c06680a8a34f1a4c2e68a3b196246962718d00a3471a8434e828d0122465c12f869106ae0ba48ce80a8a343344c8cfcd77043630528cec6a10d361a440669130a3371a44112899b0bea26528ccc69112ee25ec2fa8974a32f072411b51958d220d941748350a3270594265519184da018434880c7229a1c7c1ac86f306a21d2c16a81fca2cb45943a3518f833204ea8c6c2a1218e07f28c5c8250e8d4626032807ca30f1a8434e918584c6099c04a82892301460e1339181838608da8bfc8250f5d45f637987b3077945ee413871ca2671a8434d869122654506327864300ce01a41809140a2f3033415d5177818e1c7c379872b027945d6029809101ea02a28b9c1a7225145c602980a8a2df059c03e516d8e5a45ae403874ca2d304ec03991678e4e4596412870683e702540f95163886e1072858c0972161458637c874ea2bf433c267515d809201f28adc83b22b320b43fe51578e9e031c37c872283131a4c0c441f3851208ca0f6c1ed003a07ca8aac69322a7024c0c25151812606228a7c1b903f9062608c8188a29b0a848a5c0c70ed64526412871aa28f014405451458d26119423091439bc6433c6f751418d22036406d8356a27f0d5c0d781ab212f193484b513d8d2244ee06680cf06ad44e60e0820aa26f0194041513580d20a340e0820ca267033c07d913186f20d52897c01f006207aa1fbc04f07ed44b6332912b8d8a1c1641b8705105320a434c51298d26449e0498188a24b0eec26550758cbe41d2891c64d0c860f4c23c84c8a24311e42ab43538cbe19fa1a8c35301be0d4288fc6910522184488ec0e106a9446e36c86030d9d1e2633c8307029a0b1c17f47038e061e2287ad0f50f15072e0e581cd0cad4466286854ca22f0534180511582f6063a889c65f21f54396872878aa2232064887c82d0eed1bfe40d86ff0f460d6a886c47f0c4d43f634c854f21fa20aa885c7dd0a99442633786590dc60c2434251078cbe1a02882c6670d8d440e382879f06b944061ae82dd21ff1e7c3c0c8390f0143f641687dca1f71a2436350f98cc619fa3bcc77906ba1bfc3d150f7906e43d641c8774a1e70b4485ac699216a1de2878c2bf05a143be2f486b6a1db0afc0fb82da9027204c31c50eb893e189a3e5c7cb10721ce239ac6910cd61b3a380c7010e6943a63e987e30f25439e41c87caa1cb20e440b50e38dfe1e1416e50e18e7a437e40e8778a1bb0dd486dc2b905620392309c6130d6d4366016802f0ae9435e2a587df903620743ef50d58cce0cd416d50d3803600bc1d84eef9dde090c81450d180ca03ec03e509987264262867c09708e60e4c21050cd822204b2865c12d005a07c2864c2a5218f1d1c412876aa18b033406885450ce6132a861c6910dba430619386b6a17f01ac33b83d2a17b201c39645a180d611cc2ccc3d30b32168432b50bb81ae037401950b98b0242de34c87e9216b207441741c7838a071c32b44c78cee131c035847307a542ce04b8c2f216311d421050af88fa0392856c515089d42ae32286510991122e22b848aa153145422950a780ca42961fd8080a14719643358684a1431a44582509f80ca03ec040509d80ca0fe4040509b904a1f0284cc09708e6106284bc643099113362668647098d15562aa85530d6d425661284e3185d423604b838d2119424e236806b07d60e2c1e943f780ca03f41fb8080a12311bc2a2508f80ca11b41f883d2a11b10d42358418a1171a641ad882b105a1e82844c5070d1a10142ee908789ce1a643e59085907220a2841c28b0465420633f857b20ff20643f3c82d0fcd41f634c8767101a20c283dc5150d6d41e63468507080a13b283bc50509d141d633f86c5102e41ce41c8836830704840c1507189a21a0a837c6630d0141b631782cea0d71a3c162832d063d41a60e482870425) (ReplayFast.packedGroup 6 0x156c4af524f83124936645815722e631aa3bbc819105a1ddc850524b856a07aa38cc79d0e3149063489240a49303dc12982baa48f024407b825322e1491640d87a2a4871a1c3488963125624d41998a50a483258c4958333126948fe0e48287046d48f640c8352a47704a44a7523987b6331a0c2c693012648dc0d48184a46f062484b47618ec200543ec86f6a46b0a0410552338cfe48c634c8819105a20aa917c77b0eab20343aa522d8b46133a915c6432453193426252279916056c60052258582261c1685223a3de0b4290fc6a10d36059c1b951ad819a03648d6510382c60dca4d7c6a10d3e1a6c4d7837493bb062464549af8c3615724c3c77f0f52208c1a949178d220d941a8485b8ac215123e6c82d0f991e2e881878a9037207440d46818e46031a184c9970d2227b4350869f0d36216c1958333066e26944c3837306120c1c4f589170cbe0b0490f82d10efe1ea4411868109aa135c4ee89af244312842b0521f8252245a42dc85b0d2633a465881a70309428616082d094db0d64536921f21412ac655e8a6d8d2229b41968337167529b63488ab1066629b290fc33514c1483e24d8626a3f70b0416751db9b6e118c6e051a7834e0d5a0c4c1a5031145ce04986932267044c0c35131858a0cdc1904837907220dc8894083810625b2689ccbb0b9a3332041c2952262465c0418d37042a08646898c1522e603348995173852a1a6c34e91b90c4d44c604182950d421a4434d829122e644c284ad09517f945ce1488083052a190c348864d01c206ac0d7861122e6471a8ccc26b04da34c28bac05f1ade469c0d0814281070a5404192030522451c32186910c9a337403482e906ae08440d791738b4e133a8a3c69103560bac1ab4a3b81ea46c228fc0cd01a6451a041c51f010625dc51d4a3f8d22466251dc5f306561a4c343896d042a28fc51e8a3b140928fe34986870d22085483a8a07147e28ee0bd8a5092ef1a44186830b06a1020e4bb851f0522483c032869100fa020c06885b50c2125de51d851f03e647cc4bb801b22e6467c8ba519986ae0c1c1aa519180ce06ac8cc497783e625dc8b9919f0a3e47cc51d917599be44a410c8c00a27b1a443088455235144a6148826d00c21a440dc919108aa18442c690c9239525de28f829123e628ec13681f500c207cc3498691005a009c017912901c21844210858d034e467c0f5921119be1a4c4b789772296101c8ed5129805e009c016851f052247cc51d826d03ea01840f986930d220d541ac81eb242225bc4bb884d229a11542038611084216348ed8d669477147c14886930d22065c1ab82eb22a647aa28fc29522ea147c89e8197225200bc0498693147634140f9869b0d3a337c2e68cf5084211ac313513d80ca065c89e801b23d605948ccc2eb02a544f6032913c947745d43498a3b12ee280c10a817d233144f68f5816505d644f403e519994060cac3438a51858247ea28fd1750176065c136806103e61a4c3489199147625dc5018a51043248440be851f181a2ff40dc9129045200b400d802f0206044c3ae81ef21662fe440a8589184a1bc460e837f008a00528ccd175032e341413681f500c207cc349864b0c86337c2e6919923d644a4016801b03d6484490f51eba3d6322a8cccd0503e645d466f85cd032e07d43258643031248840ce8d011802130410c9198a44307d4349864b0c862ff46668219219e46662d59198a43f46642c6920b8b56433c8ed51ed80c21c843a680c70bf6080a8bad1ed042a086414a88570d2630049078cd902ce31ac8ba81eb187600a40168187241547b668281f50d26192c321919912ee16ac8f690cf2437173467a5219818e45ec3ad4759904a1d628dbc69d0d3644328cdc0f500f9279e03280fd07f60212379c6931ace433c6b146ed80c209c4063871f0de61d2c38d86ed0ed6486242bd20300c2341413891970d26192c32191b723e6300410c921b19ea433c2d58cf108ce163c42b89e7243a337c8cd914aa4370184138808f08c6031c38d871f0dda1bcc3b5874b2436337c90ec095051208cc11b82390366464290dc06104e24866348914f05aa0d441ac82a8a42f01848a782010b1e358a90ad1b3229d484e08591aaa423085410c8c04a36f019403082710d22483c03e80cd019e03d407e8355230e30ec67c835903e602248db823d19bd483e00d8049009645cc906cc3b18d6482e0c58cb0a413059403e5207902a1c2a902c693184a433c61051e980c208648f45203a32e3372900c05f027947fe2e68d44a3fb1a4c23184671a8a433c6a051ab80be46aa8fdc2cf21ea0c828fcc8390f1547de1c68452a3eb1a4c04b90cf083a315421b8ddaa3e703bc60051f1859e47be888867ea3db07cc66f51eb833232c28f4c03900e5479e3bb82cea3cb35142c78dd6a36b46d404f4715904e1c528a5d14b0549478e3498cb7199a163c8678cc8a10b18e434c9085101d1c1638286c6a3c31c1488951df9bb613046fa51dd904e1d6a8d9d1b30e95476e6a28c25239603bc86451d98e36209438951b1812246c28b1c46b22c5468623184671bad1bf63dc80c70dfa1c9237cc7470e9e1bb437c87070f6e46828ebc71f018d4756063871b0e3e1bb437987070f6646868d08076a3a720543d951d18e9e1f643db51cf80c2018c6a051cd836608da8e5c1b903fd)) (q (ReplayFast.packedGroup 6 0x11a494a90970356065c02e808b018e1c7c3908815100e1ecc3eb92a7254a33a467a86c109c61492954c6930d2235746b386c109c62f4a952c0e101be034c02e869307fe1084018837b071a08dc6b08d31254a1bca953c469252a065c02e808b018e1c7c40a87b3212e06ac07080d30d26455c867842106f60e3402e8cdd19e233b4952c58f24e1455e349915719d14a8e2e68af2a52b425c0d585f7067a037c34980ef01d203c46588ce91a0234146718c3b19f249748b18cdf22af33d418d85cd09c62bca84bc5f7212d245e8ab81fe8bef17dc0d68c8a8e9f0cd44cd45f78c9e190c09c8cdd252a245c1958305032e0b5c13c85f723da042c02e874ea5431a4c2318467250508064db8200a3db0cf465845f7867a32c410b821905ae09e40cb80e101be0174348808b19c617dc93e81b90636299419d87990f362054403874b23da080c8a28d04922f245c674529b8b9a35728b8c27b00ba03bc93a50c7847631348b88d16936f431c1544917a53e340494a8cdd067a32c448b89b7253609b41398ce319be0ad40f9529b867a32c4045819701c2037c069805d0d22339c1b28ce301de4a6c68286110b1a0aa43b788150e9607fc8e591baa53b08dc66f529b99c611a490e86ed19bd245e19e8cb10216022c0cb8219042e339c671927d253a245a94ad29b252a4a7e0d78ce8a53b0b542fb827324f211a48d5527787a60f5403b516b905a20464088638936f042c66e80df00ba1a7c34986910d3a0d4416a916b19ea138c93b826d04e609ec6718cdf1a0a497461d861b19f2113c21589b6a4ef017408581970e9f49dc397c74f0fb21cbc0a1516b832e038406f80d30d26108401882370286337c396827322d6453a94dc35919ba0cf494d8cb093171a444c5833312f94a6e04582d704f204e40cb80cd01be01740368cfd24861cb4403874d0ebe49dc10c821719c649f415d929983720c6c94bc239044d4a5609c9096a50f1a4c348928725270cb419a8af6a5231a4c3488a6916560cdc55c528d800604f293dc05d042e00ec039524d86360cea916d2070edd47ce1f38dbca2bf0fa46de51458b1a1842648cd7324a634b219ec33d0352062492a928d22be324423489dd2289457e34986430c9a0234047915f1acd324692a8cdf031249348f9922d1922069c0cb80e101be0364069805d0d26061c016802f0206108409d872d100e1c843da80c704ea09dc1068db71b8216342d391c51b6547ce03691f301d249ec671528f84ea09ac6bd527b82ea0c240788cf91876458c93d8cf4a51b06a4680528b8b4e1842944c5cd1bd548b6916833d867a3372942c27d1ae549ee2e6861b1a0948b616a81a90312037c06c86430c9a48b4108513981be036489c527187b60efa928c58d041932460c4833d19224954649817506120384069869313ba32bc2e68ca5084200bc0c349dd81c2037c348892b8b3e184219ec189191601b419e892b23e6338a495c33d12560864671492b93ba06240cb80d30d2649c413c916924a224aa93bc0df01a6453c0fe91bba39a337a8b4c05d23761f643a781fd001e00148b4433d83520cf468051bb80ba1c3c39791baa3ef11a48a2433d867a49c44ee8189034e193c32181f5060a1a4493d898aa36746cc100433d82ea0c240d38217067a47dc93b8d16a3ef037c19e82170bee05d418481a924fa02340dc92790b9a47dc94292491a554a1e3498691153e0ccc52d51f7842e17dc0ba830901c206a493e81b9011a034c34f86930d3a17349428deb083a108431291f6a50b09e44ee819700ba1a4c23480c70e3e20543a582030b1e4a0e67a9281a19e33c219ec2170bee0d64938833d24f949fe403879aa4fb337c9298cd88bef03c43128cf8867b09e44ee8175061206a40cb80e101be01742fb88070f360cf4680927b8d8249e630c8d04a4e3069c67449dda4e2277293bd2531aba038406f80d30d3e1a4c34e92490c3218946e085cd1b6e10748fb8420a4eb031c38d88250ed60aa2939c35904720aea938c1a705ae33a2937cd7b05ae325a2fbc2730372023434887210e9a031c101858d0bee18448a28e02a34f1a4414191a6a19b4334673526b94da2af26d5c15b1b5545ee00a80c722f61bba687cd0f1aae460604a9180a19b337410c8ce30cf64334935526d85d6245a935c15519d20d9418b50cd99ba085c866812524a233640c4924724194336935832b0cf60554327864318d60c541828057219949a69348cd4a4a7070c929526b99ba085c66c5269863635ca3d6c8150f59499e0e18262a4cb09fc698526382224642930c375062d497e3ce87b8a4bb02441268232a3b34764063525b80a6093c0e181eaa4b31c74063509b891a426c38d52579aae0c6c6bd5255812a48fa929c095049608d2928c1571915489e15a8262a35f07048d74cfda44e33f2927d2070e2d490e085813aa4830c6c11351e78d22069c8b9c28306a944ce0468226935f20b48f3496385320d7a4afc33306b524d613f8236861332c40368309031245cc0b543099962493c184492ba26631aa184ccb1125606a40d383090d262564348896319d2340428d86c112be26bc682492ba2aa32c23c6c83b0d8f20b43c6430999620c249279241126a1b1c1ad821b24851b1e349895912561a444b1869f0d0e1a6c3d087a7105a1ea43c68843064218bc36385190a36) (q (ReplayFast.packedGroup 6 0x33e48b18cf50bee495466f90971a0a17343498ce9016e0c6c1bf8af319da100c2208ad8816f065c0748c3b01e233e48b18cf50bee495466f90971a0a17340778ce3016e0cf48cf8ce922ae0c6c68081ad1916042c28f8cd90382094c8ce451f80ba00ec0db87610459065e2fb833d01c2037c349851f032e332486791d5061131ae6578dc10216277618d817e832f425c4ee81af24e6147c349869118d6065c67890cf23b64ab618d8af715e617e4682419798d6425c06f80e10bee147c4ee81af253a06b4939833d24aa467c0cb805d0d26031c38e88270e6e1d6c3dd8d0519e2433c955810b02fe0c6c67452ab993a3294953ca0725094a268ca8d5a93bb425c2fb89dd0a3e49cc92a8cc725114a9692a8d5aa513337c6828ce90d261a4418d8cf115ee2bcc86787258d824a22206c725018d06f6582822b045a103435e81bc995b32b42718ca4a53f32bc2318ca4a53b4a7413a82771b6647546e0529da4aa35746b191d524f149ce9399097252f4a84682528b902a1bc2941c6f308c635ca939d273035e17dc92a90972506494693c9250a50749cc84b817b0a3e0cf42fb9255233e065c06680d300ba1a4c063871d104e1cdc3ad87bb18d633c48678d05253e33d450385cd081a08ac211809d047202bc61d52739a02147c34984e32505450e3499142a4a3357413b8dc0a4731084928838d1b61147e28f89dd0bee331e8ca8ce68a3f147c67445258d82149228fc5f7212e0cf492a919f2472065c02e9279018e147c91c90970bee0cf407080df01b2034c3498309084249441c68cc6988f108c20e451f867a17dc92a919f2472065c02e909724f2031c38e88270eb61cdc4ee80cd01be0364069851f188e483466f831b1a2605fc0078107044e31ec11c80550151311e28f928b067a17dc92a919f2472065c02e909724f2031c38e88270eb61cdc4ee80cd01a631ac18d929d02fe4a94008800f188e089c11c80a924e60f7c62e4c6b8bee314692a8cde8a3f17dc92a833d233e425c93c9239032e0174063871d104e1d6c0bd89dd0e3e205494e92a502f21cac62881ad0a3e322c63581570279147e19e85f724aa467c61d8cdf19b2147c0db9296a54b337c66c81b7047e089a628c17b2549311e2fb9255212e49e491c89dd067a467c0cb80cd01be036402c8051188e344c62852a58bee495484b9279065648e44ee833d233e065c07080cd01be036406986931a0a337c6808d1322ae33b41c68420a53b17dc19e80df01b20704923820d241a015c94ac5ad03e14a2e31289dca4e70cf42fb9255233e48e40cb805d212e49e40638721100e1e6c38f88150f66277406680df01b20efc2c6833b84220aec16a83590675344e02e80c70e42201c3cd871f102a1ecc38e88270eb60f6c1be83bf0b1a083410881b305aa089c939833a861317dc92a833d0612344c66a52858b9a104293cc275250949de28c83bb0c86193426752518e3e20543d9837b006201741ed9251077d48e684b84671a0947b68ca8dac837f481c3e141bd837e06f42f29084a3ab1a449454a0784ea0c6c008801302fe102411649dd99c617dc4ee8a06958301748ea46fd8dfa0f0a503c5f7232e33a450385f724aa465c595833d233e065c02e86a10d221a6c68292a1018e1c7c6588cdf06ea205418d8ac1157a1ecc2e69276940f341402e833d0bee465c92a8b2b19d2467c0cb80e101a61a4c8f68cdf0b9a4a84063871f102a1ecc93b8a07199a433c2108cc906f60e3491c83bca4ef4a8407080d300ba1a4c2fa8cf5219e1084678837b071a0efc89cc3db19d9281e18d833d0bee49548cf819700ba031c39088070f360cfc16a92550d421a4434e913919b2097c11d8a06a3db467c65891ed19bd484e9098c92a3db065c18d91ed0eb6209c38e92a1018d49c68678deaa3db08ac14c8996a34346846f1845f1bdd46ee38d80c6a12f27742fb4b2ba51e09bc6ae45f799ba17dc680833d196246ec84b80e101be1a4459586110b1a065c02e8693011647b4938891708c21194941527181de03c4671861b19f147b606f80d3036606e494e51e38b3a36028ddcb2b0be6086493c8ce2a12f425c0d58cdd04f233a2595d09703562cac65accb504f609f469d4cb59aa609e46e04b2b9a0a4a5484b81ab0bee0cf43498b2b1a9e36fc6698cb51ade0c6c8dd846308ce46f68de8deaa37732d46b781b9067a334c045819701c2034c02e8693018e1c7438f8827102a1d6c3d9822d0b9a37ac86784211bc20dec1c6858f24e2374265ac33d19a6022c0cb80e101be0364069805d0d2608dc01881b3038610846958deb042e00ec2318917018e16342c7871b1bc2209493b4b2ba52a425c0cb805d08d232d48f191ed0116031c38f88150f664a9466e80df23762cac10c82171a1d46ee06f80d323752cae234819700ba022c063871f102a1d2c38d88250ed61a6c35081ab06ea07f416a92a70d822cac67a84e3250d4a9e06f80d31aba35ec119917184720a92595c08b08d21a4c3488b2b22e2138c6c251e3867a4a9c6584cb588d24a5419e819701c2034c02e869325560c2465b8cb5233e32ec68980c70b9a433c210871f23c633241bd838d102a331c3d99270996b0cf40cb80e101be0364069805d046e49749298031036630dc65a8089006e085c06389170e3616342c78825199249de3839276a557) (ReplayFast.packedGroup 6 0x30fc65e8293077a0f8430b8df2a4df100c13a808b03360174063871f102a1ecc38e88270eb61cdc6e08a07187e32f28dad1b50c3237ba8dac40304ea022c0cd805d018e1c7c40a87b30e3a209c3ad87371b82281c61f8cbd050a34fe96b83bc997b01743488c8f077a0f141f0858d0c223802647c46f08fa37e261fc05d187d100e0cd8dc101161a4c20183ff012e433c23a841d0842108c018838d191e337c91f833d046e08d413f8239197a450c6a08d811b8a117410c803d23ea46d496f4cbd8d26433c23384591baa147c95b803d249e027a647c69308ea025c210838d06f6009401890cf06560174647923f067a08dc65a827f018e1c6c38f8825102a1c1c3d992b7197a4b846a04cbd80ba0ef41e283db0b1e34fa647c6930d2202dc23a85450a8e025c210838d06f6107421183ff00ba1bcc6b08c8f07b61ebc3d98825102a1f0438f8487018e35a41348cbd24f1100e96a840308c633d2201d2d504fa066c6e0808b00ba031c38f88150f661cac20192551ace448c8b8cd630982324c085813d02b635b2891d2550706323e02e83bd07c235b261fc3df0779100e96a827d033637049658403187e37040cd808b19ba025413e805d018e1c7c40a872b0e3620943b5832b2586036c97084c1192e086464791710469323e38f88150e961c6c412870700ba00c40d981c303fe07f42c682d72246323c1ea92be992f01749378d8d192e056c0a052e1812a1c7c40a874b0e3620943b5870704fa02dc02e8d8104324b7c11c8235005a06cc0e181fd1a3a0b5416b927b194205540a952df84fa0a92961c095016e1a7c34986910d3608cc11c92c308f2151461b8560a5871c6c412876b04fa360410c82a4987f09f4045819b00ba031c38f88150e961ecc1dd8c3f1a8a47946c2821903fe004c1e24c3f81160174063871f102a1ecc1c18c3f25860ef296ec0950e362094383805d046e070c684803b043601dc961c3e11a9930fe1c1805d018e1c7c40a87b32585100e04a808b00ba031c6e080b704fe494c92e8233046e08e401181b3187e4b6c2018dd6a5b71a7c34986910d3611e42a280e525b303fc2b044038e3a209c377871b104a1c4c045805d1a3a315401d8402987f022c02e80c70e3a209c3778c3f00764b646a2838302f14b6602e858f042e245a61fc71d104e1bbc045805d1a4230fc1c1803702f14b2e13e808b03360174063871f102a1ecc6b38d3125b2358c26092caa5b301748e452d59b8245a4195864f0c8635cc6f78095247e354c96a91a1080e13041828caf05ae05ec53052d59ae6025491f8d53065632d40cd808b00ba031c38f88150f664b546f184c122ae32ba96ac38325aa4b5e1f08e00a5ab01741de52d38e3e20543a5871b104a1c1c6b98095247e354c1958cb5016e0174648827f042e06d493d823703fa0554011802d05aa0b5c0a98caea2d31a4423e916923db0a3c495516988fa066c30c92cd23da4b4426092c91a6235b46ab8c9302b6086416b9168a5a34b446eb84570c2e376a968c45f08b24b3e30b8de4a59b09bc13c8d34a3db186423e819b0116017434880c70e3e20543d9874b23da4b346b192b505164512966c47d0336022c26092c91a624b2e8ab8c92a5931a44145859d0c214ad602e8d411ac6360404a828b046e08640d981fea3db1a4423e805d19ea0e0c1e283bd0b1a0f84308828b1ad9455e08582d72355374670191ed04ee119c045805d0372455c2c792c9122d17de2fb808b03360c6c6e845f781d203c42fb4dd19c0609dc34990cf1bc2119c04b805d018e1c6c41287131ba236448db8df522c611ac6238c609ba31a4c8678dd11c063784233827700ba031c38d88250e3e20543d992cb00d21c84403879b0e3a209c3ad87c1016e0a046638df5256a49cc2c6820d042206cc16a822d0bea0cfa95ac0970d260dec95a52cb9c063784233805d1a9e163c1e152c9843236426e8c693219e37841ed83df1ba242346fa52c79a9e380c32586431bc216ac962c58f15f9497613f925ca3db353c8f691969b8337046805157816e1a44141915706a94b0e2c783c488071c8c2018178988f08f462352c19b7246546d34c47988e1c8a95fc03b00ed4af66d9835506ca367a95dc0b70d2234de69d8d3706a948a616a8356998f025c349846b01fe331c210517586ae0bdc2674d3786ca34da8a3c72b016e1a441ab82d522ea324c8a38d5a9b83190c3498dc1219e48a295cc69b0d3a189a95bc05d1aa6378c6ca8dd5043200f41ed8076a56b107c21184888e4700dc04f4601818e1c8c3ec88090c014ace236922aa56301748a782191b460d946c24cbd812e11dc3498cbca55f08644db519d88ae01741c1919ca4e701748cec3df077d26de4db914ea2af0d946d6417982f20052184c05d247e08dc6a781c304f20c246954197832e031a84bc8250f821222676c69319d937062718cf499db025c65ec421004a32f261bc095046e008c61b4cbd8d26025c65e841c986f1a8434e8095046608dc07281c3186d333e00883bc998f00940724cbd893e039261bc0f904cd0cf604a828b046e00c4349847708410c2606382170076065e38f920700ed02de19e819701de03a407880b7197a30dc66791630c360c223b0d1d51b02186c6ed45f798c2458c6fa451f98ca458c6fc40b7832e03bc2fb8ce3198e065c0748c3b01e2)))) (q (q (ReplayFast.packedGroup 6 0x5dc116808b00ba2634063871b0e3e209440a87070f660ef41bd800707064a0403b8d85043235124c6c13d02fa338c4c691b7852233a24c6c6910c2216d430b898d0432352256ec28f15b9368e0bb86931b821a4405b822d0a8a151c09e91b715b30f7c22c805d15ba0a443e083bd06f60e0c9408db682ef0eec3498dc10d2202dc1168545027a022c02e86430c9a05dc6f4828115b2368c68291a1251209dc96080c7257648a46db52c182ea1a448f58ce9257b0bdc1ab52bb87060a0403480b700ba1a7c34d871f102a1ecc1e2858d041a00a496c91d4a513495434886430c9a3574914c35705ee132a6d1c61b25812b660bb80b70d263704348822d0a8a37a467a805d045a37043498691016e15142a383df08b22b6256ec4590d2218442c68adc82ef08b430c8d0508ce022c05b8da3245201746a687b3102a1c7c0bb80c69a9b119c1dd805d1a9a0dec1c1928123ca34fc1e152818d2649be04b8420a4531a44134827704f632d41aa8d311a920d9404a80ff23db45040724d4d88ce01741de83c507c2163c6a64da38c3234146d1917d8b1e33726d1c05d045a37043498691016e15142a386191a0a0f7c2338add8f820f0a56cc383077a1f063d788250f821232116cdc10d361a74237847d0c4e02dc34880e3027a370423c92bd1b8211f4237869b0d3a189c05b869101c604f46e0846f045a36e41aa83651b4d08b66e0847d08de1a6c34e822d0c4d1d1e1ef805d15b908b609e8dc108ea2b641168db7232a368a116c17b15b2370423e8d050e8e09dc1ef845501c60374045805d070617348f6820d036608b48be875ca3db0f7c2da8ac89a6f031c38f88150f660f7c56ec38307792b6609e8dc10e8e11d407180b70d222b6456e8db706aa0d946d14add9b8211f432184790c9616ac09e8d0501c602dc34885cd15fa163c69b4ad9827a370423e8d050e8e09dc23a845501c6022c05b805d0d2205f4063871f102a1ecc3a592bb0372163c8ce8203245236da3a3cdc108fa11bc34d869d0e8e189a56bc27104f634d23a3c13d0e8e49549448d5c8e8f04f46e0847d1a0a11d423c846f01c6035c05b864b0c8616ac0bd8ad70e8e06f634f869d013210ac22781bc95af1a446b38db704660ad41aa41bd8d222b6456e85f515ad04f66e080b70c9e190c195813d01ce03bc07480f119c61d1c18d8c3b012206f428f91d523ea33d46788cdd098218641828c8b1a0a421e16b8ac78b9a298228fc46f08f2376a0dec13d01d203c461d809101de338c3a3831b01ce02dc03686930c96190c1dd81bd23aa1864843851f0b56458c20e8d490876163c89c83fd158d4756034828101c906f66e084750379421e1dd864b0c8618642d58cf51a0a33742e692c48e8f337c92e8c3a8dd7317492e8d68880735cc92e8c64837b04f407880e901de02e46e0805d08de323c6f28d8918ba0e0c92e8d69063617340bc88270f620ef4037899682f31cdc3ad87bb037904f609e817908051646348845d23da450a201c693250105e60bc8dc10d2204f423a840308ce116468291ed090f025c349847508420e341bd802f004a1a4405b8545083a186424d8275011602dc02e8d491b12372c0dc8219007a0f6c03b8707104a1bac3a38015229e041c08582d5190232a40a981631b4d05e63498dc10d2202dc09e84750a8a151c04b8421071a0dec20e8423219e100c13a819b01160174063871b0e3e209440a87130f821ecc2c88dc5007a05e466e8de91b02121c8fa823d013d121e1f284869bd3025c3498421071a009420e869d0502331c07280f7215105e609e80970d26370423a8421071a433c1bd840304ea022c0cd805d018e1c7c40a87b30b22371401e871d104e1bbc0dc81788b23017489c83bc827b04f467a4401851e475209ecdc1080604f42c886930d2202dc22a85450636118c22b8401080e2b648438de9093637e26f4c28f1bd1421e195864f0c8649bc30c91a1210e354c26082d7060a2982937c32b0d42193c321869b19e213041828a6d06ea2af26f4c6910c22126c2ce8dda8b230eec22f8459259e468209ec40304ea066c6e0808b00ba031c38e871f104e205439b875b0f761cac2c8926f037a375c2608ca5021604f40ad8de8a4df164420182750116066c02e80c70e3e20543958dc1187e49e495f8cdd24de37cc6eb84c119494afe34891eca4f30174843810b027a056c700526f8d26370434880b7187e15142a3840304ea022c0cd805d018e1c74413875b0e3620943e0831b0a3233740dc822d080a37cc843848b0c2e46d68ef8ca8a2af01742c689170432478a843cde3098232ba6f9c19b0116455a61fc47908fa378a2c8c40304ea022c0cd805d018e1c7c40a87b30e3a209c3dd875b0e6e0c6c6e085190d0e16440de8d3f187e0ef269fc3e11bd130fe3ad808b00260e1411685090b86421a0dec31b04ea066c04586870d22139426f8a070b9a06f23fec6bd210916466e086910b221ff46f7847d23d91ff620182750116066c02e80c70e3e20543d9871d104e1d6c39b8a0724de0a3c69f4591a36a100c13a808b03360174063871f102a1d2c38e88270eb60c6c6e085190d0e1a4461f8d451b0a06e410c822d044e472c2ef85690ba216443fe882d10761b0c4cd4c3f880609d4045819b00ba031c38f88150f661c74413875b0e6e088c1958dc1140e) (ReplayFast.packedGroup 6 0x11d46d98d051b6e163c1c1919d18c226363d88857904e1eea1bdc37b108f116422e84570c32450a1bdc30908fe02dc34f86930d221a6c1bd885a8f73025413f80e48e8f025c20e46f380ba0f7c37e437b83360c24045805d08f211f423a8cb5018e1c7c40a87b306f635043a38d4486f7022c0cd805d018e1c7441387bb0eb61c6c412871308ea11e407180d7027a0dec1ef8c3f1bae211c207840b0b9a001c42b437b8116066c02e80c70e3a209c3dd875b0e6e1c6c412870708fa11e423a813d06f6375c42387b908150dee045819b00ba031c38f88150f661c744138737027a0dec18d86ed999e05fa1bdc08b03360174063871f102a1ecc96992cb0b1e494c560919d042e3482184c47f027a022c02e86930dda148c1848dbf1a7636cc0ce90cf1b6e186465a8d05018e1c6c38e8825104e1c1c3dd8c6122be0dea291c69308b6115c8de430986121bb409e80b70c3232d46e08cdd0d26433c045819b00ba031c38e88270f7604f4348852307d228fc379831b15ee263470046f38e42201c3eb871d104e1eec0cd813d01161bcc9694a3f8116066c02e80c70e42201c3eb871d104e1cdc09e801102fe0c6c68e92d28a471a4c867871d104e1eec09e808b0d2228fc291831b15ee34144c6d2851701148e34990cf00d61c8440387d70e3a209c3dd819b027a022c05b92d3131a1b0429185491b7a35b26e0c6930d2237846f186c115ee23cc18d8d631b7b09fc04a823319fb0adc07243098dda04f4045805d0d261a1c34880d701c611541848dbf1b660674867847b1b6e32d468280c70e361c7441288270e261cdc3ad87bb18c2001c0088013070e0e240bf8cfd1aba0c742e68bd70452103c35d85e51b47109c8424cfda4ba08cc62682390856027a630d28508163574215925d18990dee34990cf1b6e017434f869d06f6001c1bf80771b62085c68b83ed0b12016c923844f07652e063608dea8de711fc34f86930d221a744c686c10a46120c2058b810de64974227498d9bd635bc205925d08563182184c6ed00ba04f44c684550116066c65a80c71886265439088070fae33f418483e90336115468ec5251bf9310e38e88270eb61cdc0cd808b22864b4c5038c4299fb066c22a8ced9a9e14946a94309947e0c22621c71d104e1eec22a80d101ae04f404591430816108c212842b1baa319402a80aa86131a4c8678721100e1f5c38e88270f7604f418492d306360f2c56243098336115407180d7027a022c29283091bd64a146b74a3f8e3a209c39b871b104a1c1c0cd813d01160174003801100ee05fc10b831b24f9265609e86930d2237846a08de30d822bdc18d8d6324a6347410b89d8931b066c22a80e301ae022c23b847b1bae350413c80c70e361c7441288270e261cdc3ad87bb108e102c0038a0710af358c92e823318aa08e404f484784f2034406b808b084610942158dc518aa497402a8d63253202b23dcc19b011601740038a0700ee358c10b92531a391bb6045805d08b20f7c3768619196a211c6df819d0f71211e3768619196a0f7c22c808b00ba066c3dcc0c70e3e20543d986fc8ee734c492e8c428dfb0eec1de83c306f60e0c94091e51bdd1bb61ef8459011601743768dbf1a76067430c8d05196a163c37e4719989a49746ae46ed88b2022c02e819b0dda32d4063871f102a1ecc38e88270e6e066c1ef8459027a022c02e83bd078600440bf831b22fa4b4a376c4770336038c06b83df08b2022c02e822d018e09d413c8cf51a620e0c92e8233077a310c11c87b908561c64391422d80ba1c7c40a87b3077a05de1c18cf4827b02dc3488dc1027a05dc07380ef01d203c46748ce318760a0c1aa809119f20d9423791ec82ef1a4411686ed108e05dc146892b232d05de42386ed24aa05dc116813d0d2636cc6bd90cf08022cac8ed8772908f1bb43498dc10d2202dc116854500da0a0442b919506ae0bdc4c680ff19fa05c48ea817b108d215e14a822d02ee1bb44ca82810ec202dc3498dc10d2215146f4813d23b6368a376c1771b8205d40368dbd0be633b48db8ad719e213048f591c719fa480c95085f301160174063871b0e3e209440a87070e56215c1448ce304321bb4039928d1925215e05b8a3f10ae338a8dbcced02ee370434880b70c9e190c141835506ae0d9418084c119e133b66de85f302ee04f43498db319da433c8ed4dbd932a05dc1168d050c3236f46e58d491b1209b41004dcb8c2e34126dec13d19d1368e94e8772932b11fc6e080b7045a2652676ccb50ee5265634986910a8a263634f869b0ac11dce0bb8dc1027a022c02e83c19b66130464e8dbd021606640ad9176840302dc02e869105220d541ab861106b20b542c6859d23c6350410c820082ef08b409e817707824afc8cb8ce88843001c1de43c182ee0eec116808b00ba192c32183c11a0a16ac2338d4d15ae1ecc40a871f018e05f46718cdd0b1e08644ca43c19b4605dc34980b7045a04f495d898d08be0f041f083db1a7e36f404b842105220e346768dca878308b40bb8da3027a46dc95d80b700ba1a44308858d0c2e36e46a48d8924520d5410c83c106b21dca95dc6171a9209b46c4498d9b4605dc34880b7045a04f402e898d07c236f414883550c220d642c68617245235246c483c504321dce3dc82a90f3a1dca914c37b07064a046f2498d9b46)) (q (ReplayFast.packedGroup 6 0xf04214cd5d1b72341466387bd1b6d0f06045805d018e14641c3813d0d261a444ca831b15ee1b041e0437b81161a4c343869108ee11c46f28db91ad20e0c13a831b018e2bcc57b871d0b92173c35f88270e6e1eec1bd817e870f0c2414080b7070e0e260cd92c0870f10a41c38309016e1a44140835705ee0b548ca838924aa1aec682840119e110a61c38309016e1a441c4808b00ba1a4c1ef84290f8228fc6828dd104ee15140638547213528fe8ca8a3f1b591f061c383bb061202dc348828106ae0bdc321864d0a32133a1c3c38906120a04034813d011602dc02e86930f824a74063871f102a1cac1c392bf15ba34146df8db3219e4b6c20e8db695bb0a0492a8069027a02dc34986910786151493c8de915ba0c6c579888d0b9a4b6c6eb4add80ba45c21e1c6931bc235bc70190cf06364a8c6f54387811601741c4830905021f0494e80c70e3a209c3dd9255027a1a4c34386910c320f0c6ae8d051b66433c1c38db68f830e241849255027a022c05b805d0d261a441ef87c10c324944063871d104e1eec4ee8d5d1a0a36fc3de85451bd236da4eec71f102a1ecc38e88270f761cdc1849255027a022c05b805d0d261a442fb85451bd20ef454f801113b917de09e808b1c0635bc2fb87bd1bd528fe1ef80b700ba1a4c34885450a8e2b723e0c38906120a0492a8069027a022c02e86930c324944063871d104e1eec1e18d5d1a0a1ef46db809724710f0e1849255027a1a4c3488d050d822bdc18d8cde87130c241409255016e1a441c4832b06ae465496082d505ee0f0c2138d050d77022c02e8d5b04ee031c38f88150e56326c6d59242884f11ec6cf43c387120c2405b869105020d5c17b82d506564b0492a808b00ba0f7c1e18d0524ee109c23a842904ee031c38f88150f661cac35d47bd87064a1235dc3bd00220e0c0a18ca488530c248ca92a4884f37446b743c38c9a0e2418480b70d220a041ab82f70c860eec23e84ce87130f0c1c4819b11e611e46d9438987860c2492a87c124a204f4045805d0d261a1c34880c70e3a209c3dd87bd1aba36cc68290cf08f236dc6df83878b9a31845798bd7081e0e1c1c4831d0d76109c21490848f7b0c2492a87c124a2022c02e80c70e42201c3eb83c3027a1a4c3488c430a4a1ef418d8af315ee17342fa8af10b46378423a8dd68f7b35bc23c8d6287871f04184813d011601741ef8a3f033606644798d05193a11d46db838318c21ef440a87b3078528fe18492550f82494409e808b00ba031c51f871d104e1eec5c08dbf1a0a11d46db838318c12e0618492550f824944045805d018e1c84403879b0e3e20543d9871d104e1d6c39b8a3f01a20a04034813d15820c6c0bf8011001e49cc113858d04720cea560d2551ade11d454fc71f102a1ecc92a91231acd28fe1ef87c10612022c02e80c70e3e20543d98a3f24ee0f0e1e18d98947f022c02e80c70e3a209c39b871b104a1c1c1ef80d106120a04034813d0d261a444ca831b15ee344c0bf86c11baa040c001810700ea32140aa812f80b204ba4cac721100e1f5c09e852525a50f0e140806905da08442c683c28f830c2492a813d0116017434986870d2211f423b847b11e61f046d98d631bc2375c18d827515e62bdc06385c90b9e1afc38e88270e6e1d6c3dd817f140e0dee1bd840a91e7066c0ce8dbe8f83022c02e88f3018e1f044ca82751b31265618492550f82356a479c477108f0f7c11647c188f611f4184828100d2190c326860504220bb426741778e3e20543d9817724e51ee630d8da68e4b02dc3488724861302dc34883090e4b0a0c1aa836519cd1bf68d980c68de70674680441d8d26025494d88ee86130c2420e86251b711076184813d016e1a4c32786430d221bcc37e8619083a33c486784c1060a4a7c68291fd05ae2a7c2fc8a9a883b1a4c22a8691016e151409e81750776119c8d08df9012e1074663908d092e09fc89c926915891bf622a86930c3247dc701846708c649c46e046f399ba1bcc18487250336022c02e8619196a031c38f88150f661cac37e8d4d1be633c42608c8a8dfb017493c92d70df91c9609e86930c96190c34880d701c611bc23c847d08ea323c28f8d491bca16ac2c78bd115e22f4c2e6833325962c9415a82328de70c2409e80b70d261a4437986190e4a353c6a48d530d8203fc57b88f311ea039418d92648e4b066c045805d06121bcc30c8cb5018e1c8440387d7027a1a4c34887c10776433c42387b906362bcc3928af68f7301ac05b89951bea35bc07f87b8932b066c09e8524908f066c045805d018e1c7441387bb0eb61cdc09e86931bf24b4c8a180ff063606e4503840b111a089c211809d047202bc63247c1827a02dc349864b0c861a442d58dc11a0a163c4758af117a60c6c3608dbd1add1bce0cd8309027a022c02e86930d22035c0718619196a031c38d88250e0e1bcc4ca846d1bea35246fc86c115ee0c6c6b49253046e349400e802d24f60554094812d19011bce0cd808b00ba031c39088070fae04f43258643077616ac676819b01160174063871f102a1d2c07180d7027a1a4c34883c10b1e2bc45e9831b066e1b046b791cd04050f069598df886f7143c087810d21090c26423837b1a760c2404580b700ba1a4c3488a3f0a8a18642a38cb507820f7c3e086f2947f04f4045847908fa) (q (ReplayFast.packedGroup 6 0x3632210cd951b1210842378d4c84030c2408686171b110436184813d0d26193c321810d08aa031422c845d08ae148c8a185910402173c28f90cf098236dc6a286bb22d1147e22e845908ae450c09e86931a8236cc6eb8219067a147c66f46bb860a329418d82d714b517de10c851e8b9f1a4c8df410d88fe0c2434d869d021a189a213c21924050dee045805d018e1c7441387bb027a00d40038005006e102c0bb8c65084608e4058417781160174063871f102a1d2c09e8219229a07f416a9286821f130464b410d82ee02dc348810d05220d5c08792bf05d2109a087c309021e0dec100919904da4b246a0437b816e1a44148835705aa022c02e847d08f635046f0821904da067490e80c7242a358a087cd8108f64b2420082010bee355a086c177061204f4045805d0d261a1c34886bb06f6495495f8b2b08fa11dc23d88f31bae37846d98d63018e0c6c38e8af315ee209c2e485cf0d7e1cdc3ad87bb140e05fc205810f021a368a1bdc17706f6066c0cc88f31b66130464e437b82ee1aec376830901160174348837b1b6634ec964821904da35740dc91570c220354067914b047208f4863437b82ee1aec2f98309027a022c02e86930d0e1a4413780c70e3a209c39b837b06362bcc57b817f001e043c086870b15e215a4332859322d61fca385c59d22ae35021bdc309011601740bb86bb04de031c38f88150e961bb43858d6306f601ac2ce83d507ca0f4c1c58d608e171a4414592c90c22163495a46ed827a022c02e80d701c611f423d88f31a8236cc13c8219018e1c6c38f8825102a1dac3a5914b055208e4943823305aa453c6b146bb8be60c2409e808b00ba1a4c34386911af636040cd90cf08f64b246c284011aae495c69a92cd03722bcc57b9157018e173c578871d0cca209c2c987370fe605fc416810f021a20420bbc47f06121a6c34e81770c4d10861dd86430c9616ac34986911af634d46ca8d9105571b042c78bd282ef0aac1ef813d0d261a1c34885f302ee0cac14886110b6a16cc5ad907516b105de15592bf016e1a4c3488177033623cc2a2854715b105de1ef8309011601740bb928f018e1c6c38e871f104a209c40a87070e6e1ecc11686bb063634ec10c842100ed1aee09e808b00ba1a4c562817f000601dc03a85bd219a2bd2116c08b00ba0c2494780c70e3e20543d9871d104e1cdc111813d24ae1bb20bbc309045a05dc966826d1a7505de11682ab07be022c02e8691018e0dec19e828b228a05da1bdc08b00ba031c38f88150e961c7441387370e3620943b58707027a34c46ae821900ee000c002817f03fa0cb4154422d861235ec6ab833d04590aae23f83090d361a7431382ab01c602dc348847d06f623cc95e91a286f711f415580e3077602dc32186910c9a45d423b8309011601741bd928f108e031a1bdc477055649541ef837a855711fc184869b0d3a0aac31345f995ae3412155c0e3061202dc02e869108fa0aac060819d11e6353c6c8835506ae08641ac82d5070e26dc6b7438781c6035c11b8233036608e48c642ab86120aac1118387233217de1398d34870f0aac05b869101c60e1c1ab82d506aa11dc045805d018e1c7c40a874b0bee4ac46a245f78116017469b42ab81c602dc348838706aa0d6423b80d707be0c24045805d0bee08dc11981c3047217e435d826d1a1200ec10d80770e1620543b782aa8d77038c184805d1a6a361468783830076085c03b8707104a1ebc1de45f981c6035c05b869106aa0d642fb8233047211dc02e80c70e3e20543d9874b0bf244f48a6858d043246746a245f9816e1a44071835705aa035c69a8d0f042e470a2fbc05d1aae34c4136821924e9147e18d8990870f11dc07180d707be0c24045805d0a3e0e1c11b81c3045a34ec6bd8d1704da086401d8196845b0f7c184808b00ba4b34116451f88ee0f7c184808b00ba4a3c116438788ee0dee184808b00ba355c6ae826f045b08b40634309827a02dc3498691052a0c24034828106f611541c3851f0ec247dc6828463071203fc07288f50bf223ba28fc38708aa0a041dd845f08ca0e24663861b23410e2634986911bea37946f48544870f1154349869108b2117422b8523228615142008de91bad0dee1848281016e0e241c38309050249540348295027a02dc349837b0a3e1d846828cdf19f203fc66380e5243623ba28fccf908da33c2214c51f085217dc35d87c10f720f0a3e0cdb908da36ca3dcc6930d220c6c3608af68d7710a46fc846d1bc517de6b4846d1ac510a6238847b1bb50dee1c383090502022c05b869107760dec1958357232a0b543dc8d050852042c944827723550f061e080c688530dec18480b70d220a041ab82f7070e495409e808b00ba32a46498cc704ee329406387bd0783215c38e437b870e0c241409255027a022c05b805d0d261a441bd861924a2031c38e871f104e20543dd87b308520f044ee85f70a8a37a454f8d3f07061ef465e43c181160174184925505020e1c1bd861924a2031c034813d016e1a4c348899506362bdc44686c101ca03fc6fc437b870e0c2492a808b00ba0dec1e09251018e1aec6dc846f1b7d1aee38e88270f760e1c1e0830924aa04f40458ac10bee11bc23a8c8f0f7a37921e0c47d08e237d21bdc38706120a0492a813d011602dc02e837b24a2031c38e88270f76) (ReplayFast.packedGroup 6 0x1c1a007c0c7212e1c6a001c00301de338c392800e802334ec68286930c96190c2d58db30b1e2f42007c00301de338c05b813d000603bc07480f1001e1894349864b0c861a446c48db91bf21bac18d87b915e62bdc6fa85cd0bea379457890cf08ea0e242d5400f801e186c00180ef19c5003e00180f101d203bc073813d016e1a4c6c48db918ba1bac142831b0122222c072847d08f648aa001c13d016e0c240018455018a043c0078d05232e05dc116846723fa1084941821902fd003e30b8309021a000c087800f08aa030c09e808b0d26362495f8d49043244a44c8822513a9003e2f98455016e00446e5800e821f000c09e86930d22043c1bd92ad00060dec34991db1a0a433c2338cf086f7185c087800308aa043409e86930c9e190c6dc92bf063635241bd8ddb219e379423091b523be0b5c1828a5a86f7000c22a92bf021a117c2328de5090e37d2150d2872521043e001810f252d08b6001810d0d2637e4233846319e2433c6f24177a3823652087c00319be115419e92c925a100466c48d57051630da001c309027a043c00180111a0a465c2fc8177084e05fe02e806d0d26192c3218691132227644ea85f5044a173490589d282ef0c24001810f021a02dc00781770842337a0bbc10d021e000c00783090022465c2fc808b00ba11bc0bb86f3018d05de05b86910006038c1ab82d506aa0d64086810f001e11b423783090022465c2fc871f102a451c0bb851f1a8105de02e8219070d003e6b48289001d0046001810f021a02dc348829106ae004413581770c2e0b540458d4905ee32a40858199235505de087801104d602dc348800305220d5c16a835506b20174957401180060a44087810d0c2e003e05b869106ae0b541aa835900ba35a404a923f03e608dc6a4823903660864136918c8007043c0868309027a022c02e86930402000c92a8b2b018e1c7441387370eb61eec0bb822d0022003c6dc8d051b66433c6db841d0b9a4a142078013084608a411c823d189a03e4057400f88522cac100808b0d260c6c579888d02fe4ae400781070216089c11c823d047647d415092ab0f7217341e184c11bad00461168177021a0804045805d021e0c2400192551656031c38e88270f761c6c4128713027a1a4c0088db91a0a1ef46db809722c611ac6238c4c802308b40bb82010116017408783090006495459580c70e3e20543d9871d104e1d6c39b813d0d261a4418d8af315ee22340bf8011001e041c1138239047a08ec95c82a10bea0f12150cc8518ca34b402b8524845b000c92a8d5b000649546ae8201021e0c24595813d0d421a6c116928706ea4a42116d25501160b54176921282ef0434100808b00ba043c184800324aa2cac063871d104e1d6c39b8691051e08b415081771b710a86086813d01161a4c18d888d02fe003c0838227047208f411d86171902317469292bf00ae0344054422d851e49543488d6902ef11c44954003821a0804087813d011601743498177196a031c38d871d0e3e209441388150e0e1dac39b875b0f761d2c11682a1000636e46d98d3b1a0a433c10c8db723964a142c6837f212636c2001c13d021a088c2148cb50402022c349831b15e605fc0078227047a47d400191ff1aa5000e100808b027a0c6c0bf800302061a4c445869115ee02dc02e8219229e472c03982d50b2205540a98c6a854308b40868201011601740bb8cb5018e1c6c4128707021e0a846dc8db31a76357410c837b212636c401e91f300ed0dee04a858d0a450a8666e822d0402022c02e8177196a031c38d88250ed6043c184813d0d261a4410c92b919be0254150858d06f627642c8c6930bea2bcc19982a886f7043c10c808b00ba031c38d88250e0e450c6f1837b212601dc6ea83e71c010a8604a80c70e3620943b586fd122e0b540d99287046a08e4150422d8402022c02e8177196a031c38f88150e961c74413875b0e6e1c6c4128707021e0c241dd92b9045a164418d8d3b1a0a08642c791ca8b23190c32585ab061204f404586930d222bcc57b888d02fe2bc400781070bea089c64292b7047208f402c8c650a4b03e4054422d82ee32d4100810f011601741168d3b1aba341410c80950b1e148e48b81b3046a08e48a5422d82ee0804045805d196a031c38f88150f66043c1168d531a62353428fc0e325b908b609e81770c86192c1dd85ab0402022c02e8cb5018e1c7c40a874b0e3620943b5810f043208b404a914b055208e4943823505aa06cc0fe422d87761a4c3488d73242e163c578833717a508060cd8ce882ef05dc30b810f021a04f43498d490bee36e20bbc617021e04346a48d691b7209e404a828b046e08cc0cd81b3047205da087c10d061204f405b86930d22362408782011b2a465c69a822d1b02173c23684211aae17345798bd713aa0c7410b8d7707de2d5c038895912ee2f544c382ce88430a2461b422da32e34d46ca86a10d26192c321869d0776163c2d58bd115e2274c10b822d044617341128d851472458c131422d9aae0a24687410f861204f4045805d1af6066c1008d9504fa031c38e871f0e42209c40a88070e6e1d6c3dd872b0fae08b46c085cf021e49549538d56821f35ec6ca819b027a34d408785251b2108b61848d7b0336022c02e82011b2a09f4063871f102a1ecc086813d084249546ab822d07c2))))) (q (q (q (ReplayFast.packedGroup 6 0xc22011ccf50022043404a828b046e008c00e8691016e03340708611044e08b205bc69d0d4202541458233046e070c13381b30046007405b847d01ca03d411640b799c608b407a80e508e211ec8e78cdd0116066c96681bd0e3e20543a5869b0d420dd4327864302c20c1415084e3016e34ac10a81fc82c3340427183c30555043667a8691021a038406f8611019a03640b0827304590a761f8808082c3193c321810d01b20334070869101be184414e81ad060a185c0b0429d802208b41c382738092089e2da8080821b33d466e869b0d4200441ba810d08e24b3404586930d2201842018545061203e466f831b0372148c116840f080e09cc243829d053e089c3ae88150e961d3c0fe44078c9e190c22f8407083a33c2291c01119c5147e12f80ac890f2af4202849b1569107655e84c1060a29b2139c1b9063601840cd808b04e5103e02480650c9e190c1508305029a466a184c0610336022c350869d04c6337c18d81b919c60c2461d823d01d6280c11384072431102639080c68807004411683870797469402480650d361a841ba864f0c860aac1508305078705948cd43878d421a741318cdf0636338c8d283098d2627fc11e8c3a821b043466e427384e6031a155c6a10c9e190c34d82fd06e20a82086c011045a4b3408680f500c2066c0458cdf063606e40de82738e3a209c3ad8227047246c20deccf908ae031c0798ce2821b1a6c008869f0d261a4434e844f021a1a8434e82630d26337c18d8d0109c62b444ff809d1875043623e885a802332c46748cf5021a004406f80d3037a08dc214822c837b0044327864304e60c1430c810d019a03640de82ab07e20e1c18443898b9a49aa184c64f0c860c140de8cdf063634142e68a6d157a483490f91ac855706f406680d902c201242134273802206b430c810d01be034c116817f085208da0bfccdf1a02138c3dc827282c31a7c34e844f19be0c6c204869314c2296c2028a56821b33a43128cf50c32190c32585ab0c9e0584182817f24ba34140868cdd05ae0f0c18d8c92821b043413ac31b158d06f60018c0d06360e220bfc6430c9616ac6828cdd0d3a1a7c22781bd090e10720b0c0110c32037c06986a10c9e190c34d81ad05560c240b0823704ea0bf41b9817da34a0a820b0c17f1add00460018011012a09fc11b816117fa10a4008809504fe08dc011800302c22ff407d80e50c32335465b8ccd1986497434f864f0c96190c348869d0b5633242c7817d060a321c16b841d155a113c360846f19a505f60b0800317fa004404a827f046e09d466041618022025413f8237000605f460c84290022088c0be871924a6345c01f8d3b00c218648ed8d051b6e022c04a827f046e06cc6d983830b1e058464e810b002a1bbc41387b12389058632180031832004404a827f046e00b4011925d0c9e05820bec08b0c32004404a827f046e008c119823924ba494c0cd8403081e0f2c0be442981f6008c00e842787e602020bec00302fa3092207c0ff08da03921e5c011012a09fc11b80230806007407d80e5079602020bec0031866118c604806102f909d607d82748807066c0458619196a004404a827f046e008c92e864f0c8646842078305084e10842018d45194a379462c80ed1be5100e34e869f24ba113c04a827f046608e411b86430c9616ac8e781b30446100c2148cdd037b1a7434f844f0d220b5c6548c35194210ac0de858f066e2e42214d25d04461a4420e84870ee610a46a4441d8d26107454c44878d22163c6ed8c55085310ac54085f515091076555840514fd100e0458caf1bf2100c6488de302161072213c08b0336190c326840f099d0c6618c87fc881f190c30c91a1239e004404a827f046e00b4011823304724974929864f24561084207816181f609d417e815302c24832210c0ff08de0392155c6430c9616ac00186930d2230246198c21212a0aac617441d870600fc21580ed013e00549458716881f000c0be8c2484eb008c00e920882fb000c6048c29180a2fd413c803f085603b404dd1d9013d0046325864301361864658819b033223cc6db8d3b1aba341464e84c10b9a16ac6d980110b1e05f457e409ba33e09d430c8cb119be026c67440c580960124906409b8c9e190c18280c50d220c6c04d8d45194a37bc03081b902160b5c5328a610bea1cbc101409b8c9e190c18280c506360e2407d809b0813337416b8c8a816f138c65682d71a9d026e18d869310de21c452d8a61080e02dc2e684090216354c0dc8df302861cb440386f50ebe00541138035013608e40548c6487870b5c6508caf016e4b121c4c00318122fec8438c32870f0124040410d9ae61a4c32586430d0e1a446b185ab021a297c54c8aad15560c6427284df0d7a172c2e0908484eb09d4658427384e6380a1bdc6250ac10c2618d86910612173458286c1258d0c2670184e304e509d667a86430c32192c66f8275098216ac1848d3b1b6634142c785cd002205ec57e43098636190c32585ab1a0a173457e8cdd0b1e33c213accf51a02138c67482738f723412116c003180105fe6b9864b0c86358c2d5810d255105de0b0807c818b031413a82731a7503160628d5c821f479c8d38365060102de0878cae800702dc8aa8003196104f69478b2b1aad043e2e68c92821b35cc2c78d30818b09e469840c3a2fe) (ReplayFast.packedGroup 6 0xefe03183be877b018c1de43c580c60f12101c061040507fe03081fe8287017c0a1413f80be04fa0a0c05f028104ee02f813a8817023c2054411811e1042361c6890d850c7e347831e89db1a3427644e98d1a13a239fc68d20ed0c96347832486471a3c19143218d1e0c82362c6890d891b2634486c882ef019c0bb473b903a204a39bc81d0fe91cbe40e87848e5b20743f44687905a1a1a395c82d0e75172e40a85ca8e4b20543a24721904a46ea38fc7a90f4d1c763d487948e371ea43bf47198f521da2385c7a90ead1bf63d487408df71f8c3f046f78fc61f4a37ac7e30f7d1bce3f1873e8de3203440046ef901a1fda376c80d0fd517e641c85f88dd720e43fd46d590721fc2257c79d095d1b4e3ce880a8da31e743ed46cf8f3a1f12366c7d91011164641385908d7f209c3d546bd904e1d0a34cc8350d311aee41986988d0f20ac34c468590621a6231cc82f0d3117e64078638895f1f1c25740158df600522fbc6f70029173e37a80148b971bc400a45918dde00522c5c289046d1496085805f231d148e07a80492311147e348911a8833025c20c40b1812202c2056c0910159082e034820a8837025c20d441f812e107a109c0690425083e034820e841b01a4106421180d2084211bc095046d08c604a8230846702541194235812a08d2280c6910da913fe34886d289fb1a4436744fb8d221b3227cc6910da1139634984fa89bf1a4c27e44878d2613fa238c69309f10f4e03583d282a7019c0a9407f80ca01fa042c065010902ae04880aa8153024405440af812202ba214c65b0b1502060328080883b196434241838126060a0c0c0930301061e0498186881f1a4c280407d87fe01f2203c0032409100e0b192628803013484f43f181fa46e21e5c06920d10f1e0018c328787000c61743a7800630b21c4c00318510e1e0018c2486ef000c610436f8006307219dc00318210c6e0018c0c8613000c60442ab80063012150c00317f10a760018bf48457000c5fe42278bda1ada0dec77b101a1d9a0d9c0ef23d106c6193825e831317c412f417f9d96062c786417d8092019c1e1413d842a0a92091c27900c2066c926914f0e9620543cc410f86ee1aa41b7407d8022193c321807d0312043a03ec01105061a4489f80110c9e190c0919141060204f407d817d012a24d400e814d00f905f609e80110c86193c091830102fe03ec0be417f81f60044321864f060245048d8801103560a0c07d809101ca0124327864b0c9a094c8cd808103a6051401980ab078e0e9c1ce417da28205dc9064179809a43420bbc04b02ed04f6062812380220a0c348836506aa034c06c80cd027a0044141869106ca0d5406680d901a649b434f864f0c961a74326822d02f201248ae92490102059c0e98123006602ac1d38499089105e600882830d220d941aa80cd02f20aea09ed25d126a0074116813d00f905e6350869d04ca0134868813d82ce4832008c011027a06a491b413da2aa0042063c02f076d03160018c148023004465840b983820a3c034859f0419008e01883b6802333a467a8011004608b406280fd00d24292011c02325720044011822d00d20a7405c8471018e031407e86930c861a44326808100fa12842a2814b0995031e147847101fa1a6c350837524aa01a41c38091009203940d8817d00d2052403e40b980220a7414780230d4208b40cd9255027a467c034869f0d3a4afc06b80d108fa0e1c66f82a1009206f438e871f104e205439b875b0f66281c05c8081041a0fe40e084490a3d02e614e82a100d2163405c83d5010102e615583bf19e1008e6748cf50c32004411680c718a20c6c05c80fb24aa494414080690d26190c3268d050b9a2bcc0bc88270f2e201419d85fd00461634106801d00fa053421484ca818f18940089255233e05fc30c822d01f6066c928806906120c6c0d980c708f2109c1f985a3003e0f4a063d1a1018e018c44a85cd1bc506ce18d80fb050201a438e8721104e201c3ad879b06760aec11c822b248206cc0db820d044e01342e68d2c86770c6c07d819b050201a41ac82b5249a0cec16a8227003a48d218cc3cd09950c2692a9251050201a46b98d6908c60c246b184290b460832184c0fb00c60e0c063871f102a1ecc1de925500d20f541eb8081009e3582155c45f08ae376a0bfcce919ea004430c925502fd0a860318cf0853b11ec2004011802232c213ac095210500460088ce882c30a2c30840b780ca0134040402386360e22008ccf5016e037c069869b0d4200441ba80230c9e190c14e81ad060a09d41198161049e33746718d051916336416b821513160a8426f84e50d0e1a4418c8ab084eb193c321830519ba337c6828c8b05ae09d214ec2ab080502de67a869b0022008c966819b0116000c34f86930d2202dc67182ab061233746008d0500ca012407a8ce7079615142b0829d0006300402480650c8619341e184ca87970184950809501c611bc1198cf90472093c0798cd9042a452a18cc5cb0b82295418c8a7086134b340cd808b19ba34149508c3b00c203ac0638df30e3e322c40a84c10f66472467842ab80220aac1e5822c8557058406d80cf045a340427182ab241a012c8b74161812a1a8434e9183046502de34d801100461a741498403045a019405b809101ea0394086c46f0c4d02de66e8011259a)) (q (ReplayFast.packedGroup 6 0x1ac409c8091012a33d4162866318ca098c16e8783221e1b1c167831f0482219a632c8451112338c6788cf502721fa41628097012233b4632878302fe1b1c18f85c911b533d635a86b10122025465e922710c133c601380d302a6320435a86a7220533b633182dc99d31a3c6284cc7804e034c6634ce7a21e47ea671c0d301aa0d3c0138cc782a632040b18fa0918b04e46634845908a32bc4624cd99e0e062c7624ca1911221ec09c8c9d11452116069888901aa21141a78ca102f6024c7ab484581a6222406a88450dd2330c1ab8cd910f1337e871883c99b3024c0bd88e7066e3d5a422c88910f21b9c069802702a6055406a802919b2059410588cb02f6337433182c50272333c1958337108a239c33984f9098213449118c158122024c09581271d62025c043809501263d4c7ae8e371ea23d6c074807503720e0c60a4cdd81263d8266cc17b18c9334e3818822999f198c1628cc782f60c84871878e998714bc2ad4cbd8bbe21fa658c2c121e523d619688f4995f025c0498cad8962121a654c027003204d247ac8a3066e1b7447a4ca5806e01d49278722994322841968878993b198c162832d2201326e336841c992f0c9c15a837899271ad41bc4c918fce1a1c318857a991f19b4371841c9917062c7674c878bc248ca642cebd1ea2062c7804c818122024c635cec51eae062c7834c6581263d52630c2870392083262ec281131931664e289b5074226b262ac6890bbe17d48964c518bbe0894626c82923f20c7a0e8c1cf03a2195a4c6c1c10419104622f8383078a263420847fb87161fea623c41b24de310e2898a3e987f03bc0788fd69877069c0c0431d8d1e0c748b54837906e205a61bd07f0cfd30d625984bf072e195a2bfc5670afd1f4e02d87d2986710ac2128ea4985f0e842029056985b48c48374c29861e1072170c47b09f50b6616c862f05c1102e271840a984b015c0994c2185060aea60ec6fb0d7517fe2e685fe888f025414480e4815b0e2c02a8447015a17bc1db4c1986fe30562c887089823017c8bb4c0d8db613ea604c52f06a1301615983270be202941314c01885217b42f780b097fb038c068820d003a0202595c47316552fee0d38289069d2fe607b80ac97eb437c3d14b818aca15ea5adc6fb108104de37186b6826304dc00d813096af1a6438e832296570e4c1e94afd8e5a1ffa56ec5e70d6d0ee63448684875f0ebc00f83b895b31b7c35b4ad780aa10ec1c683b0958f146c282854c9257176c4954ac586660c8a560c14d156b19e42674ab18cf20bfa555c6e90aad2a7e3729220950b0afc19a82dc94ff1a1437885d494e3044c0c04a6d8cf2053417f4a658c6e0b42530c679029a132252fc51b09d5295e144835494ab1b9c35b4a518ade15b40194a3f89621392503c2af19f9277630580e4936f49141ae49958ce613e24c5c6f10d09261e8fc873892ef1a3c41482c123f20c924acc53909f124d616083249257023c046886e922f48c433e48f38a1a225604580890321222e3c7881b0cf921c623784a501c921be2b385d48a0319cc28047b780c21edc8e9916123ae002c0ff485b803607aa423c6b30d6a112241cc513090d20d602a80aa90671d1c937838d21510efe1df80c300ed20c632d81f0905f03ac2168041013d20b6416902d07ce409a416c3db07c240a2415c0490155209e29b84b108e120960d28119030120762f8845089eb13d40c1455f8ce613f22acc55f0d4e156240ac0fb009e4272409c4b10a22149c238481182e6054a407c0ed008210bc04f41218302454c0908470901b00ec03b4465901a116c232905a901b419c22c905c9017095435b48098a5e155a178c2e705e20e561cb83950cad201e28a8448900b11b41e948018c1213ea3fec1b524f645940fe47fb87da0f4a3fbc067035603923fac36b0d6d1fc633986db0a5e13e23b5c0570ed51fae0d681528fd306ac141836505d60d3a3dec04b0f791f8e2828638850b0a1415d47e181c6129a3edc6dd09f91f660d7834e88430a0c0d784208f8f06bc3e34725836e08a439281e48faf0df41de47d3871e0ed217cc2f905e6195a3e3c291215d1f16160831e8f8303f485347bf859e443c3d0835a8c4342f42e7461d88da129a206c6210c3a1ada12dc25b04b21ada1b3c3670d6d001e390840d0e0e497c03b800707791ef60b391888f571eac1a747bba40e01da3dcc47b0f670e2c1e947af86a20d3c33987ab852213ea3d4c37d077d1e9e11c80a88f3b19cc27d42618332042c900425d84c21acc12e479b87160fb41da479981f21104056479787160ed21c8c6990e3e0d721c7c391071e195a3cad1670a491e1636b90a28eff1b6c339852f09f51dce3c087748e4b1c943ae474d8d761bec2a541438e9a42f40a1476b8222058c096476981f202a2181c67906090bee17d864906051d9e8e883be8137022404d476180c2245a382c6890e09166603585988df3018c37c44c7898e13222d0c3930b411d7e04792848eb71a248f047578d1241d23a7c057219509ce0328272884f01ac213472381121c8a3a5c68f14a11d1634791308e871a2488247418d2642ca03bc05d00ed01ce02e807280eb017403a407980ba01e22ebc68b0bad175634585d48ba71a2c2e945d18d161742275c68d09d5139e34684e683fb01840fe409f8112027a114c08d0451) (q (ReplayFast.packedGroup 6 0x1e9c6f18de104ae01ac677806506ee202c22184451f5a0f947d947a780d603640108e00819736dc03580d9004238046db8da700d604946d880691f2606cc387877104da086407780cb002e1e9a710c3331bd13816221840c9c07085c7e94e01830236ca368c5df122d027e121809e8a43148436887309017036c06587f50576188c40547f586da1fd26fec8230d0537e60da81fc9beb08948354df38e360b4a6f7cdef1cfa0f9c81e4def87c20f6473d4deb8bc6078c16988a90b011ff610b87fc9bd320dc1a94de587b239d26f1c0cb002e02aa6f0c0cb002e02a26edd1ef21e101f603e83869baf3e941ef8fa29b97085c7f04db79b6e372a6eac62f05a1374611c83590651372e6e5806b1e15372e6e583e11e21372e0328e148f6b1ed48e990bd23ae00249004dc58ace176c2bd4dc18ca2191426544f789ee449a6dfcdbf042e086c80786251ff536fe7e18fef043218947ec4dbda21e0b4a6dcc3db208136de010801702691e9e3d382a49b673d6c0c58ec895bb196c56e4db180d6019c79f81571e1536b6222880a9b57197c3614da780d601947234da38666444a6cfc6830bbe48c24d7c9af103136660f091fa8eef1ddc3414d959c2a3646702818b1c6d0efe6c28e7c800b004c00283be9b1b0f7c1f28f2a9b13388c1eb8e209b0b0f7c1f2903c9b0317bc35b47bf857e1efa6bdcfc104363fe26bbc5bd116135ce10a82171ced35be45482ce9ac748b415240dd81ba036403580671ac615126b6c21902ba3c5a6b4ce3302b238726b3c0651c95358e25884ca9ac3056c79e4d5d9e0a055c79e41438286080a6adc3350e860d6c6abc71f1085354e09488489a9f086410b8fce914b1abc4524d4da11e19e41ca46f98df207fa6a4c199033644026a2d0ff06b935061be83d9077934fe0da8d3b84f607fa3ddc7bb0f85231602480f500fd209e85d83d2900311ec1e947638db220023aec67509f9172e2e5875d04511b4e259839b0cad17f62898415104d0a6e07a808080c7018c2c7808f0b9a06e414d81ff0bfa1d4214dc29b04521d8c2fec6d30bf90a6e14d88c50bf934de4db8682893b12742ae4d3588ee0e6c20d4cc38db6330a3e8c6f10fa134c637587749a5b04a44a54d2b80d2083401480e48f9713a43e581909a4b180c33884fa9a4319e432b46f58bc21bd268ec6e92181345e2b385789a2719e426448798cea0d1443c47ed896211c459584ce8deb0e842bc443388661bd43f64d0f8cf21312273c5050a36139a063c01b018d342619a835c9a0b01540584d019fe23ffc2e6900299e30cac28fc6710a3d33b619584fc99cf090c76d4c1d983a1532434c51510d1338e24b8560908b17944224cdd8d0e2064341486390c622244334ccf86561fc2434c5e910d1331e3319232997b206433f4caf85a232a638d88230cf921ae2ee886a9943437c1684c518be613f245dc50f0a1222ea60ac0910032025401481f104c923d6048809504c609742f78c6491df15ec454c6ed0ef522261938091012a0ad4454486390c6222218cc6770631239e04e84051da9231636686809147437c8fd4863914632a443148bf866e1d5a456d0b523f5228e11288da910719f4439cce7103121a604b80910936113a431c09510c621a40c58f0290d3024404a8ebe908b177c45f47e981aa034c0488027012a054c444884510d221cc663835719fa220c3f4830d10ba23c40bd874b03aa076c12e886c910721cc06a80d3111221144348cc706ae1b7467e8673191e220447882c50a1205ec19087930dee220c316866909d2241c28c860309f5220e4448869108a034c4398c8f11020b1406a8cc706ae33f446288f090f700dc03948798dba13e2439cce310d32114444802701a6054c0aa80d50052024c195888310d205ec43c88730ce621ec36b84f9193613040b2816319ba082c45180611dfa38dc7ad83e11829228e0498f5090f7220419688aa90f3211444488790dc61b7443d48799112034c0138153108a220c434817b065621e44408337121a19cc45184fc914b20c413248a38be6220416280d501220254014851f0426241c4848569114622944368327115317ac13148a58bbe089419285d30de21e42451c09501260ad442e88a303ee3daa451c86d044a2422441c02701a6054c6578cfd0d4e21cc43c887b91020cdc4864879861a326a434c8f110f623d41968c9b061a228a430c6850dda15e2422c889108a21a419586a710c2220c43c832b11cd220e35a86a706e9218e04a80931ea521864418889108a21a419585030d4e1a3c439867319fa13f428f8ca10be605ec430832d11522294628886290ff1bc42e94861812a024c430887f044a3d4a441c869108a22244778cbd10e722b4441833310e522b61968337115932f604888450d621ad404a826310d20cac35388e78ce6186427e487990f20cdc4734c65803200a40f84c518ad2177c112898b9316174a5abccd30cfd23be35a86b101220254913486999c6211428186b50d4e2224347802701a6054c09c80d519e20d5c67e8c6502c60de415a886902f6333c43f8861197a2d5a434c68f10f623bc43482c518a1319606980d5111221146718cf106ae31941608cfd0a0604e434786870d321e0c38e832102f633b443d4b57844a2d5a67ec097012633e62588539081d33d6347868698cb22244228ce30d6a) (ReplayFast.packedGroup 6 0x195a910c3ff073e112290fd0e709d14876343883b0d85486e344868b17dd4866343883b0d91485e23a841aa2d314648b452158a3213e28f2d1e50bca177451751e596e2177c50c4303829a0c0a5c2c01d00620ec2521c68b23c9287652185dd0bbe2872521cb850bca290a909c9b103b62852906c68d0d162e7a905c6630cc22a32904cbad09a22d52902cbad09aa254a901c2bf0cc60b6a8fed1fd162947fe14c835aa3fb134458451f7a25e10a2556c65f0cc6198455651f58ade074a8f9c27f046141e641490e720f1202e32d85e7101547b61c6841a94cb299427451eba3d617742ef8a22a3d7293c2f28b92a3d3076c16751e7838e07aa8f2c6890d1a2f5a8f1c1db22c1478634387a106bd477e2f68428a3b704a416951d9871a107a8b8c6d722e1328665086290c6632ba6b7d18f06a52f1e3178d6e970f36f4341497183c607844b84b7f96fe141c2828b8696ff2f1c2858b7ea3ab14342848bc682bf01c40af454b8906152a8e8c1e312dd47363458fa0a39714345984ca1922e18e43178ca09723197c3308b909bb7198c6ed51c983b6276a8bfc12522fd471e287850d170d2e0e286850f1705359e2f38d66a38b2e945148ecb1385470e5d1850716e947062ee85db16d946960f191a49f8317ac7e051bf8a1214345cc46ff8dfe19fa8dec661246546ee2f991b9852a189a8dbd1431775435e86b91068f7f0cd43df4c378bb630dc68b51b59712456c8d551b38bc61a1a4b4c1e303c225a28d8d0b71a2d41b638d906ca34f11ac8d347a38e5a1e8a8d6c05b076946ae2fa86650d8542060ee9080a34f126c3a351778a2a45da8d2c1db1389468e2508558a34307844bd519f8aca1984840519d8ef61bb45c0519b857e19a42fc519992c6272a8cac50d174d463e40c910f059e18d4840518d83c225b28c1c129129145fe45482d2a2fb1c7c4b151038962343a837d10320dd45de24d8556a2eb19dc1e684c4a2e319ac27d516f857e45b68b6877b059d45b62b386ed0af545a627d85f30ba1459e2f98626a2c71a2c9195161857e0b3a6f9cdf30d31443634286f11711287e2ed8a1e9acf00c400f8d66971315a42fa85d094930a548864a219492178c2f08a20949329242f28b88943f177c2ee8a1e9acf0e6c1c68d66a2bf10a42dc83b0a2bb14342878b6aa2af014c05551558a1e2dca8a8c50f1619453e2878b709f43176c7d0514d866a0e428a3c29504bd45162ee85db1715450e330867ea2830754167513f88d611dc313513d88d6106a89cc1e1139144c61c98473083544b623b8610a253176c3435123a5262a1a88dc1e1222b1a2c2b385db220b42dc2bd5103857e26ba4c3cf53130e23ca872c69121c9440685082d1057e297287ac62d21f543963398656a12f425c3c750e3864e04da868c7ff0e5a345a866c6d913293b6e36b8eda9ff30cd47fc50cb81fa02026d8c02f1b61431e32c86e10d6d4306259803290df176c43750bb829a133285ac667066a1b12859c39b24dd42be36e84faa14f19dc26250a58cee16aa65ec68b0ad219848b58cbc99631a3c65850a386660d4c87287c4a13b11dc1458237006249ba7f0cfe11079426e87b86c4a12f206c8835095834a4542846c9af0d05421e3448fa0a10b206c3414dd58d0e18e440c90df1baa19fa841c6d324dd41fe3ba82ce9b7b36f440c5077896a195a55ac4b5029e2ad25f0cbe10a362f5283ac51b1bd141a61af92450cfd419e2ed8b2c95b3196456c505b803e07c282bc6e50ab940f631d86b6a0530f3473e41378cb204da813c05704cd1f7e3ef8682a00724d487a91fa906f20dc33e45d78ad217d42eb4fff81b600ca7fcc9b720dd3fc61d681e908513f8640d83529f830ad46db4fa58c72437c8784fa18d0e48f2458c0cb11613d4606780cd046e00b40c04edb8cd613e275eccfb0a9233fa53fc68b0bb6159c53f4da78d12197c48b4cd5862236a23e5c5090f95018e1358062902306b44084ccd8bce3af2452c6ab114933262588a60813f00fc04f4a5f8a0a297a3afc4630ebd13de0d484f6992f1b9c64b457f8bb615fa65dc3350e8532de07c80aa84e703d4139442781f6109a391c0e90e451d060018740867b022c349808f199a433c664808d1976495465b833d19aa192c3218f509a4b1b7476d459b8b36369a435c5e510d50a6e36c8d248093012414d44f5835213d239ac6d70e693d4e045808d12693d462c785ab11a93cf634786849e1b206c33f4f038a4e155a76dc3450eb93b2e0ee85e317013b2614082109d8b00b400d81f08fb719cc3ed4ebf803600bc1da4ebd8bd20eba758c1c1041d001607780049d4b195418046f981f202ba002c0050df139f633984b10a72131271bc539147d38ce02b81349917322c7b04e038a12251a0a0d16d028138060da827903f920ae07a882a88bb03b422e809a9bc7142488a4de18ae600ca6dbc6e70c4d20062ce88009af735ec10c8e029b63007c0964da78c8a18f4325865103960a041064d4180aa02a235fc3e3085e010422c837d1a821ec435f83a49a77159433f88190fce45ac34a857899df163c69d40cb80ce33bc0658da707c23d026d3c06700ca38b26b3c1eb085133be6db8d6702ae33ba6b3cdb71ace0564677c12500ce01940b5884890171b6435b47a78c8e19541824257820a4802065cda71b6e01ac7d180cb1f36)))) (q (q (ReplayFast.packedGroup 6 0x2f1a8c7d18f0cfd4cfe0778d6300ed4cf622b8488a4030b6c16f819f24014cee32a864909914ce648d84d5145120fe377883ea66f12d426553358a121a1a999c50f210d4b4e2b386ed0de24b4c2bd5079864e0ad483c5331858a14340c8832d0e7247e419050e9a1d213a23b9c6670ee50016136800499bf199c66f8742a28b45145f385e11725173e1bf80470b9d065e02e8196a65f168c3fd446b812a0a1c07243bd88be0e0c1de4119823213da1d2c37d07b20e9220cc0f908d610dc055801f0831497692e87a0a65b48542a6532b8bd6430a994c0ef00ed4386870818ea64f0c4481d5325865a23f2991c467036a1d9a92ec6c711fb0b0419048f9858a0b6a099c1331092005e03380650042005c09a816a8267215447c806700ca008400b815509aa04cc96a48f98cda237a45ac4b10a72133a447c6530c8a0c022fcc68f058217e242ac855111e23f406585bd116923de162832d05b5223e06588b50b7223dc92e88f90cc219fc40c910f1b32223a969d01503aa088c12f525d819616d445a52578a324b4a2e8c5db0ba140562ed925c90171a444054ff18be23fc268bc5db1a2d027e075809e9adb144480a4cef8cde1b8492b47b580be1ed2226c2171ad9112e22686b108951d9e2c7876719dd0ace1f2803d00e90ab615982ad01c94c86025807ea63f19c430784fca63b0754111825ca6371dfc98cc7f10d96156298bcde321c242824dbc9b70cfd27761608129195d182630489dca62b105423853138a661d8a988c349068e03925facbf51bad4c3e5a884d117514c361338265055a08da985c51b0e854c26027913688a3024404b8450a60f024c04b8486a60b053c26592c5099141de958907695631954558530385820ccc3bc4fff81aa3ffa980c6530c8a0bfa966d2cd15214bfe1968778a5fb0b2489352c3a5862cf27fecffd042e39e297dc74700214be62b78ee0a44f19e491352f79ce2189a97ac26504ce0abc11b52f383d6070488b509b8666426c8fd52ed89aa2daa123c225048d457e28c855aa02b149c51f4d5d9aba3912698c225257a34c42e940838676020c14e4fd585824bc27e5c5270ab52bde346868f15ed3f1e31790fa9f8b088c3e24ed59daa3f5411e8fc69dc3179c8af4ce7a022339c7e24edd8d264bb276cced9202a3b8411f8fd89db33b6411d82431db93b6676c823d1f954bc619983208577032406a82baa5df0bf41818316a5db4ac469052eb84fe08ca690c4b11a414ba66b3841a8637038c18d52e7844a0c7a972c299044145e606f9178850b39c4142431b81a20aea041c1f3010608f418d52e3838608d20d2c1a50232054a970c0cf01c6129c31352df834e449a96ec2252005216e016885aa57f4afc57052db8a3237a28afc01d0062457a96ad2d51e214b664e181f7174d4b5e15a8266a5ab3d040ab8e4aa5a7118423252d18dce0ad412f92cf8b160dd2114c5cd04514a06940801087330e6420c411d80ce047486052cd9512134453947798ef20b3a965c14d222e2ac4964c28d04194b1e1488610a58b11e41e952b5a56a294a961cb07065a2aca6ebc33306b92a166eb8e448ee745843b98a84a55744fc3a352a3a5464aaa7dfc03900e9396e18b8303062139460ed90029a9f396c7288d4f1f7d4b060ed821ca57f134456152bd83b647ea95dcb1d06662ba295cc1af09994ade06780cd06a931561998c5485cf0b9c26552b597de089458350778cf241da958c2c725614a6603480db25311e6602a8798a56703841e94e71819e03443084e5b9cb639c2958c2c900654abe23784a6a55b0a3c106511fa23e00425a5c93b09aa2d2a955cabf066e29ba7f1d0011fc6085c741523992a248e45d54323866643ec3c68322829305240b94aff960617d457f4e5b8436085472d52a98cf212d41648656a41348245e052a7829a298426684b307a5052618b8311029205aa88bc679222d47f60a682fa9fef47f458e4e719fee353c738438f85960e3a952cab7066e299a951c3350666298a41ec72f1079045608a81170cad4a86259839ca53f21cc1a950f7a1ee42d294ec6572537046c2654bdf93be07dc5ef529980ce03641aa82faa15b4a1c8e18fe19fc236aa012c017004a019403583b707f920ce25b841a882742b4419841321614a5e50784d712354a4e5a884d7129d4a4626587eb098935be0f18d6e8ba3159c2e8528f8d124a363458bbea51714bc14d518d83c64632404c6db10113bbe7778fe8a43f487c41447198e320922944cd570d894a1e5d0850716e54a1628c905689ff14cc27f52838ad2174a83cc6e706e91f462e887d109d53786345850720f12f1e5e3857a8ae315c46f0527d8c6e13a2840c5670bb6420241bc65f106d49e62f48452a4ef178c2ed8a4ea4eb1b6427c52738db213f2938c6d90eb94346868925ca4db178c2ed8a2ea1df1b64877526ba43e1dd28d0c1e3234147460f091d0a2b749748ad86c8a4d318b439f4f4d82ae3d32932ccbb21ef43dc8b052638bd22b6292ec5670ba545be0f0916ea4af0c2c20e51b18d1646c238cc7190fdd494e0f1916ca4a31a343458bca90ff1a142b3887e97eb2fd4168524d85a61cce8878732a48707dc2ca4a2191de0b3a50fca1f144149061878c9aa47f0144099523989a62d4a91bc5f306561cd291ac7a112c548ae25990e4a45311d43a352278966) (q (ReplayFast.packedGroup 6 0x3069c1802f0036196c1ea83b50c4a37341f28df0816b0b5406080b5033e1ff46dd82e91a950e9632c8cd480434e0c0368021004e18ec31f82b5029631cc1d2814716ae281a639c659062e31ca9ccc14b18e54e0e00d82b7056a4e645ff8427028e4e0a9d1cd4b029631ba9d0c14b18f94e7e615814b17ed4e7632c831118254e668c4939899e710ac679539b98c2317413253998cb20c5c60948a58062007c452536580aa4d929cbc6ad0cb60ebc02d844f071a0ed2627c47f08a6313c6e191310e4610ac6e3539582aa0c5c67245ff84ee17fa277c1a909de454a9c9c0f908864aba9c8c11f03014c8607e93209b2305746c8538f95262bac1968b1e934325a44d0538d81f64e2e0278080a71303ec0424f5d8a1e2dba6f0c5dd1bc1322e6458f1082ff05fc7ae488d8d1a1a3c4464d579aae32ea9c3c091012a1a943548264a70308fc11e8f169e9f0d143f84ebb8a1a0e425fac2c117e9399675d8f4f03163bfa726c50d0d1e47826d9cdb31e15382e7058e4d1c0e08ec7064e4d847a08fc727434f81aa034c431834e9c17382c72682431cc9103e258840e9b7b07846de8352a6ff00c401782caa6c717ac56c516f8d16177428786869073176c8b747618a1a2b8225bc02f096e20e43b08470a5b3143458a52898d2e4d72927c50915bd2bb6284850d15d92c8628685091641472613280f70155469629c879ca1bb0ccc9448dd685870b0c09382d09fd714343434d03866649746eb4ce18a82218c9884cdfa49e1c8a66dc3df1a352d5e2648479099529061f984ca92e317845e347f981e203bc6c34105820a04fa0ddc1b503760b3a381cd230c4a343231ec33315c518d633191ef22c10b764b891c914810b360a6816a855b18d416741b383c21d2a0a5c2cd024a4e040b5806702e6196c31d86590c7e06cc16e814d06221fa44bf8a911516052c26281e10a320ab41958de9152639f4543935f14b10ab64bf865b1516078432c8a910c761abc3518375055a13f454992c114b10b761668125270205ac0b981b305ba18fc31d84c50a3219644e5865b176607840a582bf05aa1fa41888067027218f41958cdf178239f45d0935f15d118f631f863b098a146432c82d50d5e1a8c1ba82ad09fa2f049b18cde855b196c23e82ad03da335a16ec2bf059a04949c0816b05aa19640b983110272198c33f8819102e443c3c082dd0656458483c83d187a2196c7f5896c87a3196c8d241b38c7a0b34092938102d6019c09c817302aa196c35786a30cb20eec9bf814b029a0c443f481b317562e945448663057e1c0c1e88b5705ba0cac86e4703974e4b642b2859705be1c0c3fc41b38cb619649bc846d17fe33fc1f7805d0b7e185c86d829b0b46340c670920919b611a413d80ef0366147410c870710a21c829bfc2cd024a4e04260816a8c7b0b34092938102d61a8c356855b035a158403381730cb618f43578659029a130418887e926fe16fc312861706ea42941468870a7030b34356865b0c761964355863f270233940b284cb07e601242df8c390b46336c9c388150c4a33ac67b845307c610bc59f53879872075435786ab19c2099c121821512d94e069c082cca70b196c02681f1038607b435786ab0092100413153838c7618fc26553818cb618ec31f8ce519ae05940f6804d03e2070c26586af0d560fcc213804904c53fae0f08a2a859b04a4166865912a10b367f5891103c21ab435582cd073e4e044a685b5127613441d083e707c625244a1849b08a609cc61353818cc247c41608928859b24440f09381129a1984166863723e14e0648885b5127613444a484af12a64b04494537f8d5a2a7a7f5c65b1a59030e06183bc9a77178c7f544af8d5a330a00ac381095e0052166c5650cc219fc69d8819059a1f9c2be537d87ce0fa46e441ff84da07fa9bdc0a504cd4de675e8cf6a6ef110441a42b381e20aca9bac5310ab546c62ed91b097db19646af8d3d1b8e370c6e985cd0b1e2fb29b9c6090efd26de33189b6a6e315043b1536fa57e2ba29b6c6590cb64dae51881e317654da62688ba4a6cf013c3cb53658cb61e5a9b1c65915222f0419b8ae8874b052c0b54045808a0e923e8c5dd080a141c3e853618582089419252c183c24a7a921c669248548be91792c089ef044c27b5147865a41ac1ad8223228d33b62f98cec9fd7078c5e34e579cae0f847f5535f82f61d2a9aec1e1178d41de83b80329c5b19cc2a184f899a70cdc33188f919a60d4a47cc1f711f106660cc8e2c9adf197c2f18d6ea6b70d1408753598cf205342654421a2e2108439a53578a3636aa9aac511224d1ac635886b504c54d4e19b82c5063d49a60a6816e9d874d4c76150c9848603ac86448078936201a7acc28b046d23de33481f711ed1b0e28d907321ce49a43614d579aae3422763cf5903163b1a3b3c3d906fa06e42338766a6a7062c7aa535183c2076c4fb534580764d129a7c03b00e94d361f08fd2a697084410682ef03954d26016812ca68f15ac8495345843601ca115c185045500de01b8074a1230b1419047618352060217bc2f705da043a1c7c031005e0e3a370c6e10ac1082e0d6909083930724143820a8027003400987608b37166c62e8428a403017c03082de836317ac0d8462185be480402f8620a687144429484e4a6830a3c108518f829a05c25e3d18f0c56) (ReplayFast.packedGroup 6 0x143c83e82489e8715cc11b4ead82360b2a452cf43114a3ab2263c825098d492642d8e32a4734dfc1ca466f8cde0c2c36f841c85ff0bfc180828d039547661468212a1ff43fc16d416f829a44bc0b792b125e545963a9821e855b078415646858a723322156c6850d321bb438d82aca293178c0f187e7221e0ab6156857aa183210c847c71f1bad21ce4399106a0f72c7449790598616326a7c7c1ed03e217ac933454b8a16152a76ec65b1fe23b727c1d3110f7a18222cfc59f2681183630684fa9e9319848f8438d88ea0e327a2c181030e06a42384f43813222947a182431e913cd604c823d19cd3bde094894c9dc3114c289926f08951eae3d584f88c3b0fbc30e440b88c2102a318c05d043209b48a445798c7218c42bc4eaf822e4302755c52d0ab211b42664ea98bc217745f44ea780a232da750c051015510ce2ee83a10ace10cc37a4e438ce649ca720c5e50bc228da454c1e111520b4a71fce3f1c82390c10b8f8e9c83086c10a8e409c7f3e1471f82191f052f5e02691368e331c642bd4bc5835e147a51ac5e90dca41ea475c5e10bb62df243fc5db10fd23a674d8bd70cc22f1428f8e9b139e3a6c3308bc51d4e3a842ec86631d362a545eb834d069623a442a88eb0cba178c2f08a3516ee1b649b88a0721d60432753ce9b0cc22f149ae8ea18b5a2f0a74dcbd711d61dfa454c8a90af9391635486b526e905be02b804d02dd23ae4758bd78cbe19845e98bd70b5a197c5e7865f13b2176c31781e122d923ae30188ea9c0317c412e82670d6a42742274df788a6113c1c6c38d24dd23ae3308bc50cc2198c54c852f0fe20d3447588ed26e6372625285589ac30ac41064371856a0dc26afcb4b07ca3a6a69fc5ef085133de112935299e714345d542fd8ca6191417e443b88764762187c16b061d336e16b81fc99ab1b2c963400780ba001a078c03d07ca03c2061c0c300ed318e03580e500560f4a0e5c1cb04192ff60408bfd03711ea622c83d70f511ede1408d2a8b530e2c63144bf897e0832009c7b700260f122d2c5a50b52195a623c477188d334610c93288faf0f5c3eb4cc585ae3802655c1d1046d329607793449913168c1064c7383564ae20a1c39507a50026004800b02850a96135823b05491f063e0908e98d30fcc2d18bfd07a5019603280fb01c904f611d813c8f83007c3e04c6387da2002086c6d901ca1824086876296972d2c74883df20b12d2e1eb83db1d411c2691c8b4b09ae13444a445a78e12169c147847b189e0d343084a258bc617845124c5b89aa2e9231ec63d162d2aee5548b37065a2bea535cc5b14d60cdc55d4c5b866a0ccc52e44bf897212fc0e54c4f8b4e4d02625cfa71ac23912620d2a3258530e69528333066a2962619c15b02ba3bda5abc4b109912296452823f04763aba452ceab047a3d12407d339146105460a88d128ffb04a448d47bd8db238b23ddcec31e091e566198f2e8eb31d6479a842d1d511d6621784251d4d1c262d3828f08f61c2436c861081e303c43dd80c08e130a3c2d3847b1c5a18420e6c031039a3b841db402180422ffc3848c690e27052c67d4709856e1ef4672417782ee14969cc8da884ef012c09a41b9803e0f4a05acd27029631b2010c2b50cb2339418b80b500da00840dc8277018e05aa13bc16318d106e615a865919ca0c4418b806d024a0b3205acc3904ee06e411c879501e202d401d80750e121c544078ca50042108c356863f19e633ac09fc38d027d09de15a8659272906e605a865b0cb208e41ea86250c3216fc2c681b918b637dc13b8d470b4637641f08df084ef03a41ea803b0cb6085c0da8d3f0e92462c38a86bd0e0e1c8c0f2927b084604a41d08155075e04c463b41b98cb2196c1ea85bf0c3202d415a80f107d20f7c0dc82770a4a055418b8da88a4b196432d85bf24f6352c2d18ddc84ef0fa41f283d50cb608e438487150e46108c1d78dcc837316340dc8c6318a605542d18c41042e49ec8b28d3e8453016c1db41b98cb20c5c625413f8836485c20f80e10302139205ac2af056a02d40748cd7249230e205ac65b0cb217ac31280b5027e0f5430c85bf0372094c68c8d2326ca336a0dcc1b91a460fa469341b987aa1ab411c824b272e37242298d5f1ba60f7c13b8dc3189e168c89887131a7a371c3ac81b9045104fe05a813f19ae33ac12588a50cb6196415a823900b60edc2118c39272a32920a2c059026904fe1298cd6816b189415782b5047202d2089c0c11a3d031e02881348183109499e40b5807a196466b8cf724920f9461c880f0e2e481c9ca80748047196c00e80228043196c7628cd7270600bc00d865b0182031c1da8499004203c467b40218cb6030400d802f076a008432c82b5016a0c5c1ea831105aa05540889383020604fa060d383056a196405a831105aa008418b8155022604443fe80c1028a331464f8525217a1c34312937d269d1ff607887958c4a33da0a2c2b50cb202d418882d5062e055401081112706040c06083e7027f4d3c3838727027e3222060c2b50cb202d418882d5062e0554010811302224e0c66880c119561e549a740b5804204449c1806d02e204c2010c2b50cb202d418b80211b5104ee0a384ce816b0554010938300da196c7628103056a349c01d83a505aa05140b78cab016a04ec85e870d018201d407886251be1))) (q (ReplayFast.packedGroup 6 0x4fa17fc65305fd04fe2d9813e87270b040f08ea4827f1aa435a84970b7a17f420b866d09620f4c26284cb0a32209465683ff07262c7c96c928f105241cc09f82ad163246d42db8b3287270ffc412839308e22b9c8da8ae488e30ffc239833308e246d43328ba90a1a1c12238cc9b169e2a3482c82eb02622b5c6354393a51e2bac5d682c10a1a43cc1c8812912a641649c7413f934626a48d589a481bb0e4c2de83931a26149c28c847116b604fc258832701ba16745b992ed1286053418c8b91159e2c3433f881720e6368c5ba459d96e62c3485f8ace81bb0e4c24c85b90b3a1ad4689853b0a6e149c28c847116b619e42589307064e1aa435980dd0bb62af45df8fe11bd217cc1998627112e281a06ec5b90932146435486b30b4217cc31380dd140d16867f08bb48b3b0e4c689853b0a6e149c5ad84b10d6a4c1c19386a90d6604cc2ce8499140e189c2da85f3177a176c5d78ae3162e2fac33290dc8b3b16e41c9cd130a6e149c28c847116b619e425886b5260e1aa43598133269e41640a684cb242e32b41c98b2b0b42194c2ce841b1dba4c34313847f106e4d145d94837864e20dc7fb92091c424afa41bc327106e1a5c59b90d7157520de34b8327212e20dc86b8ae08b4312c435786a10b41485e29d85370cf212c435786a127220e542cc42e78cf21abc350921722620b9c369534fa6e6344c29383270d524d3c2db8316a6e7344c293937326ee176c098923b1e214dde0988d2d1e214dce9b7937109a62d342ed8b50a6e32e942ed8ba8a6df252c2ed894ea6cb03ac04d534f99361c247d34ad7918a10dc56b8b4aa68b176c5de53278cf616fa84bcb37176a176c84b82c11609430658c85f5163542fe5978b74a12f1a0c40c8823221e1c7c1678ae71bae07844f64abd8bb62cdc59c8abd25822692833d0971fa9169635786a10b4a0c1231ec63d1769344e23884b10d6a28fc4128d129ff3264c2ed899696b71ad471b425788d2095a597d245220d2aee8338b2e8d9304a44944471827e0c9c55d86c908e22adc56786b51c6e1aa424b85b70b722bac57492bf1ff111c63648abb064e1ad471b8351027e1aa42388b5b066e2c3424b85b70b720c447fb903a96b71ad471b8b1e88e31b2455d83270d6a38dc1a886b3065a11c428c852708e616e42db9209264d11ce8608cba88e312c451f847102ea20943a584c9215613340ea839308e642fc1f684288f3f2d6c65d46c994b21ad471b8a93064e299c19982c109621ad4681835d02ea1e843cf84e50d8e41cc28c8a8f063e170c36444c78b724b3224bc4171026149c2ab8497098d2aee55d8f459516176c5474b3b8a4e45da55dd34f1e8a2aec9b285db268a1ad451f8b3b15c54d9625886b515ce2cec9a284e4a69f0c9c58b907d8bb62c6a59dc667104a05d435a841709621aa435983370e8a1c7442187430d8a14642f98471098e133424c862707da09542294b37966e176c59d4f458d6a38dc7a285db17693d1635a8bbf1c6f12c429c8f451c6d2aee35486af0d6a04fc258907d15762dd283ec327027e2c3409f8a7720fa4d1628c8d56957714e48d2934f15754c3625893070a6e14ec5034cc9906a0972263c4b1098e28fa09fd30d0b6e04fa392c2e306a104fe986813f19921c942dc852726dd332609f930d0bba2ef419387250a32149c29c85b91fee3884904472589621ad451f8471104a1334264839308e616e485f454b84d61c9209fd345261a177409f8cc90b5a0c9c35a86a90d661a0c40c88171042208c88787810df61c7c5738423096247ec0ea854b085214e48d2934f9a6a11c2664c5dd177904fe9a2842309621ad4869813f090d152e850854b1bae27345dd88f702522a4c4a98cc90a32149c88c8bac8a9726745848b19163e04a4669892f14ce332428c85270a962c529a2c5b9261920de1998836957712c429c8e370ce613e487281a7272129ae5358abaa61b178496bc5dd17614b461f78626826704cc06e525387f6189a83ec4b10d6a28fc2388825226213327a2c67319b720942644c478c921904327865519550b862a082e0890f3d1424345ff8cca41f21cdc39b188d09e613c8cda896f118c2ff4417882e12da123c5df048d461e28681908faf11643eb4e9b8a8e3a6a8b6c5532725020e8c38082900f17a4403403781d200da0d8c2b5036111ae034846a9abf17ac6af449d8a2a12728adc67326e1434607c9376a0ab17ac9685053864e4c32822c5eb25e93a962ed916c98531b7c6144e998bb6456a747c5df24a5018e23380629a431a4c6904d5f864e4b5a671c51519c514862ed90d0893b1ba424e42578a42095a1b4c16726410d8e1b183690d6d191e3238ea48c03068c36086009697357c5a583e107ba0f647474d5f9abe41141f383e31d31411682983e91d19357e6af9054877f0efc822533d851a0842979c68f21151f7e26a87df22314b0e7c7826696b72d6c88c48f98cd223e290fc6031a4947f629e87629ac317ac15a8f8f25ad1ea692f87a88f133b2c3d18962840f1e241838d6123f9074e10381d2a16f14240bd921e9b03196c6c046f58aca178485b86f4a48b49146eb51778dca45da95cc34b0eb9418605284129abf357c8304371864e1b9c1b852a38ac20fdc0b5527b83c62e02939c17b17b1432610a90c8a0fb15a42fa85948243048426f4249813a) (q (ReplayFast.packedGroup 6 0x11b4890472982f62e82391c019004e035409a8355190111c6193917308e11c3635a86a90ac214b41438dc10e4634fc1f8816a8d93051495145fd844617f2085c5190a5e042c5d145cf88e614bc2d045c782f61d6a1ccc399174509de06e86a90d6a00dc13b90590ab614bc5218131249e1b242de85b70b66263c5718ae51586159437a88a9159e0e7c1f183d90936201c5958f328b8330cc70a42878d5e1a8425c83ef186a166213bcae904ee0534239852f0d6a1aa42b080dd0d5e1a842e0816b25460a1c2e386531b8215ac6a645c78d6a03743548561050e173c69f4287a49e0a1c2e391cd15cd173e07e8a9f016d170613b84730a5e14b4092814d0d6a1aa42b0867901ba1abc35085c10b9e2a7c323872307a615ac954870c8e47132c6e084b50e1b38cc69f4647805e007c09a45cf8cf2051425a92a9268e132a2e0c2870b82171e5778af90a12421c2ee849b15a917066de89911ff21424843428793362c1457d85db26b909de193831704ed08161028287006607a46648d3e84ef09dc09886c91e09040e33c810284ef0c9c35a8e450b820b240a6816d04ee463a2e0ca6d222e0a34661835489b34b146e041df83be11ca22fceb10525077e06e83270a32077c5898ab7125e0e660bd8129031d09460bd825083bf14bc1938b1f064e0374589850907321aa40ef905901ba14bc5218519064e117c31b8b1d02f6136427585c10d0e25dc41d8dab0b9a2c6a2e0c3270d52077c82c8b1d073214642c883250e3a210c6d585c1163516462e48b1a89b30c9c35481df20b22c74297839901ba290c28c87d50dee1c7442086bb126a36ac2e18b1a88bf0e6435481df20b203742978a430a320c9c58e865f058205ec85b84e90f9e1f5439d871d126a171c58d4399864e2ada0efc15501ba14bc28c8037064e2c7c1cc845f156e151c0ef8a6684a349ac85041df8cf60cdc589889f113a267426c850902f61f24128874b095a12ac0ef81d70b21117e1938310873314bc3548b1f0a62017c8a98ab7162605ec9528f7c86ff1ad4354856084a343a4848410b82f6063a01bc6b50d5200dc2b04107a1320e64265406b829a19e4034806b01b6132c1aa86550605040e2658ab1051a191a033c05b0b121e6a01bc0dd1c8a454c01b8f6080bf30243d740378d6a1aa42ad803700be3bac3c6805f0d52042c0b88173028e031a02fc0370a5a14bc298808b0f1a055406e805f00ba019c7678f110832094412c8255018e43447dd8f971f1a3e7c0818faf036e00ec60c8ca480cf01b406e8327024a041c01c816b00ce053426087e906a2022c7da8fab03363b3c02e841904a2096412a90d101f203941348fbb1f2e3e347cf8faf06fe117c0db80ef22f5017e3c6803700be173c72581651e81173e092878d0d5204e40b5887b021720ac671804880bf055406e870d04c242f402f810b02ce384c12882591cda06dc72c410b9d46094412c8f23036e3c6202fc70d0216017c04585cf02ce1c8a2e7ce13083209648688e9f1cb2173c7484723811605d4645841904b2434479b8f190b9e3cc201bc78d01ba08e401b8fa68e1b1c340b181671c691c3677d81651c5100de04c8175191605540b181671e82392c1308729217a1c543868723006e108c1ea892d1f5e10b41ed8fbb21323ed2496d0d3028921ee0ba8c8a906f03a443d431386263e9a3c6c0dd026211cc2988f110d921d6c0bd91531ec11d6e09489468e0b04a4497459d8856115c04d418f8a12063c39e873921be439c532453b8a322652239c6b50d52156a18cd0e121410636094895081bb1aa435a8fcb01b904fe0c68d0282670cb44db40dd826619e432e832701ba04fc5ad83190d121ad4286882923f211cc61c87050a3228fc0ba88fd156d11ce3448c391d7504fe57081330cf20c9c09f80dd16b619dc18c8bab174e2a2466989c286332eb49468b1f0a1a4e3c1c84133827e0c9c5ad80dd09621ad42ce84e50a3204cc5e08b5b096214ec5d68aeb0d1e143434387a10fba206458f8aeb223211cc904814d063246da29dcb5b0b4214ec5d645a18252254a29dc50d19421354658892c8a6f1a3c19683908267167409986b50962139409f8327163a0c9c06e813f0a321a2467986a90d662eac95d8ae9243217cc67990fd14924bca099c32701ba168496c8da70d6a12c42ce84e50a32037409f832716b61a242d092d90d0e20ec6d585f30eb61e3429d8537260e1aa435984d51fee30e4099892f029a132c50392d08f1b0c9c58a85a18d6a12c42ce84e50a3238843b080dd210d167606e81750b3a14642d08837210e0c9c2868b150ec2368c3c68fd4906f2d6c41b88978a1a2eb241bcb5b15d60c9c5ad8b1f0d1e037445681d502ea25dc11186bb0de606448f080990bfb0a5412e45a1827e2d6c5e0859d0a3205d409f832701ba1a246798687105220ec8fc8ae9163a0ccc7e392f08b3b20945ab44978a1a2b4a238ca5704b904fe1738b5b027d0b9e33684b11ada149c66d413f864e037409f847115d61aa435a876101ba1a2434c86fd0e3e0c9c55b84b11a12296482c81310d923c140c78175195a0b9c27244718d521a3c238905922ba22b434c871f0b6e11cc4ce81e1162d11ce6eb938f06b911c6347915d08e21a6438f812912a6375c4974471858243cc96c850d17ea2eb220bd2d906661d8209fc32701ba) (ReplayFast.packedGroup 6 0x1abc3508205126a400c3c981d50dee0974274828b095232aa102c295044609740ea91fb0eea439c0efc4eb0b922ea20d9c2c10d1e1cf439c86fd21be439c8fc8699033347ec27484eb064a12ac2e481b70b9504fe03f867b006e4b3433c80dd237e036c354823909a22d24457812b02f6340c904810702160cac197833109f21464076835f027e461c3e5873d0c5a3c3209fc2950a3203745a4817b006e46fc1608099027e153c3ee910f0d8e47ec98e8324827f026435a86b308fe10c459f8453071a113a076c7a10f4a1cac3e686fb230e13ac2a780ed0b39042e92e835c820f1a3c72688ad0d3225dc14a81d50dfa088c12e8099230d036e1938ab701b601fc52c810b01ba2b7c346803715c22bb43548cdd020e41c44108d370df60cac563875d15d5042e2f980dd15be1a341938ab7006e2b8403f8a590cf2036c57686a919ba042c083cac30b72041a085d071102e208469b90730df60cac9ab9119242a2baa06dc037257e263c06d935d0b722b8a06dc0db020f2b8c2ed8ae681b700dc2dc92be80ff198c33f807f0d520c9c55b881f10461bbc38f835d1a120cac575867309fa17cc28f8ae515ce263c06cc569248501fe01b80dd064e04cc590868f0cc619ec03f8ff70cfe206458d86870bb616e458b407f806e037419381330d52198c33e88210df62064363807f02f62c4a03fcb2121221d141958b15163e14ec2a64063862205b201bc0dd0a8e077c01b806300fe0cb406d810b020e042c35a8cc3065a036440c90f8820f041c3639091058a198c6a4817b025243746ab82571939042e35486b519862f04196855b0a3232ec41d86c70e52424206dc06303be01fc19682c50d6a330c01b80dd01b60b443ba91f921222fd493941078d6a1aa441d915f1b45040e38d882321f1036e6ed806280ff077c35a8cc3006e018c5758ae9066a4b6c239406380c6077c06e8a590d6a330c5498a8702f6340a01bc0630d6a01fc01b8cc3152500de03f806303be037419380370d52391402f87f1139a0cb42d985b701b61e0c47b8bd317ca05ec0d940db865a0366363909102f62e8a01bc07f006e11cc29785b70b7a2bec566899b03c245843bd87550dde03642d98b0081b319a40fb85650b2e0f8410f407f8d6a1aa48af81df1aae018c0ef807f0666296203fc06303be037403f8a5905822a1c09f817b25e21e4c38e86f7108643d4274407f80c601fc52c406b82d64902031c32700c616cc94580db01b24a64035831681b7018c2d9827703be040c199928b06fe1284252849b092a1a3c33c80dd064e036c0cc82050216053453084cb0a3205ac41580b70b5a041a085c5b3064e1ad4354810b0ab603945038519041216b40428317075e37a40c68f291e4a3c7470f821918b108162988150833309dc0ef81030666018c945837f094a125433c86b50d52042c9ba86510ab6039425c82090c0e16aa085c32701a61c8a06dc0db0205041e3918471140e169412e82bd1bd2088c94391451899036e09280da8207018c945837f01ba128424d847f0b5a2d548e18ba316ea2ed45df84050865018e03181030d6a1aa40a681310ab614bc28c882504ee03740838efd07320a1a083c14d0b9d040e031814d0d521ad42ad851904ee077c06e833301b63bdc33290fb10761b1c3e685c70eb6142493e92f081b709dc03fcbf503bd01a62c1865680c719e419386b50d52330c2ad85611d5614c425280630f920d542658655060a11ac3db872480c7037401b8eab0cf21ad435485610936041c252855b0a622a7c6618205026201a413b81df064e035406d82af020601fc2658655060a295c3e385c7021630cc0428e251c3606647118e1d1c32018c715410b82f6251a03fc6b50d52158424d84a50ab62a7c661813102ea1abc3508805003e30d465b807f02161f3c2e0828782f62572085c13102ea042c17187ba82170ccc66c410381ba1ad43548561094a156c54f820500d209dc0ef8327051a02141438c9b2602040c62585bf212634fc2e3817b03aa042c94f895a850f1ad435485610ab63aac33c851905ca0c5c14385b7099612a418e86b50d52156c28c8cc3097d0c7609883331e0e3bdc91d8d2d0cca15a42fa91ab1d320c7441d42058cf21ad43548561153e0c8c10284ca864720143e0864702d5081635a8a9f0d52156c82c86790caa12d410240698cf21ad43548323099a132c32a84b506fe12840349059040b1b2438685be80d319e419184cb099a13d40988efd06461334298852f064e19e42658655040a01a418283550522037427a851904ee3bdc91d8f630bea12fa102c67909962ac4081835480d30c8c26685310a5a19e4265852f06fe12943db846b00d2128424d84f5096612d428c8dc104ee077c06e86a905d21c9406a82050b7e41647ab8333097d1c960348871131a024412e43238d6a1aa41918560897f0e644a942b384da03cc15982191ac50c8e25f80dd006e19e43cd853122a614bc28c878d04ee077c19386af0d42126c25087c9100a0abc00f8c35196e0af425088050c8e1f040b58f550e4a185c1498223064a1e3c86f90a11dee0c8c3e7cd9112a50c8e3328322897f037433c879b0a62454c3c686a90d6612fc157828f0c4e0a1c1728f54897f1a843578679097e1e6a3e4c4a50942318a3cdc6b50d52155c26484a1096620123c6c6b50d52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x390a3c6c529268620cc26f478b8a2638da39fc5f121851cf629c88788e7717c487147338a22330a397c1d51abd1c960f08565057e466c83f472395862d3416089ad03c23a945a8470d802e21a424d85e90db214d4503862720c2182237ec2371eb20a2427e46f78a2a126c2b046c98a2a330a361c17b0fa11aee2948c0c8d6714e476d46078d1e1a2c564437d8a721322065c5e92151005e00b80cb1aed00961be9322802f22c400b8849004a055442a888511be13546a987768bfb085460345cf8252488a2e5cf1b1c3a085c78b45c99e9a3c9a2e3ce31042a38ba2e2d18b0e0e3342122c2450721170609485c125a916ee2ee9232804b1b9467180248b4b17c41334025894216e401245918b223f7a2cece731bca39da2c8c58f1fc9153e37284a10c4d15362848cf48a77086c73144eb8cc2198c4c244e98dde490a270c34d0f7913667c193111c8512fe68b84ab95fa1742239cecd03163c3a238c5cd204111ae35186af06f110ce8cb8010886308ec76941f1809a07c404080cf131a070494a43998112023c75b43318cf2132c6e0864d0caa0cbe913907683e301340e085b903e1045e08b8e32864b38cc0a284288647111441a431980a607c216bc4a50c4d09e61f98c690b4600c45fe80cf041905060cf82d7028209e2143cfc91dae08f47eb427789b242aa0d9d3811d450646046826b23ad063e2278d410891049e0938b8b0bca292a093c5e30bc2288a085d2771496177c5f3410783c246746cc40dd8a32422203fc34b263d00de01b807f050e2eac191803700fe037414391d50d5208e45d088df11ba238c4708ae902f609dc0858d03020e2a44195832f178219e471684fd09f2146423e818f0256049c0d98191013218245de85dd16e6127c16842878d520c641438325066224a44c7905914b216dc571883915cd0dfe87f835c86631aa406e803706460c6414391bf064a05ec083833120b216dc9b7433182f609dc2db8f44864b055409483210262263c19291db03c22b8c2dd8ac309a63c42192c77d0e02057c2de8ac2864304a498b428786320a1c19180dd15be2e742de8b4913821aa4102894720b20c84543431981ba00dc14391bf06462e6457086a902f62e9c18c81291292416454493250f1e270c39788f6864703741938b1300fe0c8c1938b1c86470c9c346803701ba2c844ce85b7162e41f41564321865a351447b431d8b6e34b2168c6b50d6637da162c1a922a50a1e193807f0b660a1c55f80dd165205ec01b8b3123aa0b4459e82c5064e2afc34789770d7620a437b86c314be173459c42d1864e01fc2d98287157e0374594817b05821a3c01b91d5058a20a48fc8cf106410b1659c85db0b5a2cd2143c07f01ba16cc57487291a06042c6788bc084ef0cb43c59324840b04a4850873302bf134c0af40db8ce60e2c17083d280ff081406d82c10d1e01fc01b80dd0d5242843ba90e723f209dc91292230c5a1974474850902f643cc190893509d213b419585190b9213e45f14277a1421c6c12bc82320e1081603f80db21421df4379803701ba46fc6f18b4905821a3c87982050b722e6a102d0a10efa1bcc2ed8de3173d077e700862683332b542ee8af8827f13e437d8519223103b625483bb158101fe09f803701ba0c9c0768b2101b60b04347807f0cf61aa458a8b1314ce05ec33c81991fee16c458c86610cfe206436387cd266a23f4192832b0b22077c275419981b603b401b80dd064e2c8458a8b1303320814316807f14ce19e4354888b02f623f419581df09d61f3488542058c5a0c9c0bd82c10d1e138458d888b064a172460e4199864e03b403f8a670cf2036c06e8b1302f600dc58a813f16420b0434786a9040a1f7412b878f0f261c7437b869909da2c6c2e2873b0b5a066212bc17b11fa0cac0ef854c840b1b1c3e688fd09d20cac0efc5190a3613e458f41998cc22c6209fc32701da2c5c83e935d133903b606d803701ba46fc0ef820501da041c0bd8b9b26ba2702076c07f03be3d140ef813f0252077c076936e827f27142ed89c881db037401b80db027e46fc0ef8205024e04ac0768b9b0bb62e7a076c67901ba00dc8df86a9047205ec0858d0306560cbc198819903aa07845da88cf11a2234c4668e2d0eba13e48a9851901da06cc1af9187052a086c10a80990c12097403d92551c7506668fd871b10460664316867e833347ec3ba91f921ce05ec80191bf0e7e13b428c85c909f20662102c68f174a270c9b882ac83bf16e409f4199977e2e7c0bd8fd4827f066409f80dd006e46fc06d807f0d522cbc0ef8a87174619e43418d3710420cac37d932c83bf04fc06d819902f60b04341908d1032208c0ea872b0d8e1c7c8c3832506be02642fe419981b600dc06e819902f62e620ccc0db01ba00dc8df813f03320cac83382c10d1e01fc3548b9915122eb433c84f90a321a0c66e88190d8e1f340ef8324833323f4842878e827f036c01b80dd027e2e640bd81990e9623f43c7881b1386078433f8ba50cc216b45d34199827e00dc093812b01b601fc33d92cd0cf21aa41958333065e48243ae823901ba00dc8df8b99118e23240bd86a909f214640d982c10d1e064404c820506be47843d0910f0d8e1f340cc4205806e03745cc817b237e1a3c14a8205115a4c744bb4205852a1aa427c8519006e03745cc817b237e) (ReplayFast.packedGroup 6 0x2cd23d7c8bf0b864d4a274c1d709d21ebc2dc86f70cf63fdc96c868b1b3e2822274c1d70bd219ec01b87af0cb613a424d8b3b22ee28d420985b90622012406244e98f5e198c4a384e9163e19fc40b907316262c5445c935689d316b446e86631632267433f856909d123762f98e430656198c58c899d0cfe07dc46e8816928f1ebc01b81d70a26202c331867f102e41cc58f88b9254a1b1245ccb1f0b5a43023d7c1d70dee4b6434586632466176c58b43858ad217d492141d7870a075c331867f102e1e0440c910f0c4245bc5ba8cd913691886372805f8c42017a257c5eb1829017e339931325161fc42978691095e1ebc02f814318e518862508c4d0ce614bc3d544e989d2207a1c2d1510d16198c91985dd16190cc62ee8b0e83b344c485341d78d16198c0ec81550cfe206440f8817221e1bbc8ae8331198e17740eb4331866200545d243318d1647046638015128d0b0e2b4833083af18d487880430b5a0afc3c0868b117226d45b78c5b0586075c2b4919b0b2e0e143104cd9866a32b2667ca3323c62732664ce7f1d0a17347334c5b96de07dc4da4be58092205413345cf8d16316a0ecc1d9151e07642e7894e862714bc8d141d98626076449144dd873e46c2189c1d90626135c5338be514e613742ed85b9151513763458cc90a062f9c661852709622a4c8ba84dd151933268438391199e2a4a26ec353102e41cc40c91590bea2e248d5875707fe1374409912283b3198c0ec85cf199219fc40c891b0d8e37d44944cd38a3245da664c5cf125d30de331916283b3173c49786630cfe208c38f88190d8e443c31a90f103aa005469685ef006e451c49440158cc619fc40c910f21e218d402188170f020afc90091590d16176c2b3892b186e0764663916b0586142400a45cf8cc60afc2e74cbb976232c44e44cb7a21e32c60f09160995b198c8b086ff042a480a189c67b0625329676493410c4d1e6e14a86190f360d6a650c21126820a347214bd384322f4a64ec3cf0b7d32062f580cf056e311c12f4c698f8e097a35ec50d19b915062a1854083cb1af40f24c638bbe17744f84c5b8bbe3faa458c30726b514ae288852a84ef15ac13b46498bd222c217ac64905e91c36294870c85af1b9416b4009817a00220e6c1c10399032e24d80ca989b14c42ac42e18ce60b82528c6db14a10e660458398986b09b4864498b8d16262a318c0ef0c611c662f1871898670c9c82a487f8d1621fa60cc2951e69002605d8008839b00740e6413d84d604f2002c219000922b634788ac981b28c4604ca0f09a228a202fc6db0fe214bc02f81ab26752ff69068cdc97f30e844a14beb89ae254a5f4c50d17512f9e2848a8696fb14242878b7c8d4b1a94354825e84a7094c5fc4afb8a1e2bea5f2ca8909aa248a5b4c50916d12f8e2878a7c93db1a244f64bd384da4cfa3cec5430f392a96331866115492ac619385eb156206c25c7c4a3057201ec0804b8b8db238b43048e4296bf1a3c345899689ff1b2c27f4b5b98b6252a5a7c02f09664a4253dc50d0a1e29ea5a1c50d151126e6287850d13711806234860093f32d0c4fb85db13f12d0e2ef85e3154d2d069368a2b0bbe2ec259bc50f14ed2cd62868ba4942714344e14147828e09da506cb35141a17745094b358bbe17945a14b2f81f2098a582c0f922ad2bee2848b78893b1fc4297849d0f952bb63ba878121a92b5e558825e95ab135c4a54ad3a5fa0c121b3cc6106cd2aee25a8aba95930d2c3059270958717bc68e4949902644c44a4448f891e1572560c50f136927b634589ec86cf0834140825e86c30d841b3452b8a56157255fc5090a1e2dea508cb5f0bbe28423fbc4a5092a1fda55ec1af0a892aee33c93049563455c13142778ada09da536c2812695299624f849101c9297e32992ca822b436408a4a518cea0d3429a84f894971774202910c949317842ed8b8e947f43649544a078a221ada0f7c031003e07ba4d4c50f16d923de34788f6934b4af44e849a382da05c402590ca881f2094207499b864e3582041c07d010526560bd8de08927124c25180e4930b3aa45c649778696039217ac65505ea133a4aec03704c90c6612f831904c5256e0d780e492b30cac9404017829e005a4a4c527220509262f2824884a3142412849478a162db247ec6890d162fa247bc68b15f10d0e1a180e491bf143c59f48dd8f02480a468c88b2615233e2f093328def1b9437b48cd8bb64b4a464c22303610de63748378918f14245a441c784c6071c18c48b1857243aa457c1dd233d222e1959078910b0afc7a4487b8a1a48ca386c5330e1921c6339895890ab089480a47e58fca1bac80a48498a12143c5a045418a820392217c2c11d1d10ae424842f08561094771442fa07e10bc77348499dd241242169040869f0d141a787ca8c1b19cc2a0860c90834b7c7169126907706ac26744ff8dba14d427f83749067147c2df44ff85721b7427f44d9a2b6136227fc7a50c1213fa08cc11909951f7607b80ae866317cc9214017802e0cc2197c017065d05be00b816e8fab005c7574571802e15c226cc01709b1043600b810c8fa3005c67047cf802e2942210c01708411f2e00b93108c13005c30447c9802e4ac2223c017088d1f1e00b8a068f83005c43847b7802e1f1a3d2c01721b5039600b80e48067005c019479b8656)) (q (ReplayFast.packedGroup 6 0x28640d882231abe20ac19385ad241619f440c915925f2083c2f3865b1952397434585dd0d7a39844e389c30ad2281c2ea84051381398615a820f0a75397e0fb8bba9cbb0ad429d89b499530ad429d89c8943316b49058a190a1e19f440c91e51036397250cc9b5195228626e4c52f0fe2456c6e4834e9cbb18e467a8e4d8d162b9a722c1f703b602747684e3581f6099a654c6631952478a53dc67f1032443c8f191e914f618cc9194e3189a22832717d1ef23c5239e0ed88e699bf17bc133483799be20da22ec27b08b938ae25a867325364392713c1a901c938960ed86349c43140c6614e1f84863bca70ecc391d42033c11b4e1b930227544ec896f19ee2642503c6e5140d386640a92f72715385e312844a9aef02bc7388d76922f479448b4beb97d62d52705c6e9140d27c62f085e313e137de2f085e312d526ee32f86891352287c919497392e617944dd4df59ffa3f6a24bc50f092d37be7fa8fcd042e39ba6f2d2f90469378e30b8b4a9bc3148c4f3844a9bb7144c6d14dc195b6101457a4d9f8c32367a4bbc34d12ed36fe58286b082f3148c0bc82629b7326fc04e89789b5735ec72f82151ce91f7e48a87df13b5368e34890ee9b3f185c08086088fcb1f946e2498b844a33a4676898a84a7014c12941d18d22074437e4d918dba0d1c98f4d8da41648ca157c5eb019e0abc1448ad704c6110c3134d8983ba44126c2c509138135de3ee86f90c4d35ce25890e4948b143452247198aca1c626b6cb7716a5358e04e8ada97170a345c544099d8e3c22109c21323b210226b0c68f0d162c0a13ac27503e613f26abc70925a9069e8a981a7035213e23eac0330faa04442644d53922e19847ae4917922e19f426ad14f09aa20626a6c1b31e29352605480f71a05351629792a69a0312844044a25944a3402689c509144d340e73882d69a032e342f28a4c99e339045bc4ce196ca2d142028b5882af22940ab8e0a928b33c4670894499e3412c74383e1209933861f383d91d11336e990856099b32ef45dc85f517812bfe57f8b068af32ef42bc8ae8873b19541ce4cc9998e2a2a5a6cb4d26d22eca660c689243930e68e4825e96ef2ddc5d9486b8a122e82432cc39271d2116422886b10c92dde1d08b72940f1a4c5034a878a1214345bb49459d160f6c82746778bce10a22d5c04b213d11c62388d008ae319dc2b885aa924324840fb89448e1b2a1c3864b6f8a522dba65dc1a9099932b6298852d0f492c3e5878d948b6316c44f54c6387ce3652626cdb31b2a0f6c7638c4c98b7363479783db1e651e566c48e268eb31d643ca8f2c989b3c241ed8f0a982b385c10a8e18970f4a5c5184b6fa10e2faa5b4ce7720660f7c81647638e8e48a43b14b3ba4220c224d9c5e70ade10a24d5c9ab13624ccc4d94b0f9cca085c64245519bde1542563ce5f07b23972543ca871cc20f9c8044a8787d20f8c72e453b8a7635cc72c82191fb114ee7fd853b1f85231e72c8fef07be3fb243acdbf042e0f947f4478d80b20ed22e4c78d043217223c6cf1f02ae3d1a38ac58916951aee13686ba8e1b398c80583e5201d04361a3810c88e311c410c8cc888e3404423890228c43188473146bb81de0864039c2a9245a01ca310d00b07b64032255c4ab1b890f5e1f383e1105a086c7f343bf877e0f5c6dc8e808ba303f4042439d8ca60e722d8c9bf080a275a2a8c551208515e61128a3087af36141eb8e7a8aa33a0c1ed90468a971d4c11045299c06135c463452789361c3482b44d5a2de2da2263c50f1431048652886750a2214a435d812108ee106c3c6802f030112163f391591a2e48842e8435f8a122e6a19fc6610cbe2eea0ecc67524e9017e49784d51629005600a805f151d026e29388130962076202fc09b002a017c2638b3680bf026c00a805f0dee318c19f435b8b72012202fc01501360d6c32d867b062200dc372805f06be177453b8b3b146a2a1c0c28cc102f629621adc01501360d6c24284c796762f9a242c015166e0d6a204c28f09f90d7e8438a92867f421c3108a928137026c00a8b42832b142454a412ba3f6296a04fd35d12fd026e00a8a8906b60054345867b0136027c66e9233259a16c4905409f802a177c4f9409b86b6005433d84c7002a0cfc1ad8a670d06208c38f88210df620643958239084621d443b85b906ba4464539855106be09bc0d1851908b61214204925924fe1c5404f812b0136461c0ba8c43032a2a1a1adc0150d162a2c2ed835a867f005453d854b0d16005453b85dd002a48cc33085ad151906560bd8ac7067d027e34188190e562e1c04f81948a97005453d801500861a2c545835b855a25fa021c5db0bba29f200ac0150c6a010c0ed89c8858719fc40c881b0fce15e2021c015161e15dc1618ae70cc619fc411871f102e1e0440c86c7221e18d415f922300860cb4835835b195a152a587c0150cc619fc40c910f1975251e0b1837d896219cc1be48b98d1e331a274c04904cd0b0e58d801589d20054331867f10461c7c161835d1a124e3a161c6630cfe207c37785ad136e0cac1968e4315ca0b0c4c741d7812a0244132401583ae22e437b86630d1600545a092329173075c37b81d709d2005445c48dd83aa18d245cc037095e17a4331867f10461c7c3458cc70bb618d41ae906903aa34241958295176a4dec5c54015802a) (q (ReplayFast.packedGroup 6 0x4845d845e58586028496b4573a10e2ed21b9c037065105a60b492f485870b0c1b9935d13690dce2ed8b708587143c2f0935d0ae60b0c26f8373131e48cc8de862d1392271c81489951381048631686750a8e1b6c09088e9080a45a484445738a1e17849ae85e1210e2732161c2c30c5618a4430456b97f224ea295cdd50c5218cc91144df8aee137a293c5150a4d14a60178aba85fb1b9417e41b78ae606da27fc6e90a5513be373864889d71a2c525427d84fa180226ac2b51561051e2b58146840f0f6c6e64103820613541038367868a41e2103c4d5020606c46af867b0142081c27789b909fe088c1b385f30c0621fc5af84eb190e26f2277c4d5020606c411184ff03c213bc2f986030fca4d742f08a49110a2a02277c4ef09a913fe33d84d50206028410384ef0c062a9405088f7170616ac91944ef9abe0d9e4448fc101f21362103c889064e081c30184ff234616fa103c889056a17ac7e082d7092a12843e5883282071354050820702061a3c90f8a1f09de26e45af8d3b237a25d2081c68f040e02840818367137214a2081c10326b914a669d896711722592263c2bf058225f2081c4c7020627c2103c4d501421a3c29488790a320d1490f85e50fbe081c45845e59706287c47b92330d3218bc330871b23d2291a294c0a10d1e2e0c2948367132622e44c1452981422e0c294866314fa27dc9a88a5d0bca22b2294c0a1143e2e0c9198a7b0a511a3e6e484d48a531a3c50044d58eda13544e6852916e91db626a80a1176917566158d8b0436349a26ac4d50eda1754843935d137117563b685e10ba91db626a80a11706421c2d5d1c11761135626a85ab0bab2b3c96089b48b5713542f0935d1582421a26ac4d50b560284696922515c516ae6af882b111206c415a85eb0dd241e419582890eae17cc3138ea70fee05aa278cfc10be6233226ac0a109aa13c45128d3b26ba25ea278c4d5014213c2294c5e126b913c66b788cf12d613be50f935c89ab028426a8bb489bf0e8439144d5814226ea267c1e11109131e65889f086f70a441ab43679bee25ca1b2d37f0da50cfe049809709bd0bf625082fb8a223c0a058cd21096202c217ac5a305e902862d680a085e71984441416980a23872075cae70bba2b3a058c2f3099d02860758037098e19e42f7865b014202c436c84e122b6202c28b84b119fa074463440a181d600dc97c85ef098e02c456484e10efe08dc8228c3901220282058c0eb25f20bec33d80b1062e131c01b85ef0cb64114048882b018a05a469f833f06c905a601b83670cf205a417e81ab0b1645cc12f40a1814218221b2c65b1a7e0154197433f990220d217dc5b9098e053407580370bde2cdc69f8be5125a05aa075c2fb01d619ec19f85b90e110cfe8ae91e506f50bee2f3865b01620d9407584c70b7213548f2929725260bec345833f06da1fc43178661065633a457244d5a3ca1a0c26a8bfc86cb0ca450340eb8b7202c41b280eb098e1a141d3c5170652202a1bdccdd06e71a3c726436581d6131c33a93131a8903ae2dc80ea867f290c19f836c81d703ac8ae833f23ca0d921b6c67f09aa48ca075c4c70dca179c0a68b37085224b4075816a86cb4a3c91942ff81c644720e9cd7b1b5639520b8d09515a505a6328864b05fd02c62dc84c70246349430c8171098e02c433d85ad0e120c1c0b44171898e3d3c091c171056a02c4263867b23ca048c0e987088247131c091817086c738c450e41718baa05c217dc9490a5105c633d84c7016205c48ae930f0e12303495f8307058233a4195810e82e3131c05891e502e2074e4a48beb210e2dbc46f41718dd20c1c1bc86b503a61582091c307024502c62d680b08247053453b85ab02e102c605882b5098e02c409182fb06c604c43ee85e725f20ac4214820d111e2094645436385f6048c26385e725f2297c21442fb8246131c33b864501620d94325865b0ca229b43298305104a0c1c09887dd1915048e1b980b1170a0db427790d3125a179c1589309041a0e9c97587dd098e196c091837b06c5048e1ac84c705aa0bec412812289df0db449680b1098e0ae49c59268824740047f18f7f202e048c81d436d86e6434c49680b1098e0c1c98483a706d60db426387dd15ba0dee28b8c8b030213bc278815086e71db437490d3170a24b405882b905624e2c10683730d6a0dea1b9c5e70dd21f74263865b06e6281c1a28187241a245c50c476da1a62e1449680b1098e0c1c1b593090fba131c32d85e7140e0ac40c3920d041a245c7a78a18854f2e144d940b18b5a02c20e9c14d134506de16381d28163175426380b102d24d6c97c82350bce06da0b4d2f90dce179c0a692cb0ca60b242148325021e05a41a280eb87ee3862058c5e7098e0c1c1ac92f9046a06dc0758ac91a4a28ec68286f90162083400f853b10022d2c4d641b786b21b9c6bb80eb82623b643fe8ea31e323c8c79381b704d603ac153876d23ba1ddc8994b37829a09da1bcc30706f129de0a6816c94332c3c4e649178cbe245a35eccbb224d131e2d6920b098e2cdc53b8a8f0d1616ea263c015098e175697c8c32898f16b490585d5158238bc26345d5a3ca175461b89c88bab16e400a86e70bce16b497c820f0baa479484386bd241619ec50c8a7b181928666e480148d7b35dc4e68b75146639145dd45d5802a) (ReplayFast.packedGroup 6 0xfa47e890931fad0f0e48f81db12290f0671c8f6504323d9a1d5c97913d626649b592dc871306343ac81b314450e1e01b8cde82df0c1c0b74017804e00b400b436f939a397c549435b88fa335219ec2bf15da43c214ec5bf0c4a0a72155c243106d0a762c48d4e84cb1b5c33591710fb213f2123c7a31d9508b612388a30ec9080634290290e11061656480e481e7140c8df915d0d2606141008b35013e33cc2f48ad901e6284c0c28201166a027c6798b4319621dec3768ecb0b664652100c26522ba140c1168cf30ec246fc349873b0ae6080444b818516862fa467b878f21be478c509422d84ca140c8df86930dce2b7419385730ec20804116889684cb06142db801519e508062818e37237d06168ae91bf04ca2cd43498503030a498c1008cf284cb2fa413285ad232909968df869322ba140c0c2926319e6202c44b8add0dce17d420b875684034a24509418581e609940c29195142608043c48b34840306148ca8a1304ca45f44119143040109960c292d9064e1d8450982c10ae646548f4877b0e361bb44118ecb22862cd4100c5b719e506160c292d9064e080490f889684031d842b98201166a16bc679822da53e076c50942018ec20b042b98e8f17d106166e880f3806e15ca062c1291275018609489108083004404191af018900fe34f8693084617bc11c822d24aa00fc0f3824b0b12093c2c58f59103a114c65a83ff219e0fc420391cf06de08ac19d829d078e119c020820126c900fe1169255030a0cf435086930c9e192c321864d084617bc11c869d07560ea45f2822b05560c2403080f304ce0a7403e803f086a42743a08389078e067422e40f3a4aa0c2403080950d26108c21d80a508820934008838707120cec22b80f304da459c1e388010f6e0ddc1e18383081606741e0422d8c963fc435085ef06b609946008189102a08b21adc6a10d3e17bc2c48a4b06b608b2525c2630c4a114a523d2fb0d6d1a7632d84290d3a195a51dcd2d013e0632512c5b70e4528761ea84291bc615b440049a38b7216b44d18a0d246128664e588c703b628c2505c9bf03b6288a4adc46f12b5055e0ab81b383663532501c01d26910f7e50183df1c920f7472543df87be0f847de4a039f66391c1f48fb4940316b4738483d8d3241b491947438cce0b6c41e874293f307dc8f18299245d27de2ef8d3093e30a640dec1db048e06f495e48c7918e27a672b83e907ba39524ecce4f137b3f4c1f08fd8937717745c449b99c0e383410a8e088493092458549a9a3f62b324d1c67f06a619845b149a183d2079c01941c5838a3ab24cbc6651981264e2dc85e7130610a41fb88150c4d260e1f884010c4d25f68668539245125ee5b08b670bea2d924bac5ad0b722caa4b9c26d042a37e24b4c6570b0a3b120ffc1b5186a08540ff461592d226840ed8a0a87f30fe498446138c2a184a002c58f000925ae3608e9492cf141c27542c389361b9428a85e90586189a4b2c27723bd11360ae844d02b63be235fcf9d1d823e6435f8f9a929339b480e83db2035233e1eb88cf07b239ca496cfaf1f6a0f6c72549178da644f2487c5eb11ed1b864f386e083930724764825c91ef148c71a80848fc3033c3f048cf9b563f4a466d33d26821cd230dcd9508e60f7c6d944218c36108245cc6a71925223e4d389ef133227a44bc8c5513d5092650a8299049111ce2398f5e910b4b24956873490ff102464583d91b6505a62f78e3302d1166e2f78c61041a166c0678ad690df17bc00e81e9014e414a434c5ef0ade079c21448338d26144c39d41cd8bce166c0e6820c8fef299422747f18d121a345e747e587520eb43e44649838219223efc50d13bd1e56052810083673a8c0d982431e411dde0f181e1121d1db662d87948dd71b4c20f450f8a1e2a1a36dc0fd08a51a3e1a68a648c934ab462e86268c033b1471945e587422c3225fc3ff073e12fa228c01900560ed422845ab81be0384308404f809e0ed229ec53d26291536321903c840f081c6ee452b8062416a278c1ed020512162f18d88813f027c00a42c38be6121204fc52b0bb61a2c161809f0cc621ec41c89c2813f027c29542c385861534293852b013e20e427889cc813f176c04f454d8a56176c345854d1a7627cc331887b1451153616186c909e234ec519452b951e44e431a44f186a620643f385ab1b8a07542ed854d064e0b0c2f89159103e0ad40d88d5f09e2233411185f310de3f041ff844306a62064344852b064e1a4c206863f090e00b461944f1864e17c415a849b09e116ae2a6835310321b1c8878a8f0c6a32c40ea81b104464d4c4cb454d8a9a0d4c40c86891ade49b434385738a1a28a22a6c2c30ae617cc20a835310321b1c2bb85ab0bca15340bd874513f1179635c92c11c3516ae1a988190d8e197c35c86890b5614248d990870bb6280a2d5c9ff15e6420470d4573858613fe6698fe0882b126c27f88690a2a17a42778db7031e10543d241958a1a0652295d1bf0d0d0db6344868d13b10b0e16180dd03aa2f1c2ed863515010b0e06e81d512e1048619581d881bb037405082c316d903760908103002a0b0c05089a90cf60db42958bb1210e34b43458bb519ba48cc5a6862d0cc22ebc34283cd1736037485d436d858602842d541218206005416180a1135217944a4925106da20a431586eb0ae6)))) (q (q (ReplayFast.packedGroup 6 0x51e59b81470096449c6208c6a849316dc04a8123031e16b400882b1014216e415c921304910ae60c780a10dca179c31385b70b720ae43dc8a188573179c50e42b18a5e14b40c78095024616b437280110bce16dc6bb85b9148614c40ea885b225e38cc3d1912707a6186a008c0950246063c91485e70cb61b9430b852d094a154c312801106521552140d0950f75048e297852d0a62179c3e381230b5a340a091c52d0a621f1c01b818f0bce196c37280e515ae1a7414585530c4d0256087818f245214642f3865b0052025400c80270056024406485b70a5e16e40408123006e25740208555076216b447188271fc22d2c45b4123831e48a42db852f0b72048c45d8019148600a42d681eb0142241c48688c112121ddc45541238192025426a8091003200a40f5812311e22304484885d11ce21b20b4c5dd1159043e08780d701a6032400c80290be6063c2f3865b0dca16dc29781690c4e16b42a982b10d3a07ac05041698b5a16dc2f9852f003200a40c782b10142492c00a82bb050200dc04880270052024c0b487ba8563241c48685f51211043e2f9810f02de16dc2dc852d0a621f1c15885e70b5a2ee415c82cd09824b143fd827723ed0b367c8858f1f450ae62d6818f03990ac62f982b10b6e0c44140c2b9062d073614081cc857316b42dc85e70dca14a40a68b37064a264c0b542b1995a043a0d6c4010e2905be2dc818f245202840b78253080201020b7c16f0a6214b43e3416f831e0284200825302de16b43128589225e4b143bf8015031e028433d9229103a4924166831682df16b40c780a1225e4b140b782b90562100491486250b120d3c2819249169628341b081ad0b8205ac843894086c314b4072434f831e02842c486250cb6179c20082530fea20720b7c5330a6a1e92087c5f3031e48a42f386e50c4e0b5c2d684950aa6193c00885c308be0284971834f010714c432d85e70b721b9431382d7092a063c9148553002216b42e18809014216244c18083021e4b8c05782c50f820a4c9248eb102de0bb42e08e0306c2421c6268a0c86c32fac645408390b6154c28c832b12b60d841a0924902e620446258de90aa22502008c5e70c4e196c32584330022264c0d780830d3a1be222fc5f30bce0b5c37285b70c4e125432785ad0aa6063c2e1928723d61d940ea92e3106e0d3e29a854d069e117c3e04837915a2bfa3b2c5e70dca17cc31385ad0c9e154c2e182d7031e16dc05782c51772330c57f86ff0bea2e4c5ea89eb149e05ec04e81db1d651bfe4f78bd914a64ad40bd8e508c9f1b942f985e70c4e154c66185f30bce1b942db85ad0c9e00545dc83110c4e154c24a82d70b72063c32d897b0a621f0434e88090dfe02bc2f98f910b1e407c77287651b7202dc10a859090130e5c89788048ecb1544772829d1b71193e2f985e70dca189c2a9849505ae063c32d864f0a621a7601b8a47088e2b5a327c5f30bce1b942dc86270aa6125416b818f2452196c32786ff0d3a279c59b89928dff0a341b98a468d3b02bc19486b70106291a327c5f30bce0b5c3728627092a1d922a6c53515921f020c7c515093620240c744139ace42c21c6ca8d138e478c51642599a2636147128be6831f45dc24d85150bce196c37282590b5a104c50386b70a9a1934325864f007e1a741c6818e882745dc2d6849b0dca145401b818f0bce104c34784750152007c17d926e88271b9424d91770bce0bec209425984b216240654259906e145412c86fe906f14542f3865b0dca1adc01f86fe903b10ac1df8a0d1092421c5a3480b95962d9450a89b1100315a44fb47d9892a4ba23d1c5b90492237c4d1450791da22f4449850711590e5e4029093072e10a23bbc5f50cca17744b3912b06662bd23b2c53101c91d865a58b52849326c4303824916891d16565935f16b11d0633c92ee8dff126c2f485890b5a49e40298d488d4346844f281db14991a7e9b58d1087871ddc1e1418f8bd2113c0c7868f81ee4bda321c14b1a4d170e32d8ac2827f34dc341832b027e20822d7cac909c229922b9cac90db217a4313868f0eb910d60fb8f90882f1454863431f882e0c7c5d244179386078407991151751102e5eb88f6863f16dc09941d182f61d12099c1331756074454486630cfe207c37780f3175a421c5d48417174e0e144e14133975607445448663081628a421a85d9063e2e9432d8ae10ae618d433f81d510321b1c0998b152186144c5cc817b119224d22b9c31f174a07445448bab11ba028218fcbab013e0746570831f162a2ea45d580f303a22eb484390a30b8611720e8c1d117520c7c58a8bab119610d42ec93710bba2dac56485ad0db249c45d3832b069a198437f8a65237110d65d4868b175603cc9198661174e16b421a41d1863e2c545d4868b175603cc2f9845d175a074491986610c062e9a0e8c2c108ba2eb433a8ba9081628a49b885dd0cb62dac2d686d9174e198465e867f0952206441181d1221e1c7c01b879b23f607540c4445d86661d5a21acba526ba270a18fcae11756102c5148367175a0c7c1a944178b5a4dc218fc8190d8e443c2058a29058247ec85081d50362088c18f832b06e20c1c8c1440b95c208e420589c3058247a43bd86ed0b6616dc8e28ba688172eac69d8ba50b5a2e9c330867f1032443c95e89c2880f2f5c70a43c787ce) (ReplayFast.packedGroup 6 0x23145eb85d105c2085477f4069991e0c3409881b90cda01a425e9109191e0c3415086590812054c0708461a4720f4a204c2a10cb200b4017811b0cae16dc2ba43238036007c959815280d3170403440ad900a16dc2954069991e0c34884845f054201a433686590159064e2048c63191502b659580ad013248e4402875908962482056c92921421df4379923907a64b147558b5701e6064c0bd895703ee2492034c66d191e0c3488486590ff60e2c06b80d101c211e423082a100d2054c2648b570306019c202836b161e0c8c056813680d312d4264811b00d23afa230ca0300b21f5222fcc8f061a04c478041b9810a44dc06881b88803100429d42df857e19a43c086d523360b7c2cb84a90272449222ac621158e0f9c1f09006889b006c00f841b090d0b3618b8d5d059910ce3db8374883f182407284fd0506189a200c405089a10040ac85c6880b172c60a821b04323c4a1e0c3c11c7a085471d4401889a35a21d8cdcb1d010b8635f8f9e82870b840a140958a5e02521cbc2151ca50e162228da284cb186439a828304c90dde15f9265066a356c10a874286c320b42ce411d829a071408e8656830b456c2708184869f00dc28b8d80869b159465881e111dd091e12391fe85f724440f0892905823a944a742f3a11622b434c829503aa1c747e2825e85df178428582ac85cb134c18f42cd9a9e2442165c5bd1359005e00d801683933ac40e442b987f23782158c5130a790abe8c486911ce216d489b429183ea21d2142c1551aad02c633c80b085030a44157427b87aa2e1a129c5b703d900fe34d803e849300ec2e28972844b17d484d41bd97be2a8a0c7c5890646357a0b7cbd7121d051e1a687c68247215467692e681d7231404293090db502760f082992292152a020cbcd03c2275a008c18f0cb6179c0088a070dca0bec40980370fb100460c781470022048c5be80a103aa2efc843929f01d500460c781470b5a1a2c00880410022048c0c78147014207542d6809d1b4e2eec1798aea813b17745c88883159d010634b8d5280231b94008855b0d6a063c0a380a10ab22c1431284a5024601041dd85ad013a16e42f3816f226a06f40f381cd8b162b5a0dec503014216242db885b2492061c6ca8c85189a28344d590870432285c0de8acc82df1b94008855b0a06156430b8123031e051c0508589008216b404e85b90d1605bc2dd83bb167e0f641f0894516ea25ac749416f8c5a197c3308b911d362654580414782de16dc0a385ad031e2ef49438bb909d62e820cec5f5070a20fc85a416f831e16dc5b941478b6e2f04091c011012b051c3bf40418022025402086250ab101060b785b90b5a2cac2db809d0022063c2f3865b0dca189c16b8397100a1614018802f003e12cc055804102462984719816b09860b2c32b41238ab61ad45958041096636c409192270cae0c5475884c3117235747c88015124e2ee40fb8918824736c499d8123050105be008814682470c541719260812b00440c7809508aa1d1c091861708ca495c22b9062812b004404a81478c2e156208bc5ad01724be49564095812a16dc2d681170b7200440c791a70c4a051c0b7902b19c216c40ce8c611af61624416419da06240bc80985cd17aa138c0e68f7882df051c02e809d0c4a05bc8d381170b5a16dc008818f1f623edc7dc808f0b620674138821b04321a047c58f930d9a44d46308fa91f2a1b0425b41cda12a13320b7c1cd1c8d045e008814702de025430b86250246045c0e6c0ef1f35048e091846108d2417a091d05d08c6419208bc117031e02840b78095044a051c00881230b12185c3128fad007a07340ce8fb6844b02240478b051de107360aa8631039a09ec818419d833a06847ad90951e7d073602e81550e4218c4383882d00e9045e0c780a1012a161404e83770b5a196c7c9898d1d62037c5828fa305ca0bbc32b8117030636ca0b7c18f014200442f386e5234e4aac20f87470aba094c01780e126aa191c6d94147813a391a091c5ad0b6e02742dc8011031e15648d38617028e02842c48b0502de048c74b8e8d1c2210b44a141239f62048c2a88fb5099a0f9c84a876b1d8e3caa0b7c16f09ae24b20b7cfb11f6a4a4c5a48405167d051e4a881471d3a1dfc66c41479f62338403885b0824724f449f8405127102762dc85e70b5a027405b83f108024c6c681409d812a185c00886e5132619142f385ad0b720e5c32884c4812b00442ac40838b120e744d04011812a1b9429785ad002232b4091809d015e020a04ec095002232b42d6809d0247179c37286b50aa60dd4087c35b0c4d0276372809d015f185c2b0409d831e146408785b7012a048c2978011195a179c16292290b5a2ee468180af0a6214b4072809d0ad2051c0b7822514461b0c51e409d97262f545818a4f013a05ec75c4147a3d615a42e987ff1006437c39b871d028e05be6e08a051ac63bd20a3c6ff23f61f142ff81d5065607d46f282928023146408785310a5a14bc04a81230022179c372818f0b5a16dc6bb8249050a05bc0a385b9039a162489783d30ec107360c785b723d64a1c5dc8285039a4be48f9888f1bde265c95a41478b6e16e437280fb2712264c0408c21028d09260c785e70dca025409185ad0a5e16dc29680111aee16e429886271a064b1c12480b72716021404080a10852)) (q (ReplayFast.packedGroup 6 0x10f4080839d0f91040656480e10b5a1b642f384e114ca061403280f70c4e196c2db915b06e60e1408086750d222b74289920d0b720294079804925de0d6c68784a9169604149538708820b33745088b510bbe32f416089fa820326344d992ac81cf2ee45188ae910022ef2032d15b159213840708a6500ca16e44d680e7075a1a4432d8583255204d43f28d21224e36cc23983dd1915039e5648a650bce054a032c0e11592138453285e722b6054c2db80e11592138453280e7026e456c348865b075a16242c187e52552348409a912702ae28c408080650c35040633a86d904ea06cc0c688b1163a0a640ed8f8481cf04dc0708ac909c229948ad86d90cea1a4432d80e700ca1f1c30c92eb09fa469427d841308960eb42c485830fca0cbc8fa82e91509039e09b80e1159213845328423030a039c8ad86d90b7219d4348865b02360eb42c485830fca0e1c9548d2121060cbc13a8135224e47d40fa810100da0ae40aa814d020a3024645410585aa06cc45281050e621b3c0ed821f050e3b543858257091505664058bb882af1f1c1c3413781c22b242708a650bce456c09b81539dc2112c08d87c71acd04de32d80e1159213845328423030a039c8ad86750d220eb42c187e5255234848418135224e36cc239845909121f0c8e983bd02fd046e2f38ac90cea1a4432d8ee108a6112c35a86d31ace311c13140e181c233f4048915b0db2046c1a28d250c2e186416883748237236c4508675023616b42f386d90b7204dc95f813f063d04de0488029063e235c42988b30cc227c4268888310ce075401b92f4823716dc47140e199fa046c2db85ad01c2238a08dc845006e23d406480190b7202442f3802925ea456c253802b004e16b441381ad11650386079888d0142075491986610a0d0316348865b255219d43e480330cae07049778305097621e2056c565090902a604f8b5a81331ff47144085927603142e48e288037006c2db8c8f061a0214884813100c202642d989c712fe2714878877b0eea1bb4054896d0bc649ea054cc8f221225fc4e289c70aca2144427866d061a24441ac8239006e20cc2f889c10d1a466c16f8381095a07e40fd85bd135a102c1d182b5054217dc20b877105ca0a8c7934099991e0c3404281311222018404c8c7b1e6227146f5896d006e17c420b82e505950266647830d010a44240988061073e0fe415085b3138e25fc4e290f10aca37ac3bd896d0dda1cec2be84450e5d02162db85bd191e0c34884813100c22b044bf89b5138a0ebc62c85e118f23e9200dc5b3003501a61d783b500aa169200dc5bd191e0c34884806901c2006c5eb808501323bdc062813703ee1c3405684548133162402d899b03d9021600d8053010a162429583b4810b323c00d8409061a2f5c07091091dee031409b81f706121c3407c805322ae02a422190e28037006c15a809901c2323c18680850036442477b80c5023604de0948922823704e4371866d191e0c3429180370cb207dc334830906ea0cac8c882d9096a046c3c187870cae32dc37785631a5a165c2c183bb08a90266647830d024a3bdc88486e3010a148c0708401124619a415f81f7003600dc1ba832b05b61e0c65b831c8037323c18680850a46038471f866d191e0c3429180992212196414a836b01ee1f740548d4100363bdc062813706461fac2628b4b0c9a381209bc1250ffa17044b283c30e3234b2042c125191e0c3488480852712357c0a985c1026d054e6478085024a0c349c480e12212069458740859abe03840928c8f061a44240ab8153026e10040429137019e007411841378ffa04dc3bd91e31245054e0ab80e1191e0c34884812502a600b411a4153834a054c0668085161d055e0708c8f061a44240ac815d02ae1ff20aec1a51252060c00d91370a7605741e0818b1371060e0a980cd010a38fa0accc8f061a1ff476c88a502b224a40abd2bd0ef604de3768ef71d960c72070c125191e0c3488488cd0796083c75882111d92007401680cf01be44dc07081530392168477b87fd02ae48ec49485690bea27da034c66d191e0c3488480690796083c75882111d92007401680311406033c06f80e3226e054c1e984cb099a12a4258851901c207240d985c11252094448e40e1815202ac01b818880d319b4647830d2212196422f80690262038415081830326102409b92910996046c170413780a6491c8848c8f061a19b409882a10cb2195425a81b9026e0c9c0548769019a1db40a98252826f323c186813105421b8c09b835723220dd21abcc8f061a04c4266916d0eda094e2e0893a8327060c647830d0262038420280f7056a16dc3128d4116961c8a0c1d109191e0c34336813101c20a845a786590326094c2db8183005a15d41ab4183a522060c2588b0f212a32ea0c1d2910962060c58742538b6e094a1abc4b52539094e15a81ec8327323c186866d026203842028193099a131432a82528327323c336840922120c340988b4f08c616241ab885b25221fac27a819286af1b8c3368585191e0c348848b4f0cb200dc47a826306ea268414481af1c560d5a231cc8f061a44240f68ec520f21fac8d68c3b032510262c385eb03d9064e2e081931275094e32c866d0dc64424647830d02620a8417084b523220dd4193825285c325a494841b98b121f4a070d3892612) (q (ReplayFast.packedGroup 6 0x40bf88d912561ffc40d83530016064c472400b811e02340798a7e800305fc005800112160d4c40c872b1206004447988fa801700040bf800b0ffe206c1a9867f120a19840e4400b82fe000400588d50b5a241491e8181011602343638ac51121002e0bf808f011a19842eb867f120a2064008872b11e62402000c00102fe06041ac80150013004403240018002206436381a4800305fc0c08359002a19fc341866111aa064c000867b040100060bf818106b2005433f866111aa19ec059800d017e02ec05e808b011a014c00081b700260024644800b1ede3dcc1768317078a3ce40aa87b4801705fc0c08359002a00bc3518016801305fc0c08359002a19fc33082d5011e02340059095005e1a8c00b90cf1e9600247f9400b82fe06041ac801505aa002c05e808b011e02240468eb51eea3dac21d90cf0832080c7b88f731eee1ea43a8401382fe06041ac80150cfe198446a86750116023c04680df01c60d2c307820902e2021c7ba400182fe06041ac80150cea4954000801301be0d2c0b84013a12a495411b8c47005a4b7c1824001a4aa014c0bf818106b2005433f866111aa0b5400982331e860004867909d2149000611c800b000202f4045808f07323da47b6824d04063dec3a4821503c9004e0bf818106b2005433f866111aa0b5405980bf017602f4045808f01c60d2c13f860f0a02021c7b48f7b1eda002410a8f3b002613047c0405382fe06041ac80150cfe198446a867500a601fc0e1925525c646047ac858b049e037c07181710732021e86790b3214901fe36c807e802f425400b86bc80ff05fc33f866111aa1a44045808f01120234306802f19723ad47ba825b225e49ba017c17f03020d6400a867f0cc2235430686750d22023c04690951082047c99b802f096a433c1e68d650b31014e0bf818106b2005433f866111aa19d4353807f2302069c356817f03020d6400a867f0cc2235433a8691010e022c0478089011a3ad47ba8053087a0414375418182fe06240d9818103f206e20c0c17f038e062444f809f03020d4c0d6890a838f06cc0bf81c703d607e60bf818906a606cc44f8905035b487c0d641eb83c2078c0bf818906a6227c42f8367109906ce0c481b302fd07262d688d4838f027c0c481b990fa198c33f817e836716b40d6d14311a906967a98890831716b4347418990321b1c0c441819b8a2bf4495417f831605fc461884b0642221a0bfc8e103021b5c82c81a502fe022c044831f113e21dc9988886834b06040c9ce21112a1ce48fc81888317221c4c381810e660c7a0c0c8e502fe022c04681811132229c562878f0f26437c37988f311f600444818d9910b106060c081899ea6221a0c0c8e1011e02340c041838de20ee20c0c7910de2175c2d988d482ff006c470415d8e1236a20acc3410685054e289873e821b0d2415a85eb0219053e2f4920e826f071c12f40ff806e17ac8ad80fe826b499c133411b84964b3a082d2290e8e11dc0824117858e19e401b81850dfa0adc18c4105858e0b2401983cf05ea15c207fc7c704cd039e94f8ad081c30634782409989a63072032c06122b619d404c804b23da0194062c539081e22d2032c061009603840c2806501fe03e406286171a4a0e9a062c589070d019603086d90d220d3c030804b0b1202842f386d90d22196c03286270b6e160c954811701ce22c41fc812f031a0312073c061074d031620289ca80cb0184070915b09c21e941d3404b81320184032897d020a49c407085b7009613842c280c500a601346cf406580962b242d6810101ce026403085e70db21a4432d834506e62b7403286270b0a0d6c058851680cb1a4436c834506e62b740708061009613848ad87c725d2216c03241058ada4a82025c5b901c2018404c8ac90b5a040407385e7085216dc02583450db219d44d986fd22b615b420d80a1030a1384348837315ba041445a8516820b0dcc5dc814d029e46447c881050c4e16443e380f70856282a082c5f30c32097c0ac8f87077e282c291842a80971b6433a89b30dfa456c2f384290ada106c32985b701422b242d6810124e20c0c18292ef0be618640a7836702b21f3c5a5804b0a460e22080c20d131a26ca073c0e70c2e49c2073c0990cea13840738181029e2ad445a82c481cf038404c85b901ce061407f80fd0cea04040a6814f2322185c36c86910cb613ec25d86570aa216146a789ac820316e403080990cea196c34880e7122e33e490683450b5a0c0430b85290db216e433a85b709f60c5c13b80990a32038403085b901ce061407e847f0bce196c9158429134207540b5812505a603cc38d81010d320d8c8f5410181e60c7c8f2874c81cf1b6433a86910cb61954329861709fa0be426540998db216b42dc915b07a600c400f85e701b615b421481eb006e1a446c084e1005e01844ba8065830233e428b406181c206142d685e709c22b248ad86d90b72299403080db07a62cac018801f0ada112c21480a503d501862db809900c204044e54061813203840c2806501ee16dc2dc88b102621c240308f108133138407085ad0b6e061403280f715921b642f38a650c4e17cc05285b90092039c080834510f21cf44588375082604c438488470b1214ec17b828512762da4463821b03b60262080c65b01c2061403286d901461a441b98add070a) (ReplayFast.packedGroup 6 0x17bc32d803f1c0a357c08d826283cb16e415a8327002217bc253907901f246120c5d07903ca0a248c0818b1f82080443481e5002216e419385ef0cb6357c214864b1c0a1f8411b42018b1243446af41fb8092357a0fcc28b227e18420f2c11d056a0c9c2f781b104c607948ab913b20f107962f782b50cb60c9c131803f1c0a36dc0c5c11d0b5a16ac1bd907882a716e437385ef0cb60c9c34986b700a6047415a81530d6213540fc818a82a71b9c2f7865b064e1a4c35b90790502014c0f240858262021208ec6e703f621c40fd865b02a62224004932b0d220ad41a385b90ce607942db81b10d62325c18a81e903ce16140248947023a05aa0fdc88909b2004432d932b056a0c9c2f78517180a029409a858b20f107e615a8dbf036107962c59181054d05fe15a86e7064e17bc32d81b101ba357c01f86b7088a110c4348f591b6d03ee34687e280bf267402f8b170b6e022e04580151639022e045806f133a017c0328b168117022c58e8b1f01f6075494f8ab681f701bc18f8b1f01f6146c589851901162c740fc817f002a2c5c33c80a10b72144c62188250fd905fe0fc8b1f1636022c58e868900de03cc58c91432252206207dc08b163a2c7c0fc90c11fc1022e4ce85b7162e017e0f081f91632017c533809f163a022c8b087750f022674334886521d9022e0fc8b1903d6267202fc08b163a1b7c037805f20f5022e04d8819221e47ec55b406f933a004458b81e100de2c740458a67013620643f38011162e371458d408b80de2c740088b1703f2133c58c406f83ca004458b899d03f207ec0bf8cef1632299c0fb81e10cd208e42b2889d03d6022c65b8b1f00de1d4c3c187f3043a43b49218271067217ec07d417f83f617ac2de817f125e2674584807100222c5c0fc8b190aca0784101820104120f6438288a88413004472a874f0e0a388a100c01116560824295838b0401082640292c50ab1080e0088e590e9e1c147144201900e08020fdc011162e28240f181fb163a07e458c899d1d961fbc38d91e305a6299c67787048403179472941fb962e28242f181f9163222bc4ce41f98b5a2c5c0fd8ab70b662c7404d8819221e07e48fd41fb8b5a2c5c04f85b3163907e60f0899c83d715943348cb70f061fcc87692372485033e8ad8659006e376c06741e58b7a2c2202fcab7058205540f58b1d00be07942da8b190cc21c1465741e5933a079418f41eb933a2adc18f85bd03cb081458441c98a8620ec7164085810a26b20e3c69123cd06e61a3860b0fb506de28a803f0b8506b604d88190d0e421c57b41a789a20c7a04dc1a70dee06e40e381ad06a606dc0d3809b23862dd45df84df2361071e0d681a700220d4c5da41b98b6a06de0d681b38cfe19841a98bba835b069c00886830cfe198432e86290c564c4c399928b062614bc6a2872322ee2b5426b8abf0ad6292443041a7834e1a0c33f866106a619ec90485b51775069e18f80f300ca1a0c33f866109a21c8c2da8baf138e446c5db41a5907a18a431991f0832f2ef40cb8b1d034a0c7c2e787a1233106965748011176610bc5de419784722ef42ef8ae90af2065c3c7879121be1bc40d283451522478c4e541a58fb6147c2f992831771065e16086dd25ce4d8419588710e510006000827c800f000400341938002065a0c0c0011821003e000800e823f00048a540fb800246a206dcfff041901b62bb818103da16cc8e8806d13a60604036896f0bc62e043f7871b23f62642036c06d0d72006c0c082bb22f20c6c04680db08421b5c335861f083e03ec46340db80da060400d831b0d72023408f83d50dae036c1e98031003e22142138fc30522396208fc06d0036060435c808d07aa1b5c33585770f0a16cc30c861f0c4a07b415d831b22f21cd48b8841f01ee03ec4f480db165613040a1844b05c6047c8bf830e813b0f1c9a6406d80da159400d818123a2064c2f1809d14420afc5348789130102760d2878506161ae404683d50b6606048e8806d0326178c5c087ef0e360b3c15e814323f615dc0f6801b012a2ae40d38299137a02720d3c91309a6273a0d2c18123a201b40c985e317021fbc38d82d323f615dc0f6801b1fb21e141858ab9053204a448941938302289a0a1c6d70cd61a4432c814280db16cc00d81810d7202342bb8b251472078c0f689d3013a0a640368fd9078e27620c4cbc505350606095852701e62e7c88d89c0819f1b5c0c087c70bd61b5c33586910cb2033c305841f0e6a0a2401b8e0504c506063e385eb14ca03943ca8627014a3804168804d1f1d05fe37086b5081505c68ad86910f7a1184639412b812a1a4401b851726c5047e4758b81023e0e845bd411f8afe2e045e84105803630a206fc7750d2a0b7a046cba3011a037c39185bd17aa2f344eb831323aa446a06fc5b9144a2d6205fc5df0582262a046c0bf0e46037c57785b515e2198404680b281c307844cf40df85822e6c4e085b503c23d245ce40bf8b722d2205ec1ed01b902ee8b0812a816719fc40c910f23f62b7a047c67f1032443c8fd8af322de2b42046c1e11321022e0fb8cb703c24592044c089047e090c6aa40899a1608f4686408799ce306411f8fce80ff0bb462740538a26089a017cbdb13b607dc55040178f0a0df417586b2802711bc713400d99062fdc0ad8c6680170c5c09880e08003))))) (q (q (q (ReplayFast.packedGroup 6 0x28c45c8375062a1b2c054920b0cfa206488780d101a6450433b40d38cb619442b687cf0b3204ea068c65b0caa194c0e38676806700bc04788630142014c339915b04b2483436e82750bda1a441d483ad015216b4652807d2416160c2c485f30cfa206440f910f0dde00cc15e80d1017a3372019c65b0cae47d425a803281a347a451789f301b20e3205ec96d0bbe2722054d20d0cf64c3c9668c0d0bbe331a050c6dd0a2a1274297848e811f00bc008802f00a616b4004920d0a1e47946c6402f817a014c35c808f07aa0234346802f01360d9c40c831f0a0a0342017c02f017a028404f8aa5013e19ec0548a3b0cfa20648879100805f02f402986b9011e0f54046868d01e600bc04d8367103203465a08686805f00bc06e8053017a028404788630d720f54046868d09b22e3c05280f316823632017c053017a06e4050808f0422218c04f918103da3b1471984d9094630147e0851720f24cac3658cfb02964de40178c6e817b0c4c04740a18b6a023a034d1ad00d1023e993808f0a3e218c3018d910ce203742789181064e17ac15a8fc1165e0432047d32710c6180c33886dd0c1a01f2042c69106ca49ba041c14f01b901f636e84fd09de1f2a030d1fb20de2972029c53900c201f443c809f00a603740ea8635151501f636e85130e7e0cfc31f863b0562139427c87cb1ea23012030c0530f1602f2029c65b0dba1cf48d2837d0a72103c3c580a11a6a07146b9404b866600dc179403f83420602005c0270102002c2c48011007e012c00a403f804e004404085ad0b6e002c01f80ed238e2ee40ea8eb106223e440298a63150605a455740278b6e020400581d50b5a009c7588311002a3e445dc8053156629bc9818a62804f004404085b7007e002c2c4858503ce07a40ea85b90b5a009c03083ff00fa2ee48e3928f01061dec38d910f0de21a643d08085011e2e5c2ee8bee811f023c4dd811b1621023e6eb8b38810b2c0c58389bb15b5020e8fd8b03160e2b6c4dd85dd030501f659583ff03aa196c0d98819221e1f3418f82cf05a647ec31b82bd0c5e049424b8d21011e1d1c27384ed01a226a40ba9157016e3132013c0270056034c06a80db06aa01f404282bd0e8101f65dc889b121a242408d88aa80c302042db800b03aa16b403082bd0592020c1dd808517822ee4167877b0dde336403e4085935e06ca03ec6650b2615a459c9303160501862d6803f001616240f380370b3616140f485b90b6e02042f7865b065e1d0434d911f00c2260c03e4061a56e073201fc06100160754042803f0b1216140f381e90cb600dc08e82bd065e024404b8e1711e904764d7809a81db162402540618b6e2ba42d685b717720214040800b0b1207542dc801123f61dec3ba86ef20e601845858b39134e2cc42b48205126e047433285f5235617e42c9851901d90476008804b1679046e332822480c316dc00581d523f6443c3d08085002201846eb8bc0810b16dc040800b0b5a3ac418880150109014e0fb82bf134e4bfc4cc400b8016051c01685ef0b5a046c08f89b3023a054c311803f0cb6205401b8053030e25740e7939b010215bc01485b90b6e00441928c8b0e1205640a4815682b30bfc72d817282a7099c12e86a90d6a08bc313912d089d047608f811c828f047c01b9044823f002c0538091028e19dc3e785b9023e16b42944147806e002c2228583023e02443f280810b7201242db811b007e16b42f78add0c461a9463087410b16295c0d5802d064a05ac166411f801600fc32d811f006e381208fc5b70236020400a8c4106a216e4024800b007e16b42f7865b023e3b2431182551b5a1adc21e8311206e40e46fa903501e239e208fc5ad0bde047c63086a51949047e2db811b0102005462085ad17720d4400885b90472005408f9209259a3fdc4e5819d1779047e745853b204a4014828805d135a27bc4c489a713be09b407784810f3e147408f411b82361b64005803f0b7216b42f7865b006e19cc8ad8171028e075c0528e05083d051e2f7803703ae456c36c838702ae18643ce411b8016004403041018a7e0762071c6d90eba051c313400b8b72038c05085b70102002c0a6810104ee19da080c0e325f200440328037023616b42f7904521a2040208dc0810b5a16dc07186230d4a3184050800b25f2046c33b86530b160c0a08dc0e30bde188c354826725f24e1c34d865b0b06015441a8c81065d0406347883481c716dc04083110bde00442d685b90236038c080938d00920e1a08dcc610b3e084476486a525c104062dc8011014216dc2d680e31f2206f408d8100823b18941c3411b9f222ee40fb829d14ea2a0c24183b0820302842db89ca81c716b4434820f0b6e020418880a1010b3e445dc89cb03ee2a42040c0110bde196c44483270dce054c0c58081010a038c0ac8517148d038e2f782b5023636dc08e8a00810b17bc15a811b1b6e054c0428c05014a42746af8589089502160c588890102056483c40818bde0ad408d8db70be6062c2dc811d0b5a16dc0a986e7064e004432d80e301a211ec0f2803f10de1adc040818f10d204047ac81b103aa0804183870920f2378c175808484030dc41df832b0e8a1d5c5aa41e595ae3d6400e80ab0269046e2dc82b5064e00442f7820110d2046c3f081e501a208dc56b411b840221a415a86e7064e) (ReplayFast.packedGroup 6 0x1ce02883d5004201ca03fc03d19d501ce6be8bd31a7901a65e98d430182351a033c0210ff2011c0b480690302019c02883d502d201dc38787710e0e462c3938ca31a3e350c0ad8261049204f466286bb19960b546b28db506b22fea034c05107aa00843fc804702d201dc383918b1afa2fc469e8d19193e09b45e98cc502b60914039406780a20f5401087f902d201dc38886cf0e0e462c32d8659030203046a38d23194e09b45e98cc50492056c0398239136e4daa02cc4c100010146033805119f603445ff83e107d2016424d8dd880cf33ec0688bff07ce196c028806709360ebc675406780421a8c355806680a333ec0688bff07c20004010863b0d461aac31f807f09960144033c6270b524df2028c63b19f6196431f800101a22ffc1f0807f0996052c32d8b4d07ce019c1d7861d18ee03e46f58c0d00a201a2033ccfb01a22ffc31d863f00020f8403f84cb08de052c1f38021020631dc63884410f66019c997858d029202d2081ccfb01a22ffc00083e100fe0f9c31d86590c7e132c0a5865b169a37ac6068051023e33aa03fc14b0cb21c242608c7d02c63672034c0210cb61abc35592c280a3008435786ab00a2409a02cc0d10cb60ebc02c40018c7618fc00084c480b3081c1f383e11b85000635686a30ab6053403f8103027201a430b8059022211b4000865b0cb23272000c0d10c76196431f83d3099216342d1800107ce1c240a5816318ed0006077805d0cb237346a58dff007a00046dd82eb062a0c440aa83590d7501a609c80210cb61abc1c5878d235a01a405a814719f5053609c80d1020601fc23f80210cb61abc6c583e102a635fc1d7838b00ce1c0c24d8069028d04466fd80211b1e04e4068810300fe196c1f383e11b9e377c1d7844108da019c99784230936317c6948169022104e631d863f098a0fbc03f405980fe01641f7818e80b3034408186ad0cb61a8c32c8da90ab60f9c1f0815d1b36367402c817282230b94155407381de01ca081c63b0c7e132403f81031856008460786af0cb21aac0a58bf7022248fc6128bf304ce300c121880f04f6128406841039826058c9cf407f80fe040c615407f8206008435186ab0c4e18ec31f87f9027205346f8818700421964068818f07da362c6fd8da91b9a116c18a807f007a0bac6a5818b1b75063e31d863f0989001e10c80068317068c13782190325060e0108d39043235e20a6c1031be2008409c814d0ff2040c0c583a5030611aa0c5c0210d461aac31381030c7618fc0c3c3e51b9a16a426241839bf6116c0aa81631d7a320c24681bf1f7d06060108d87181e03c46c141398c7618fc264412f80421752081c63b0c7e040c09c84c8820706046538103029631fa081c111030604bc081418382c63692081c0210d5a196c35786590d56309491f8da51a4649e4133831702064daa0c0ccff0d461ab42ab8549063d05ae032863503fa06cc88881ba82d305a40b58c030432341a0b5c21b0bf905a60108c0f1a1a085c699413b8042196c35786ab038204ea044c0210112312461e823b1889056610d932882af008468680ef0cb2334403a8d0702aa056c688831505da32320a9c021181e0f9c6be414998de07fc751414781a2069c9b6413f829631c208ec11d1b25009660d8c1f18060094603411d804235f46bf8d0d004a34ca074c02101de03a46244047823a306c0238c0282770c640f6411f8cb60fac3cb405b80b6008432d86af0d5607b42958831076e110409a411d807a00ec68c411b8cb619640f6869e821b310404f8a6a8213196c5ad8d3b267103b69b58c6c8043008432d81ed19ae00841e8405980b21e5a06dcc07183e163c61840d986660e42029c2bf066a07843bc403f83ee1efc87b805306ee1dcc19e8297053e17ec084803e81ab0cd41bf40d1944a1c8c00880f301aa034430380d9013620643438b510bbe283a06cc0d514e6198c33f8819221e283c8f189ac81ab1c8c0088b5d0a1a034450a89ad03b62b2c45685df16c903460058722810f02540328bb301aa017c068808707aa2a2c07989c50cb2234c33985b302e22ebc0fb89f91456033c5b68bb10bba1a2c2b482df10510356032801b1765021e0328087176503460328bb30dae4164571831f129627140328bb3040a021a042c065177a1b5c042905900ca2ef418f85772476253c4e481e105a61df4380815f010f16f43914085951e01945de89c903d616cc5db4065810e0194042809b1032443c07980d10d0e176c4e48d9915cd0346345913901510196032802f010a026c411871f103e1bbc06880870ce60c7c02f8bb111a62ebc1ae85690cc20cac36c927103b204fc2f98b5b0b2a164c0c28685029a07d41dd87a72189034e33d82cf0c6a1c6c9668dfc81a30344032c08700ca0212068c0870b6a1c8c0d3802f0ce60c7c02f86d9027d02a634a81a48147027c0798cc88143456c071408f86622cca043c6c91c4203740ea80870022287c0d24087805e00440438373095d021e2f58085159219cc9898a510f8e039416b84a526310216017801480a71c9434a834c8067339c04384311dbd00be0198081005d00ce0178009011e19cc431803322b6185c03e4033805e16e401982bf05822962019c0530ce600bc32d915b010a023c2f680330892112c42388630142096433d86dd0d2216b426c807d0c32)) (q (ReplayFast.packedGroup 6 0x34641800f1fc20fec2b09204801f33940008165000218ec31f8a40800f001c000863b0c7e0fcc262400d8002059c0984007800e034430b81a71be23af418f40078d5a1a8c2ad40058002196c9b3400180421a8c355800100a216d400380050942043a002c001000e06bc009800d00a20084356865b0c761abc35186590d5618fc00e862708de128c24c844709960014175840306221f4455e844d01562b5c7c784f126d63992002c021182635d431d800d0c7e01442658007001e0f540168daf000a3e4200ec001000e01442da835a800f001c00786410cb200743a08058803b00840038d79001e34e41368c1701de060c02883d50cb60d64154876f240e33444068079007234540aa874f18e9001e35780210d460dd401180010a72390c30b801d00a2004c007800d07aa008432086590e824e7418887f91b4a35d465f8f911b3a368422b826f0336001a011c63b001e190432c802325de008435786a306e9008e35780210d460dd402e401d87fe000401086a30d56189c23e85f3001e196c357865900ca49bc295909d02d2097c4f189eb26d612aa009c0010026003431d863f0231004e0098051004a00341fe401380a2009400e8047001e05a40118001012600341ea802109461264009861704d200a437c8239267e0472014c00f02d2003402883d5004203a401d80c31afe346c0188c52803b014400e8023001e0f54010865b0d5e496c0f68f8f047200d402b805b17a64e8a012c051003a0fd4356865b0d5600a40078169073e007411180510b6a000401086a30d560fd431385f308fa009403281608077003c0b4805107aa00846c18d431a3e315c136803b0063090c99f4023803a003c11180510b6a000401086ad0cb61a8c3558023073e0fd431385f308fa0584032802502d200a6295925b089e08a2012c65b0cb227ac29089e28047014432c800d001e16d461183d500021ab43558c1b004605a40128c3108fa185c0b08449184e019421289be8047003460f8021181e196c357925b03da2fcc7c78239105e10b402b871717ee1eb40228c2a803b00040d486ad0cb618fc00e85f3004600c4000851900421abc3558c0304be019a011c029004600f202dc021027e362a011c0510932008c00780210cb61abc355805b063205a43cc808912d900f635780510b6a0004355801d06b617cc0d48519004200f412f806900ce3432034c001035201d4039806880eb00e401d8a7118d901ce13680210d5e1aac12f800f02d201443fc81750b6a0f5400085190cb6196403b87072316019c0b583aa80d3003c0b4805107aa34e4697826f1a0e00ec11d933e807b1ab432d863f00633b1424391268053014400683fd0c2e007600081a901260144006800f0b6a0f5401086a30cb21aac31383f50946004c149801d00ca4ae41a38bed273a0c4401e811b1aea3e4411c8bd2803b014401086a30d56189c250800108de003c00683d50c7618fc2a284cb09b6007401680291aaa35c4697800588ce0012014c05100421a8c355862707ea003c0148dc71b0637b46f38d4304321d9a016c00d1bba4e842018d9c8053008435186ab0c4e01441fa800f07aa0e0c1de87b124be215c388875f1b26374c6a8803d19a10076007800d183e308c6058c3101b61734208400f805a0074028800f0946003431d86a30c7e07242da821300522e2c249402d803a014400784990942000400686ad0c7618fc265820b0b6a083c0168031227a121a02ec65b0cb2043200ec0210d5e1aac02885b518c204ec12f800f0942003431d863f09964d641768da90212046a007c00d00a20f5400085190042196c35786a30d56189c2da80b90be64ab46528c6104be007401880671806348c6868d1b187e342c688805d08b209ac17682e9191a34540cf8191001e474c21183b70fae3462033c65b0cb201a2006c05100021464010865b0d5e1a8c32c86ab001a16d41f786270be6019c05c8c611806097c034d36b00ca01fa033c00d0042190435786a30cb2019c1ba87412739019e02883ef0d46008435586270b6a0d6c000400d80a20fbc00640598622365a006c05107aa000401086a30d56189c3fc85b507da0f240068dcd1b1637c401e80591a4e04bc0ac80f10e1e379c3b882a506b642c46b5887103f101660108d8b00a216d41ea865b0d461aac0f6864904722f4c6a5400d80a20fb432d814b001a00f4023860118ed00360a5805100420fb42da87f90d461aac02c865b00d21c1c393806703da3b14324823900e638cc010800d18e231fc1598c6e80cf019c02883c900421a8c35586270be616d400085190cb61abc32c807506b642c443881f904be4dac03fcfe10d4101d6033814b00b200046368c8d02b6098427b8cb280d301441ea80210cb601d40aa815b001a32543a7815902ad019e01086a30d56189c2f9805107da16d43fc8059000211e41ea86ad0cb61abc32c84490182019c05c8c61051e01a4023825f0f861844903806526d6055a033c14b004201443fc83d50cb6019c3e1920700fe01d403b8155001a1d3c0b440c180a2000428c86ad0cb203cc17e8d01215901a6028802107da16d435186ab0c4e000423c83d50cb61abc32c80b918c20a3c2d3825f1a5639c4032936b1a46044c68c4067804201443fc83d50cb6019c0f6823900fe01cc034805107aa00846c380c11b05) (q (ReplayFast.packedGroup 6 0x478c2ff8a2e801f00540148025001e00845a0802f013e23f45718bb5117e17cc20a80a28053027c5454025813e2a2c068802f013e00940d3835f0fe2003c5a08c2c804b1bdc010c4f1001f027c068800f004203740ea802509a218d4550402581ba0754017809f004a41bc554402581ba075404f91071032443c0304021801e034418f8001034e00bc04f8bb50be20c9c545802500420012012d107102e41cc46840218d26144c52a400f813e00bc5da8001064e027c00785f11c160014010835310321b1c0e88ae280430004193800f0be2382c00285151a3a027c52e817b04564a7c0ea81fa801f027c01788fd01ba075431a8aa717c6010c41e4007857e0cd43bc40058052001404a8ba2800b00a40088005000e2f340108cef008216cc5e4866913a207dc15f80d50061001e0148031000e0084002800f13ae33bc036898117460db46c2914c801f003c0028ba0801f07840188007004200a4677806d0b662e8c344800f153245349328cd3157d003e014802119de001c1a6810714b5001e014800f004a1bdc0034025801e16dc0028029147a178c01d400f800a003c0128b29008a003c2ed8b26804b00140168039004900b62db8029007e0084677802d006a16cc5e48a990bc20ddc6698b7a805b00a401f802d006b27442ed89d4805b00840148cef005a00d452d803d15dd00fe5d1806d0a4e2de42ee8bca806b00a40108cef211e0ccc332884321f614648bb80350082178453c40358cca0ccc1608034807b078401f403583ee0dfa010c005005a2544010802d05f5001603280050062026c5d1924515bd00160148011000900b601a803d005a02340948dbd138101162db8b22808316dc54b403d805a03442de802d011a003c594812917ea2bd201dc011179900e60088028805b00b45d080290a8e23a426b89dd15bd00d60148011173500b6094800f0b6e017c5cd806d17462fd456f402980762e8c01c803500521d6c5fa892880530c7c016803500762e8c0948bf5005200f4068899102520784926815e807b16f4016402982522fd4014403b805a00e42db86b900da02345e1895513a208140144039806a00b42db80390cde2a5c15f85b713a216cc5e4866903ee0dfc1968028807300b436f90590072443c3d0802d00da2e8c01a8d09174600d46eb8a5a807300e405d81e1130100e665889c0806b003c01c8035126100e6007802d0b6e2c8c0368ba30d122c8459385db025203846f94035801e00b42db8b2300da2e8c3448b21164e176c34c871b0dbe41644cf8cb114d100b60168031801e017a016c31f15be0b0401691fb0e36208c018809b000a16e40694031805a475401888ad004b00945e6402d805a0104018d1d50b5a2ee40188ba30db22f542b48673017e002c51e4031a11e0ccc33288430d8a43ec2fa8be0805b00b42d68065036649145d1402d800a026c922802d09a20232016c09b10461c7c41086fb248a44641ae8ba30a320482002c00f000a027c54b400f80620c7c016801b1742003c0178ba3002200d404d8819221e35bc4d28aee805b006c5d0802f174600e401680dd03aa25c4073403980762e6a016c02d19a600e201dc01b174200b40db80dd03aa00bc5d1865f016500e600d8ba1005e2e8c4458de8806b28dc4ff92c112dd00c62a3802d80362e84017800f005a03cc0d6402d8d2e006c5d0802f17461a245cf8fa10bbe2e6c0408a26805316dc57740258bb62f52007c00f004a027c54b8031178600bc5d1863506a600b40ea881903621b1c111802880630094007809f152e18d40ea86f701b900b651b802f1746197c3f8863506a621ec40c82410d8e00a69a98aee804b003c00d8a9d179a275c41c8bd4801f003c00d8ba0801f00bc5d1865f0d12020400885b901a2009431a8353144e076c0078818804b065454a89f515361344368402389a216e406840218b6e255200ecfc1056a0abc19d401383ba4b92007c96f13aa00442e789ce801b3aa45c68dc51729001e6788e410bc6286a002c2d5002900060008007001e0014000800d06d2004c05a86af0002001c01086ab0d460124009826719f6196c32c936b0106051a002c0d119f600040028da5003a36741ec83f71b35007600080051b4a03f400e846d07e200846ba8d11000209e47c88215036a055431d86410d5e1964355863f222e05dc64c84c9028211ac6cb81af088e097c6ac8015047628c2002c0d119f60f741f18d9d000a366a00eccfb00021ab435186590e12336c292400f80421a8c3559252801b001c01086a30d56189a003c0010d561abc67280070cb607b402688310c7e008409a817d0c7613240008ce50d561abc003865b03da013441881c302f2059c010813502fa03d463281f1001a18ec32087b7060a003a003c713001a001c67280010c7618fc1f991930002008432d86af0cb21aac291813104ce03b2006c00100421abc355801309d20032009d385000100360008049000233940068167000e004c00e8643000e4db200ec02118da31c41218ea280271964518400d800e339400080210cb61abc32c86ab17ae2314133818d001a03b2003c713000d003e000807b19ca059401086af0d46196403188630865001e67280010d5a1a8c00380d1001e059c64180af034d003e00086ad0d562f5c07580dc800f001c28c806519ca17cc00086ad0d46) (ReplayFast.packedGroup 6 0xcc36c8603003216b401585eb0b66020c313829b012a16d495780f90192000c0c4800f222a075407f4083812a0272015c1ed0b66030c2d985b5006603441d780b11f1100662da86030db246948ad80190b5a16cc0018033012a028c28f80050d1a034414a832b03121f1c3d280ab018642e41d08082803303440198095003200ac04b80c901ae129c67e80050b6616b4047800f0136000c1d98483185d00ce28f8033050602440c4829b012a16cc05b82b7006e03cc2d68003095e299407284750896137400740b78b66025407985ad00cb000c0619115001d00ce04885e90a3e062430180950db2189c248849f0b6616b42238003001e1a2c2ed85670066098c07980c3220900ce2f486d90c0616b40c486270b6a1ad4019845114c900ce2f486d90c0616cc0c486270922147c24f8447001e16b400180910b6a0d1c564831101c202dc019825d00420e4c03240e18bd21b6430185b31592147c1a38311051a06243138491093e111c2d68091006e07b40198d4f004102462f4851f0312180c36c8691012216b42d9800304e603842b9862714ca110c21b8029068e0a341448311001e11c42638e8f006e0082070c0910a3e0a6c14180f70a81020e845808281bb1a3418f8ebb00bd01d61c9807481030204001801503c203743f7871b23f600ea06ec081000600540f08dc5001d036e008800380062eca06ac003032d034e0018a908197000c5dc40c380064daa060c0030fbd02f60018a448177000c6b640b98006358205ac003239502ce001886a8163000c5bb40af80064552055c003024d02a6001818c814f000c90d40a380062dfa04fc00323a9027600191c68137000c460409380062202047c00311fd02360018a828113000c511408380062c4203fc003155d01ee0018a6e80f3000c4ef407580062172037c003146101b60018bc080d3000c56d406580062812028c00314c500ee0018ae8806b000c44d402780062662011c003137d00860018978803b000c4d340178006262200ac0031395003e0018bbc801b000c004810a800700340108002801b003c001809b1032443c00680f30046005c95e81db0152020404d881901e6005200bc003001e020404d8819001a03cc0328a2f0d16005416085ad0136205c839881f0dde28cc516865f0ad246ac2fa8cbd0b26146425483bb1a1d005600b8686801f0194001800f0046009c00a809b1032443c00b92bd00be4914519401793fa177c573400f80ca005404d8819001e4a3c343400f81e60036008800380ca008c001806d176a0d4c0368819221e005c515400380ca000c0368bb4800701b45d8803b00ca17ac001800f002a128419382b50039000e01b85eb0076019400182b506f20034250801d8a9e16d42f98d031fc2079428c8515155500362f58041004605bc00680dd0362357c01a849b24aa029c59d801c800717ac01d8041000601440368ae280a3037424d86e500ea01ba001c06d00ca008c0ea800d0942000c57d908700d20662001c6e506a6207c3aa80350006088414a814f0be613fa006c1d50dca0d4c40f875500ca008c33d852b001a00d400185bf04420a540a785f30c0a25643ab400d86a620643f3806d15f600340d2403b863e0d4c40c86c700da143401d8a8b00f22b8a01dc353102e41cc03f832b22261464032807b000a1a4c2f580370cf212c40418051051200ea041c4b1056a05448b9407fa0f20d4c0368b17248a2b8a03dd075065601b483c863c80f31ebc67a406980da2614034808e801b01b4006929f033101de4bb810101c9008e03689c50046263c03c887303aa01dc88388231032423c02f89c90b9e05fc4b6407980ca2732011c02300ef01dc008831e80ef01b44e240218b720082034c6e500ea176403440258a2e0092036c09f0136206403c81d5221e01b44b8807680f301b406e4077a3f62b3a039c5f104ce1aa40ef406d80da027c04d8819221e1f9c6e291fb15cd01b6032809f013620643f3881b00da17c40f089ed1392176c68b8639073e03cc6c28073008101d604d88230e3e257c8dd845c80e7032c12a82c280db34ec8c6809f0136206488791fb13f901a619990871bd2140c9424017a57a2b8a009c013012a0c7a009c01b00be16dc04385b3012a01a417280f303da1b5c00b9059002628b40f589f28027178c14c8c910ea61e84009879b0139005e00d85b7010e16cc3358c291236253400b8ecb0bc6001439680fa80d3078404340679cfa00dc25780cf025500be2f88515005d018e173800480c30184031806704763f9c1f08fe880cf40641f0894880c701841f383db129208ec7f6406180c6018411d8e6d07b239aa031ce53047639a202ec36100ba018c72982431c1d018e03082431c260f6470840619caa0f6472c405d80ba0f9c1ed8e1f1fd9017677783e11fce090c776405b96960ff4068405988aa14ec0e988cf07ae0f641cb40018002045202bc00102e101460008136809b000491c40478002184a022c0010395010e00080b080830004503403f8002368a01ec001147d00ee0008caa807300041784035800228d2018c001071d00be0008d1c805b00041ca402980021032012c0010d6d008600785ad01a2003c00881a7063e002c032928f155a19f400880f31b1a02f440c910f071a008454785cf13e5008640f86ef1032443c03281f7199e)))) (q (q (ReplayFast.packedGroup 5 0x1406880430eba00cc82c841d004a07b415c82eb05d2189421f8059099500ce36c875d0656349400b80950065010e00480350032008406886170b7e009636c8024806b008401180950a2d007637a801c80530084011800501a2025428b81d9065621e400b8095005200ce00680dc80531b6433a84fb0c2e009682c82b907bd008e33a80c48043006436c8b2b004221c429c91a509e60e6c021402180322cac04b915b001219d436c876324de16bc21c801f0b7e416489b805a802f19cc000800b00320254019868b006a032c00185db004a47f400b802302660bbc00a40178016000c00b8513159217ac2d7802101c6033405285f324f212fc3fb40258016009404a8035000600cc04f911503aa012430b861900e602940144049804a002c01a80190b7e002c2f58499002e0282012c0950bd61b6434880370049008e0348107004500d62de800b0bd6006404a86d90d2200dc2709363095e045c06781431cfa145a019c00b012a1b6400785bd01a200c6042800f15f227845ee820520b22582015c9291222247c4f88932803b022400e8068805300dc2578184804319d48fe8ac900ed005e01a800f00ea000a000c0170cd6041400b85bd01a2008433585b700321b643488c9b119a00ac02b87ab0066019c00084cb0fd2059402483af199a00c41da80551b3e0dcc313843f005101262db81ed0026378c1b0873503e60142000c001002e16dc2de866b0032015c06880210d221b643d58033096613d40268049009e21fa026c0170b7a19ac00c805700421b643d584bb00d6000600b85bd0cd6006402b80210b6e1a4436c87ab0066019c01588cd1936456c0b386910002013202cc4b900b20d84028c06112d901360f680d1018e191c0a283d300b201744b64033809a4b12015c02104ca005a010c01b002d004e009853a803b078c8fd877b0eea1bc48fc82c10245005e00c86d9002e4d0499e855e802f0074005809501e60064065801d01020c447c880030042005c013c5db001d00860fb8051072601fa00ec00f0032032c2b480950db203cc339801d004e02fc010401d8ce601bc00c80cb0ad200742f481db0056024c02889f1100208b403d85f3052a42bc03e846f1b6d00ae00c80cb0db219a48f1877b0eea1bbc3c090ed06563144921401d8032032c36c801d004601a4046802b086a0c44040808923c61dd43c088f90656003c3398c51100100ae00c8ca0803b007400580d500dd007600185e10056030c04181e1002f020401380170a6e0072015c0030bc20064065919d000600cc658802a8067000c2f08019019615942bd86ed012a01e4013850b1e7900ae8fd80508033) (q (ReplayFast.packedGroup 4 0xc061806f03da178c37b83af017616047ee87ef060e1c6c8b080d2803f006c054401d80de076c00a4019801237ca00bc07101a1001628880048027021c5da400d800201b2004c01501e6036c007800903ba01bc05780b301e617c401b80408013002405780b301e6159c01d800d2606022a006c03b0d260d640178415001a17cc4fb400d80de00bc02f400981e602cc399806c8003000400c8009001a004c88485be8027004c348801d008e005c194401d801a034400480950db200c404a80190cea005c004800d0db213ec3ae80131a4a0ca401f80d1003a03cc50f85190656007c34580d120b20e44596868b013200aa00fc68b012a005c00486d90eba004c6928329007e03cc50f832b222a0b7475d8614803b032c00780030172027400e400d802e002400c80950db216f4065800f0006030c006875d1a4a445419580bd016a091c060400d802e004c3488047065216f400b80090006030c30c8019019600345c087ef0e3622c400f4013802e002428180130b7a019200fc0a905a5004e004867500321b64348915b00420f4c01680130eba0b8c3c285be8027008430c801922b60f4c2598017001207bc00f8691007a034456486750db216fc0229059083a04b489b80390b82004c48840218db200d401480170cea0024010802304ea) (ReplayFast.packedGroup 3 0x3644c7400b800a017c029800f00161a242ed82ac8017000c36f85bd006e4164098816f129e48ec005400fa2362a3a005c0171c2900262db8002800b006c001c009002a0204037800303b6002a001c0010012001400880810186029c0018018801703cc00188ad0075002602f800b001201bc001800100da1a2434387a112c60052005c03b0002029c2f580090006012c03640038016009c001400b801601bc2ef800e801b0afc333837e800b006c054801f000a006c01180d3007605ec010801d0e960cdc006401f953e007a011c01f0dd2338c092830702da05cc412882b1d85008600d8080803f007c00d80110102))) (q (ReplayFast.packedGroup 2 0x1c00580010dbe16f44e6905903c204c42d089531dfe005c203400b800619b400085b3152627345dd836f1962159406f834c800f0014344805f0016003c0f08015000e00444f94015a36648d2008c0030aee07b436f905902623bfc2d987fd015a3bda007c005001d002e002800b001f1a2402f89c90bb6) (q (ReplayFast.packedGroup 1 0x2400780050006004c02f8a8b066a16cc5d781f70019003e00180050dbe004c02f90591a5a2fd4571400b8002000c2db89c4800f018c00140018006) (ReplayFast.packedGroup 0 0x80f30a12001a000c0010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35007 : (runProg 6 (evenMask 217) (s35007,get4 s35007 0) p35007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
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
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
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
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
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
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h42 h64 h78 h80 h84 h90 h93 h106 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s35007 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,(R (R Z7593 u28 28) u108 108),(R u1 Z4 1)⟩,⟨Z942,(R Z5229 u93 93),Z942,Z942⟩,⟨Z1873,(R (R Z5972 u16 16) u80 80),Z1873,Z1873⟩,⟨(R Z2850 u56 56),(R Z6700 u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z190 u84 84),Z4364,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1161 71),(R Z5460 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2035,Z6152,Z2035,Z2035⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6843 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z386 u80 80),Z4671,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1391,(R Z5580 u93 93),Z1391,Z1391⟩,⟨Z2347,(R (R Z6340 u16 16) u80 80),Z2347,Z2347⟩,⟨Z3337,(R (R Z7069 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5094 u84 84),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u1 Z1668 1),Z5731,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6508,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3572,Z7377,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3863,(R Z7691 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5264 u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1923 u117 117),Z6004,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6740,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨Z285,(R (R Z4432 u42 42) u106 106),Z285,Z285⟩,⟨Z1203,Z5488,Z1203,Z1203⟩,⟨(R u120 Z2073 120),Z6208,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 Z3199 126),(R Z6874 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4802,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1470 u30 30),Z5625,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2423 u43 43),Z6380,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3386,Z7107,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z723 7),(R Z5121 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,(R (R Z5766 u42 42) u106 106),Z1724,Z1724⟩,⟨(R u116 Z2647 116),(R Z6546 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3615,(R (R (R Z7444 u16 16) u28 28) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R Z7743 u28 28),(R u1 Z42 1)⟩,⟨Z1083,Z5292,Z1083,Z1083⟩,⟨Z1963,Z6050,Z1963,Z1963⟩,⟨(R u121 Z2953 121),(R (R Z6780 u16 16) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4548,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5520 u93 93),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u107 Z2233 107),(R Z6256 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3231,(R (R Z6935 u16 16) u80 80),Z3231,Z3231⟩⟩,⟨⟨(R Z518 u43 43),Z4848,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1584,Z5655,Z1584,Z1584⟩,⟨(R u107 Z2444 107),Z6424,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3458,(R (R (R Z7198 u16 16) u80 80) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5149 u42 42) u84 84) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1789 u43 43),(R (R Z5788 u42 42) u106 106),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2722,Z6600,Z2722,Z2722⟩,⟨Z3689,Z7494,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4196,(R Z7823 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1125,(R (R Z5427 u93 93) u117 117),Z1125,Z1125⟩,⟨(R u7 Z1992 7),Z6092,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),Z6813,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4583 u42 42) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1366 u28 28),(R (R (R Z5544 u42 42) u93 93) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2306,(R (R Z6306 u16 16) u80 80),Z2306,Z2306⟩,⟨(R u126 Z3302 126),(R Z6988 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z574,(R Z4890 u117 117),Z574,Z574⟩,⟨Z1633,Z5700,Z1633,Z1633⟩,⟨(R (R Z2506 u80 80) u108 108),Z6464,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3524,(R (R (R Z7303 u16 16) u80 80) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z5179 u84 84) u117 117),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1827,(R Z5848 u117 117),Z1827,Z1827⟩,⟨(R u62 Z2789 62),Z6644,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3762,(R Z7526 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3824,Z7607,(R u1 Z12 1)⟩,⟨Z961,(R (R Z5237 u42 42) u106 106),Z961,Z961⟩,⟨Z1888,Z5980,Z1888,Z1888⟩,⟨(R u120 Z2859 120),Z6718,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4384 u42 42) u93 93) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5466 u42 42) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2053 u56 56),(R (R Z6174 u16 16) u80 80),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6849,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4716 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1427,(R (R Z5588 u42 42) u106 106),Z1427,Z1427⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6352,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3352,(R (R Z7074 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z651 u93 93),(R Z5100 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1678 1),(R Z5739 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 Z2602 116),Z6516,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3579,(R (R Z7403 u16 16) u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,(R Z7708 u108 108),(R u65 Z29 65)⟩,⟨Z1046,(R (R Z5270 u42 42) u106 106),Z1046,Z1046⟩,⟨Z1927,Z6012,Z1927,Z1927⟩,⟨(R u57 Z2938 57),(R Z6744 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4456 u117 117),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1207 u56 56),Z5498,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2083,Z6216,Z2083,Z2083⟩,⟨(R u126 Z3203 126),Z6896,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R (R (R Z4816 u42 42) u93 93) u106 106),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),Z5630,(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨Z2430,Z6390,Z2430,Z2430⟩,⟨Z3424,(R Z7129 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z746 71),(R Z5126 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1744,(R (R (R Z5770 u42 42) u106 106) u117 117),Z1744,Z1744⟩,⟨Z2659,(R (R Z6554 u28 28) u108 108),Z2659,Z2659⟩,⟨Z3620,(R (R Z7454 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4010 u42 42) u106 106),(R Z7754 u28 28),(R u65 Z62 65)⟩,⟨(R Z1102 u30 30),(R Z5299 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1971,Z6058,Z1971,Z1971⟩,⟨(R u121 Z2957 121),(R (R Z6788 u16 16) u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4563 u42 42) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),(R (R Z5528 u93 93) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6268,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R Z3235 u64 64),(R (R Z6939 u16 16) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z525,(R (R Z4861 u42 42) u106 106),Z525,Z525⟩,⟨Z1589,(R (R Z5664 u42 42) u106 106),Z1589,Z1589⟩,⟨Z2459,Z6432,Z2459,Z2459⟩,⟨Z3500,Z7227,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5153 u42 42) u84 84) u106 106) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1793 107),Z5823,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2729,Z6610,Z2729,Z2729⟩,⟨Z3726,Z7507,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4224,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,Z5435,Z1129,Z1129⟩,⟨(R u7 Z1997 7),(R (R Z6110 u16 16) u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),Z6821,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4624,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1372,(R (R (R Z5549 u42 42) u93 93) u106 106),Z1372,Z1372⟩,⟨Z2318,(R (R Z6316 u16 16) u80 80),Z2318,Z2318⟩,⟨(R u126 Z3306 126),(R Z6996 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z593 u80 80),(R Z5060 u84 84),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1641,(R (R Z5709 u42 42) u106 106),Z1641,Z1641⟩,⟨(R u57 Z2518 57),Z6476,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3534,Z7314,Z3534,Z3534⟩⟩,⟨⟨Z909,(R Z5185 u84 84),Z909,Z909⟩,⟨Z1836,(R Z5859 u117 117),Z1836,Z1836⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6660 u108 108),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3778,(R Z7542 u108 108),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R Z7633 u28 28),(R u1 Z16 1)⟩,⟨(R Z968 u84 84),Z5253,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1897,Z5988,Z1897,Z1897⟩,⟨(R Z2877 u117 117),Z6724,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4399 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5471 u42 42) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2059 120),Z6184,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6859 u108 108),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4758 u42 42) u84 84) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5606,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2377 126),(R Z6362 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3359,(R (R (R Z7078 u16 16) u80 80) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R (R Z5107 u84 84) u93 93),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R u65 Z1695 65),Z5746,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2633,Z6524,Z2633,Z2633⟩,⟨Z3594,(R (R (R Z7413 u16 16) u28 28) u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,Z7717,(R u65 Z33 65)⟩,⟨(R Z1072 u117 117),(R (R Z5275 u42 42) u106 106),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1940,Z6026,Z1940,Z1940⟩,⟨(R u57 Z2942 57),Z6751,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4474 u42 42) u106 106),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u120 Z1217 120),(R Z5505 u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6236 u16 16) u80 80),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3207 126),(R (R Z6917 u16 16) u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),Z4830,(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨Z1556,Z5636,Z1556,Z1556⟩,⟨(R u107 Z2434 107),Z6404,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3430,(R Z7148 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R Z754 u80 80),(R Z5136 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1760 u106 106),(R (R (R Z5775 u42 42) u106 106) u117 117),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u116 Z2695 116),Z6572,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3644,(R (R Z7468 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4151 u42 42) u84 84) u106 106),(R Z7787 u108 108),(R u65 Z66 65)⟩,⟨Z1110,(R Z5309 u117 117),Z1110,Z1110⟩,⟨Z1975,Z6072,Z1975,Z1975⟩,⟨(R u121 Z2961 121),(R Z6796 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4567 u42 42) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5534 u93 93),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2259,(R Z6278 u108 108),Z2259,Z2259⟩,⟨Z3260,Z6946,Z3260,Z3260⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4866 u42 42) u106 106),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1601 u93 93),(R (R (R Z5668 u42 42) u106 106) u117 117),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6446,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3506,(R (R Z7294 u16 16) u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z856 65),(R Z5166 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1808 107),(R Z5828 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2740,Z6620,Z2740,Z2740⟩,⟨Z3738,Z7514,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z161,(R Z4316 u93 93),Z161,Z161⟩,⟨(R u7 Z1139 7),Z5442,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),Z6126,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3055 121),(R Z6829 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4644,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1377,(R Z5561 u93 93),Z1377,Z1377⟩,⟨Z2328,(R (R Z6324 u16 16) u80 80),Z2328,Z2328⟩,⟨Z3321,Z7016,Z3321,Z3321⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z5066 u84 84),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1654,(R (R (R Z5713 u42 42) u106 106) u117 117),Z1654,Z1654⟩,⟨(R u121 Z2547 121),Z6490,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,Z7335,Z3550,Z3550⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5211,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1851,Z5923,Z1851,Z1851⟩,⟨(R u126 Z2818 126),(R Z6674 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3784,(R Z7568 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,Z7660,(R u65 Z20 65)⟩,⟨Z976,(R (R Z5258 u42 42) u106 106),Z976,Z976⟩,⟨Z1919,Z5996,Z1919,Z1919⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6735,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z247,(R (R Z4407 u93 93) u117 117),Z247,Z247⟩,⟨Z1193,Z5483,Z1193,Z1193⟩,⟨(R u120 Z2068 120),(R Z6194 u28 28),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6864,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4766 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1459,(R (R Z5612 u42 42) u106 106),Z1459,Z1459⟩,⟨Z2401,Z6370,Z2401,Z2401⟩,⟨Z3380,(R Z7091 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5113 u84 84) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R (R Z5761 u42 42) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2642 116),(R Z6536 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3609,(R (R Z7436 u16 16) u80 80),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R Z7736 u28 28),(R u1 Z37 1)⟩,⟨Z1076,Z5287,Z1076,Z1076⟩,⟨Z1955,(R (R Z6042 u16 16) u80 80),Z1955,Z1955⟩,⟨(R (R u57 Z2948 57) u58 58),Z6765,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4515 u42 42) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 Z1228 120),(R Z5513 u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u107 Z2226 107),Z6246,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3211,Z6931,Z3211,Z3211⟩⟩,⟨⟨Z493,Z4838,Z493,Z493⟩,⟨Z1572,(R Z5648 u117 117),Z1572,Z1572⟩,⟨(R u107 Z2439 107),Z6414,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3451,Z7176,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z823 1),(R Z5141 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1764 u106 106),(R (R Z5781 u42 42) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6584,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3651,(R (R Z7473 u16 16) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4175 u84 84) u117 117),(R Z7808 u108 108),(R u65 Z70 65)⟩,⟨Z1119,(R (R (R Z5421 u42 42) u93 93) u106 106),Z1119,Z1119⟩,⟨(R u7 Z1984 7),Z6080,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6802 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4575 u42 42) u106 106) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1362 u28 28),(R (R Z5538 u93 93) u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2265 u42 42) u43 43),(R (R Z6296 u16 16) u80 80),(R (R Z2265 u42 42) u43 43),(R (R Z2265 u42 42) u43 43)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6955 u108 108),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z550,(R Z4879 u117 117),Z550,Z550⟩,⟨Z1606,Z5685,Z1606,Z1606⟩,⟨(R (R Z2502 u80 80) u108 108),(R Z6454 u28 28),(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3517,(R (R Z7299 u16 16) u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u26 Z873 26),(R Z5171 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1820,Z5837,Z1820,Z1820⟩,⟨Z2772,Z6634,Z2772,Z2772⟩,⟨Z3756,(R Z7518 u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4332 u42 42) u106 106),Z166,Z166⟩,⟨(R u7 Z1146 7),Z5456,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),Z6139,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6839 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4654,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1386,(R (R Z5573 u93 93) u117 117),Z1386,Z1386⟩,⟨Z2342,(R (R Z6332 u16 16) u80 80),Z2342,Z2342⟩,⟨Z3326,Z7040,Z3326,Z3326⟩⟩,⟨⟨(R u14 Z606 14),(R Z5071 u84 84),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R Z1658 u80 80),Z5726,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6498,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3566,Z7346,Z3566,Z3566⟩⟩,⟨⟨Z932,(R Z5218 u117 117),Z932,Z932⟩,⟨(R u116 Z1860 116),Z5960,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2839,Z6688,Z2839,Z2839⟩,⟨Z3792,Z7581,Z3792,Z3792⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3809,(R Z7596 u28 28),(R u1 Z5 1)⟩,⟨Z943,(R (R Z5231 u93 93) u117 117),Z943,Z943⟩,⟨Z1876,Z5974,Z1876,Z1876⟩,⟨(R u120 Z2856 120),Z6708,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R Z191 u84 84),Z4368,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1163 71),Z5462,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2041,(R Z6154 u108 108),Z2041,Z2041⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6844 u28 28) u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z387,(R Z4679 u117 117),Z387,Z387⟩,⟨Z1392,(R (R Z5582 u93 93) u117 117),Z1392,Z1392⟩,⟨Z2348,(R (R Z6346 u16 16) u80 80),Z2348,Z2348⟩,⟨Z3339,(R (R Z7070 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z647 u78 78),(R Z5096 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1672 1),Z5732,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2589 116),Z6510,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3574,(R (R Z7398 u16 16) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3864,(R Z7696 u28 28),(R u65 Z26 65)⟩,⟨Z1023,Z5266,Z1023,Z1023⟩,⟨Z1924,Z6006,Z1924,Z1924⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6741,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨Z286,Z4440,Z286,Z286⟩,⟨(R Z1204 u56 56),Z5492,(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨(R u120 Z2075 120),Z6210,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z3200 126),(R (R Z6886 u16 16) u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z436,(R (R Z4803 u42 42) u106 106),Z436,Z436⟩,⟨(R Z1471 u30 30),Z5626,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2425,Z6382,Z2425,Z2425⟩,⟨Z3388,(R Z7114 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z725 7),(R Z5122 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1728,(R (R Z5767 u42 42) u106 106),Z1728,Z1728⟩,⟨(R u116 Z2649 116),(R Z6548 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3616,(R (R (R Z7446 u16 16) u28 28) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R (R Z7744 u28 28) u108 108),(R u1 Z43 1)⟩,⟨Z1088,(R Z5294 u117 117),Z1088,Z1088⟩,⟨Z1965,Z6052,Z1965,Z1965⟩,⟨(R u121 Z2954 121),(R (R Z6782 u16 16) u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4559 u42 42) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R Z5522 u42 42) u93 93) u106 106),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u107 Z2235 107),Z6260,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3232 u64 64),(R (R (R Z6936 u16 16) u28 28) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4849 u42 42) u106 106),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1585,(R Z5659 u117 117),Z1585,Z1585⟩,⟨(R u107 Z2446 107),Z6426,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3489,Z7203,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5150 u42 42) u84 84) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1790 u43 43),Z5817,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2723,Z6602,Z2723,Z2723⟩,⟨Z3691,(R Z7497 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4204,Z7824,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1126,(R Z5429 u93 93),Z1126,Z1126⟩,⟨(R u7 Z1993 7),Z6098,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),(R Z6814 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4584 u42 42) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1368,(R (R (R Z5545 u42 42) u93 93) u106 106),Z1368,Z1368⟩,⟨Z2310,(R (R Z6308 u16 16) u80 80),Z2310,Z2310⟩,⟨(R u126 Z3303 126),(R Z6993 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z575,(R Z4900 u117 117),Z575,Z575⟩,⟨Z1634,Z5701,Z1634,Z1634⟩,⟨Z2507,Z6468,Z2507,Z2507⟩,⟨Z3525,(R (R Z7306 u16 16) u80 80),Z3525,Z3525⟩⟩,⟨⟨(R u26 Z882 26),(R Z5181 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1829,(R Z5849 u117 117),Z1829,Z1829⟩,⟨(R u62 Z2790 62),Z6652,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3763,(R (R Z7527 u28 28) u108 108),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3825,(R Z7608 u108 108),(R u1 Z13 1)⟩,⟨(R Z964 u84 84),Z5241,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1893,Z5982,Z1893,Z1893⟩,⟨(R u120 Z2860 120),Z6719,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4390 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5467 u42 42) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2054 u56 56),(R (R Z6176 u16 16) u80 80),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6852 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4719 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1430,Z5596,Z1430,Z1430⟩,⟨(R u62 Z2362 62),Z6354,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3353,(R (R Z7075 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u14 Z657 14),(R Z5101 u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1689 65),Z5741,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,(R Z6518 u108 108),Z2611,Z2611⟩,⟨Z3589,(R (R Z7404 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,Z7712,(R u65 Z30 65)⟩,⟨Z1047,(R (R Z5271 u42 42) u106 106),Z1047,Z1047⟩,⟨Z1928,(R Z6014 u108 108),Z1928,Z1928⟩,⟨(R u57 Z2939 57),Z6747,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z295 u78 78),Z4464,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1208 u56 56),(R Z5499 u117 117),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u57 Z2100 57),(R Z6218 u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3204 126),Z6903,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R (R Z4822 u93 93) u117 117),(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1553,Z5631,Z1553,Z1553⟩,⟨Z2431,Z6392,Z2431,Z2431⟩,⟨Z3425,Z7145,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z748 71),(R Z5127 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1750,(R (R Z5772 u42 42) u106 106),Z1750,Z1750⟩,⟨Z2665,(R (R Z6556 u28 28) u108 108),Z2665,Z2665⟩,⟨Z3633,(R (R (R Z7457 u16 16) u80 80) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4011 u42 42) u106 106),Z7769,(R u65 Z63 65)⟩,⟨Z1103,Z5301,Z1103,Z1103⟩,⟨Z1972,(R Z6062 u28 28),Z1972,Z1972⟩,⟨(R u121 Z2958 121),(R (R (R Z6789 u16 16) u80 80) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4564 u42 42) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5530 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6270,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3257,(R (R Z6940 u16 16) u80 80),Z3257,Z3257⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4862 u42 42) u106 106),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1597,(R (R Z5665 u42 42) u106 106),Z1597,Z1597⟩,⟨(R Z2475 u64 64),(R Z6434 u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3501,Z7232,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5155 u42 42) u84 84) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1796 107),(R Z5824 u117 117),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2731,Z6612,Z2731,Z2731⟩,⟨Z3733,(R Z7508 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4240 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),Z5437,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),(R (R Z6112 u16 16) u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3045 121),Z6822,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4630,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1373,(R (R (R Z5550 u42 42) u93 93) u106 106),Z1373,Z1373⟩,⟨Z2319,(R (R Z6318 u16 16) u80 80),Z2319,Z2319⟩,⟨Z3317,(R (R Z6997 u28 28) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5062 u84 84),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1643,(R (R Z5710 u42 42) u106 106),Z1643,Z1643⟩,⟨(R u121 Z2535 121),(R Z6478 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3545,Z7320,Z3545,Z3545⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5188 u84 84) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1845,Z5862,Z1845,Z1845⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6664,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3780,Z7547,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,Z7636,(R u1 Z17 1)⟩,⟨Z969,(R Z5254 u117 117),Z969,Z969⟩,⟨Z1898,(R Z5990 u28 28),Z1898,Z1898⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6727 u108 108),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4404 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1177,(R (R Z5472 u42 42) u106 106),Z1177,Z1177⟩,⟨(R u120 Z2062 120),Z6188,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6860,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4760 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1443 u90 90),(R (R Z5609 u42 42) u106 106),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u126 Z2382 126),(R Z6364 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3372,Z7082,Z3372,Z3372⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z5109 u84 84) u93 93),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u65 Z1698 65),(R Z5748 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2634 u52 52),Z6530,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3595,(R (R Z7416 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R Z7723 u108 108),(R u65 Z34 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5276 u42 42) u106 106),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1945,Z6028,Z1945,Z1945⟩,⟨(R u57 Z2944 57),Z6753,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4476 u42 42) u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1222,Z5508,Z1222,Z1222⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6238,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3208 126),Z6918,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4832,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1557,(R Z5639 u117 117),Z1557,Z1557⟩,⟨Z2435,Z6406,Z2435,Z2435⟩,⟨Z3433,Z7153,Z3433,Z3433⟩⟩,⟨⟨Z811,(R Z5137 u84 84),Z811,Z811⟩,⟨Z1761,(R (R Z5777 u42 42) u106 106),Z1761,Z1761⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6576,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3645,(R (R Z7469 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4152 u42 42) u84 84) u106 106),Z7798,(R u65 Z67 65)⟩,⟨Z1114,Z5312,Z1114,Z1114⟩,⟨Z1976,Z6074,Z1976,Z1976⟩,⟨(R u121 Z2962 121),Z6798,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4568 u42 42) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5535 u93 93),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2260,Z6284,Z2260,Z2260⟩,⟨Z3261,(R Z6949 u28 28),Z3261,Z3261⟩⟩,⟨⟨Z540,(R (R Z4867 u42 42) u106 106),Z540,Z540⟩,⟨(R Z1602 u93 93),(R (R Z5670 u42 42) u106 106),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2482,Z6448,Z2482,Z2482⟩,⟨Z3509,(R (R Z7295 u16 16) u80 80),Z3509,Z3509⟩⟩,⟨⟨Z859,(R Z5167 u84 84),Z859,Z859⟩,⟨Z1814,Z5831,Z1814,Z1814⟩,⟨Z2741,Z6626,Z2741,Z2741⟩,⟨Z3739,Z7515,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z162,Z4320,Z162,Z162⟩,⟨(R u7 Z1141 7),(R (R Z5444 u42 42) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),(R Z6130 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6831,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4646,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1379,(R (R Z5562 u93 93) u117 117),Z1379,Z1379⟩,⟨Z2330,(R (R Z6326 u16 16) u80 80),Z2330,Z2330⟩,⟨Z3322,(R Z7018 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5067 u84 84),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R Z1655 u80 80),(R (R Z5715 u42 42) u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 Z2548 121),Z6492,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3551,Z7336,Z3551,Z3551⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5212 u42 42) u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u116 Z1854 116),Z5954,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2825,(R Z6676 u108 108),Z2825,Z2825⟩,⟨Z3786,Z7572,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R Z7663 u108 108),(R u65 Z21 65)⟩,⟨Z982,Z5260,Z982,Z982⟩,⟨(R Z1920 u117 117),Z5998,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 Z2914 120),Z6736,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z259,(R Z4416 u93 93),Z259,Z259⟩,⟨Z1194,(R Z5484 u117 117),Z1194,Z1194⟩,⟨(R u120 Z2070 120),(R Z6196 u28 28),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 Z3195 126),(R Z6865 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4774 u42 42) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R (R (R Z5613 u42 42) u106 106) u117 117),Z1461,Z1461⟩,⟨Z2404,Z6374,Z2404,Z2404⟩,⟨Z3382,Z7096,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5114 u84 84) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R (R Z5762 u42 42) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2643 116),(R Z6538 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3610,(R (R Z7437 u16 16) u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R (R Z7737 u28 28) u108 108),(R u1 Z38 1)⟩,⟨Z1077,(R Z5288 u117 117),Z1077,Z1077⟩,⟨Z1957,(R (R Z6044 u16 16) u80 80),Z1957,Z1957⟩,⟨(R u121 Z2949 121),Z6766,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4524,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1229 u84 84),(R Z5515 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2228 107),Z6248,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3228,(R (R Z6932 u16 16) u80 80),Z3228,Z3228⟩⟩,⟨⟨Z514,(R (R Z4839 u42 42) u106 106),Z514,Z514⟩,⟨Z1574,(R Z5649 u117 117),Z1574,Z1574⟩,⟨(R u107 Z2440 107),Z6416,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3452,Z7182,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z825 1),(R Z5142 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,(R (R Z5782 u42 42) u106 106),Z1765,Z1765⟩,⟨(R u116 Z2706 116),(R Z6586 u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3663,(R (R (R Z7475 u16 16) u80 80) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4176 u84 84) u117 117),Z7818,(R u65 Z71 65)⟩,⟨Z1121,(R Z5423 u93 93),Z1121,Z1121⟩,⟨(R u7 Z1986 7),Z6082,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4576 u42 42) u106 106) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1363 u28 28),(R Z5540 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,(R (R Z6298 u16 16) u80 80),Z2295,Z2295⟩,⟨(R u126 Z3293 126),(R Z6972 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z555,Z4881,Z555,Z555⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5686,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6456 u28 28),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3519,(R (R Z7300 u16 16) u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u26 Z875 26),(R Z5172 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1822,Z5838,Z1822,Z1822⟩,⟨(R u62 Z2777 62),Z6636,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3757,(R Z7522 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z185,Z4340,Z185,Z185⟩,⟨(R u7 Z1148 7),Z5457,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z6140,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3071,(R Z6840 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z366 71),(R Z4659 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1388,(R Z5576 u93 93),Z1388,Z1388⟩,⟨Z2344,(R (R (R Z6334 u16 16) u80 80) u108 108),Z2344,Z2344⟩,⟨Z3327,(R Z7049 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u14 Z609 14),(R Z5072 u84 84),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1659,Z5727,Z1659,Z1659⟩,⟨(R (R Z2582 u52 52) u58 58),Z6500,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3568,Z7347,Z3568,Z3568⟩⟩,⟨⟨Z935,(R Z5223 u93 93),Z935,Z935⟩,⟨(R u116 Z1863 116),Z5964,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2842,(R Z6690 u108 108),Z2842,Z2842⟩,⟨Z3801,(R Z7584 u108 108),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3820,(R Z7601 u108 108),(R u1 Z6 1)⟩,⟨Z954,(R Z5233 u93 93),Z954,Z954⟩,⟨Z1879,Z5976,Z1879,Z1879⟩,⟨(R u120 Z2857 120),(R (R Z6716 u16 16) u80 80),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z192 u84 84),(R (R (R Z4382 u42 42) u93 93) u106 106),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1165 71),Z5463,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2048,Z6168,Z2048,Z2048⟩,⟨(R Z3120 u108 108),(R Z6847 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z389 1),Z4691,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,(R (R Z5583 u93 93) u117 117),Z1393,Z1393⟩,⟨(R u62 Z2351 62),(R (R Z6348 u16 16) u80 80),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3341,(R (R (R Z7072 u16 16) u28 28) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5097 u84 84),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u1 Z1674 1),(R Z5734 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2590 116),Z6512,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3575,(R (R Z7400 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,(R Z7701 u108 108),(R u65 Z27 65)⟩,⟨Z1032,Z5267,Z1032,Z1032⟩,⟨Z1925,Z6008,Z1925,Z1925⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6742,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z289,Z4452,Z289,Z289⟩,⟨(R Z1205 u56 56),Z5494,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u120 Z2076 120),Z6212,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z3201 126),Z6893,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z440,Z4805,Z440,Z440⟩,⟨(R Z1472 u30 30),Z5627,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2427 u43 43),Z6384,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3390,(R Z7118 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5123 u84 84) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1734 u42 42),(R (R Z5768 u42 42) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2655,(R Z6550 u28 28),Z2655,Z2655⟩,⟨Z3618,(R (R (R Z7448 u16 16) u28 28) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3934 u42 42) u106 106),(R Z7749 u28 28),(R u1 Z44 1)⟩,⟨Z1089,Z5296,Z1089,Z1089⟩,⟨Z1968,Z6054,Z1968,Z1968⟩,⟨(R u121 Z2955 121),(R (R (R Z6783 u16 16) u28 28) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4560 u42 42) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1248 57),(R Z5524 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6262,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R Z3233 u64 64),(R (R Z6937 u16 16) u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z522,Z4854,Z522,Z522⟩,⟨Z1586,Z5661,Z1586,Z1586⟩,⟨Z2451,Z6428,Z2451,Z2451⟩,⟨Z3491,Z7204,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5151 u42 42) u84 84) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1791 u43 43),Z5818,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2725,Z6604,Z2725,Z2725⟩,⟨Z3696,(R Z7502 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4212,Z7831,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1127,(R Z5430 u93 93),Z1127,Z1127⟩,⟨(R u7 Z1995 7),Z6100,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),Z6818,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4587 u42 42) u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1369,(R (R (R Z5546 u42 42) u93 93) u106 106),Z1369,Z1369⟩,⟨Z2313,(R (R (R Z6310 u16 16) u28 28) u80 80),Z2313,Z2313⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6994 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z580,(R Z5058 u84 84),Z580,Z580⟩,⟨Z1637,(R Z5703 u117 117),Z1637,Z1637⟩,⟨(R u57 Z2509 57),Z6470,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3530,Z7307,Z3530,Z3530⟩⟩,⟨⟨Z887,(R Z5182 u84 84),Z887,Z887⟩,⟨Z1831,Z5856,Z1831,Z1831⟩,⟨(R u62 Z2792 62),Z6656,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3775,(R Z7530 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R Z7614 u108 108),(R u1 Z14 1)⟩,⟨(R Z966 u84 84),Z5247,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1894,Z5984,Z1894,Z1894⟩,⟨Z2868,Z6720,Z2868,Z2868⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4392 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5468 u42 42) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2055 u56 56),Z6178,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6856,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z404 1),Z4732,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1439,(R (R Z5598 u42 42) u106 106),Z1439,Z1439⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6358,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3355,(R (R Z7076 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u14 Z659 14),(R (R Z5103 u84 84) u93 93),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u65 Z1692 65),Z5742,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R Z6520 u108 108),Z2613,Z2613⟩,⟨Z3591,(R (R (R Z7407 u16 16) u80 80) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R Z7714 u108 108),(R u65 Z31 65)⟩,⟨Z1049,(R (R Z5272 u42 42) u106 106),Z1049,Z1049⟩,⟨Z1931,(R Z6016 u108 108),Z1931,Z1931⟩,⟨(R u57 Z2940 57),(R (R Z6749 u16 16) u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z296,Z4468,Z296,Z296⟩,⟨Z1210,Z5502,Z1210,Z1210⟩,⟨(R u57 Z2102 57),Z6224,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3205 126),Z6905,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4825 u93 93),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1554,Z5632,Z1554,Z1554⟩,⟨(R u107 Z2432 107),Z6400,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3427,Z7146,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5128 u42 42) u84 84) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1757,(R (R Z5773 u42 42) u106 106),Z1757,Z1757⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6560 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3635,(R (R Z7461 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4123 u84 84),(R Z7772 u108 108),(R u65 Z64 65)⟩,⟨Z1105,Z5302,Z1105,Z1105⟩,⟨Z1973,Z6068,Z1973,Z1973⟩,⟨(R u121 Z2959 121),Z6794,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4565 u42 42) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u26 Z1296 26),(R Z5531 u93 93),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6272,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3258,(R (R Z6941 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4863 u42 42) u106 106),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1598,(R (R Z5666 u42 42) u106 106),Z1598,Z1598⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6436 u108 108),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3503,(R Z7244 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5156 u42 42) u84 84) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1799 107),Z5826,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2735,(R Z6614 u108 108),Z2735,Z2735⟩,⟨Z3735,Z7511,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,Z4248,Z141,Z141⟩,⟨(R u7 Z1135 7),(R Z5439 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),Z6114,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6825 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4632,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1375,(R Z5559 u93 93),Z1375,Z1375⟩,⟨Z2320,(R (R Z6320 u16 16) u80 80),Z2320,Z2320⟩,⟨Z3318,Z7009,Z3318,Z3318⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R (R (R Z5063 u42 42) u84 84) u106 106),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1650,(R (R Z5711 u42 42) u106 106),Z1650,Z1650⟩,⟨(R u121 Z2541 121),(R Z6480 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3546,Z7326,Z3546,Z3546⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5189 u84 84) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 Z1847 116),(R Z5864 u117 117),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 Z2815 126),Z6670,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3782,(R Z7548 u108 108),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R Z7639 u108 108),(R u1 Z18 1)⟩,⟨Z971,Z5256,Z971,Z971⟩,⟨Z1899,(R Z5992 u28 28),Z1899,Z1899⟩,⟨(R u120 (R u116 Z2909 116) 120),(R (R Z6733 u16 16) u80 80),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4405 u93 93) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,Z5481,Z1182,Z1182⟩,⟨(R u120 Z2064 120),Z6190,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u62 Z3181 62),Z6862,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4762 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5610 u42 42) u106 106),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u126 Z2388 126),Z6366,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3373,Z7083,Z3373,Z3373⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R (R Z5110 u84 84) u93 93),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R u65 Z1700 65),(R Z5749 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2635 u52 52),Z6532,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3596,(R (R Z7427 u16 16) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3879,(R Z7733 u28 28),Z35⟩,⟨(R (R Z1074 u93 93) u117 117),Z5285,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1951,Z6036,Z1951,Z1951⟩,⟨(R u57 Z2946 57),(R Z6760 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4486,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1223 120),(R Z5510 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6240,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3209 126),Z6920,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4834 u117 117),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1560,Z5641,Z1560,Z1560⟩,⟨Z2437,Z6408,Z2437,Z2437⟩,⟨Z3437,Z7158,Z3437,Z3437⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5138 u42 42) u84 84) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),(R (R Z5778 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6578,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3647,(R (R (R Z7470 u16 16) u80 80) u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4162 u84 84),(R Z7799 u108 108),(R u65 Z68 65)⟩,⟨Z1116,(R Z5418 u93 93),Z1116,Z1116⟩,⟨Z1977,Z6076,Z1977,Z1977⟩,⟨(R u121 Z2963 121),Z6799,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4571 u42 42) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,(R Z5536 u93 93),Z1341,Z1341⟩,⟨Z2261,Z6292,Z2261,Z2261⟩,⟨Z3263,Z6953,Z3263,Z3263⟩⟩,⟨⟨Z546,Z4877,Z546,Z546⟩,⟨(R Z1603 u93 93),(R (R Z5671 u42 42) u106 106),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2488,Z6450,Z2488,Z2488⟩,⟨Z3512,(R (R (R Z7297 u16 16) u28 28) u80 80),Z3512,Z3512⟩⟩,⟨⟨Z864,(R (R Z5168 u84 84) u117 117),Z864,Z864⟩,⟨Z1818,(R Z5833 u117 117),Z1818,Z1818⟩,⟨Z2744,Z6628,Z2744,Z2744⟩,⟨Z3741,Z7516,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4329 u42 42) u106 106),Z163,Z163⟩,⟨(R u7 Z1143 7),Z5452,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z6134,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3057 121),Z6832,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4648,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1381,(R Z5564 u93 93),Z1381,Z1381⟩,⟨Z2334,(R (R Z6328 u16 16) u80 80),Z2334,Z2334⟩,⟨Z3323,Z7026,Z3323,Z3323⟩⟩,⟨⟨Z599,(R Z5068 u84 84),Z599,Z599⟩,⟨(R Z1656 u80 80),(R (R Z5716 u42 42) u106 106),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2556 u117 117),(R Z6494 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3563,Z7337,Z3563,Z3563⟩⟩,⟨⟨Z917,Z5214,Z917,Z917⟩,⟨(R u116 Z1856 116),Z5956,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2836,Z6680,Z2836,Z2836⟩,⟨Z3787,Z7577,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R Z7669 u108 108),(R u65 Z22 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5261,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1921 u117 117),Z6000,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6737,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4429 u42 42) u106 106),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1196,Z5486,Z1196,Z1196⟩,⟨Z2071,Z6200,Z2071,Z2071⟩,⟨(R u126 Z3197 126),Z6868,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4776,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1464,(R (R Z5615 u42 42) u106 106),Z1464,Z1464⟩,⟨Z2411,Z6376,Z2411,Z2411⟩,⟨Z3384,(R Z7097 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5117 u42 42) u84 84) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,(R (R Z5763 u42 42) u106 106),Z1706,Z1706⟩,⟨(R u116 Z2645 116),(R Z6542 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3613,(R (R Z7439 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R Z7741 u28 28),(R u1 Z39 1)⟩,⟨Z1079,Z5290,Z1079,Z1079⟩,⟨Z1959,Z6046,Z1959,Z1959⟩,⟨(R u121 Z2951 121),Z6768,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4536,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1235,(R (R Z5517 u93 93) u117 117),Z1235,Z1235⟩,⟨(R u107 Z2230 107),Z6252,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3229,(R (R Z6933 u16 16) u80 80),Z3229,Z3229⟩⟩,⟨⟨(R Z515 u43 43),Z4841,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1578,Z5652,Z1578,Z1578⟩,⟨Z2441,Z6418,Z2441,Z2441⟩,⟨Z3454,(R (R (R Z7192 u16 16) u28 28) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5144 u84 84) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1787 u43 43),(R (R (R Z5784 u42 42) u106 106) u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6588 u108 108),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3665,(R (R (R Z7479 u16 16) u80 80) u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4184 u84 84),Z7820,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1123,(R Z5425 u93 93),Z1123,Z1123⟩,⟨(R u7 Z1987 7),Z6084,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,Z6810,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4581 u42 42) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1364 u28 28),(R Z5541 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2297,(R (R Z6300 u16 16) u80 80),Z2297,Z2297⟩,⟨(R u126 Z3294 126),(R Z6978 u108 108),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z561,Z4882,Z561,Z561⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5691,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u80 80),Z6460,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3521,(R (R Z7301 u16 16) u80 80),Z3521,Z3521⟩⟩,⟨⟨Z877,(R (R Z5174 u84 84) u117 117),Z877,Z877⟩,⟨Z1823,(R Z5839 u117 117),Z1823,Z1823⟩,⟨(R u62 Z2780 62),(R Z6638 u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3759,(R Z7523 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4347,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1149 7),Z5458,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z6142,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6841 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4666,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1389,(R (R Z5577 u93 93) u117 117),Z1389,Z1389⟩,⟨Z2345,(R (R (R Z6336 u16 16) u80 80) u108 108),Z2345,Z2345⟩,⟨Z3328,(R (R Z7053 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z615,(R (R Z5088 u84 84) u93 93),Z615,Z615⟩,⟨(R u1 Z1663 1),(R Z5728 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6502,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3569,(R Z7353 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z938,(R (R (R Z5225 u42 42) u93 93) u106 106),Z938,Z938⟩,⟨(R Z1866 u108 108),Z5968,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2848 u56 56),(R Z6692 u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3803,(R Z7588 u28 28),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3823,Z7605,(R u1 Z7 1)⟩,⟨Z958,(R Z5234 u93 93),Z958,Z958⟩,⟨Z1885,Z5978,Z1885,Z1885⟩,⟨(R u120 Z2858 120),Z6717,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z194,(R (R (R Z4383 u42 42) u93 93) u106 106),Z194,Z194⟩,⟨(R u71 Z1167 71),(R (R Z5465 u42 42) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2052,Z6172,Z2052,Z2052⟩,⟨Z3124,Z6848,Z3124,Z3124⟩⟩,⟨⟨(R u1 Z392 1),Z4704,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1426,(R Z5586 u93 93),Z1426,Z1426⟩,⟨(R u62 Z2356 62),Z6350,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3351,(R (R Z7073 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5098 u84 84) u117 117),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u1 Z1677 1),Z5736,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 Z2599 116),Z6514,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3577,(R (R (R Z7401 u16 16) u28 28) u80 80),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,Z7705,(R u65 Z28 65)⟩,⟨Z1044,(R (R Z5269 u42 42) u106 106),Z1044,Z1044⟩,⟨Z1926,Z6010,Z1926,Z1926⟩,⟨(R u120 Z2928 120),Z6743,(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨Z292,(R Z4455 u117 117),Z292,Z292⟩,⟨(R Z1206 u56 56),(R Z5495 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2078,Z6214,Z2078,Z2078⟩,⟨(R u126 Z3202 126),Z6895,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4811,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R u126 Z1541 126),(R Z5628 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 Z2428 107),(R Z6386 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3422,(R Z7124 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z745 71),(R Z5125 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1739,(R (R Z5769 u42 42) u106 106),Z1739,Z1739⟩,⟨Z2658,(R Z6552 u28 28),Z2658,Z2658⟩,⟨Z3619,(R (R (R (R Z7449 u16 16) u28 28) u80 80) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3996 u93 93),(R (R Z7750 u28 28) u108 108),(R u1 Z45 1)⟩,⟨(R Z1098 u30 30),Z5298,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1969,Z6056,Z1969,Z1969⟩,⟨(R u121 Z2956 121),(R (R Z6786 u16 16) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4561 u42 42) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R Z5527 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6264,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R Z3234 u64 64),(R (R Z6938 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4860 u42 42) u106 106),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1588,Z5662,Z1588,Z1588⟩,⟨Z2454,Z6430,Z2454,Z2454⟩,⟨Z3498,(R Z7223 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5152 u42 42) u84 84) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1792,Z5821,Z1792,Z1792⟩,⟨Z2726,Z6606,Z2726,Z2726⟩,⟨Z3706,Z7506,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4216 u42 42) u106 106),Z7834,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1128,(R (R Z5433 u42 42) u106 106),Z1128,Z1128⟩,⟨(R u7 Z1996 7),Z6102,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),(R Z6819 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z334,(R (R Z4588 u42 42) u106 106),Z334,Z334⟩,⟨Z1370,(R (R (R (R Z5547 u42 42) u93 93) u106 106) u117 117),Z1370,Z1370⟩,⟨Z2316,(R (R (R Z6312 u16 16) u28 28) u80 80),Z2316,Z2316⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6995 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z586,(R (R Z5059 u84 84) u93 93),Z586,Z586⟩,⟨Z1639,Z5707,Z1639,Z1639⟩,⟨(R u57 Z2512 57),Z6472,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,Z7309,Z3531,Z3531⟩⟩,⟨⟨Z897,(R (R Z5183 u84 84) u117 117),Z897,Z897⟩,⟨Z1833,(R Z5858 u117 117),Z1833,Z1833⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6658 u108 108),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3776,Z7539,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R Z7623 u108 108),(R u1 Z15 1)⟩,⟨(R Z967 u84 84),(R (R Z5248 u42 42) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1895,Z5986,Z1895,Z1895⟩,⟨Z2869,Z6723,Z2869,Z2869⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4394 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5469 u42 42) u106 106) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,Z6180,Z2058,Z2058⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6858,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4751 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5602,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6360,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3357,(R (R Z7077 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R (R Z5105 u42 42) u84 84) u93 93) u106 106),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R u65 Z1694 65),(R Z5743 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2632,Z6522,Z2632,Z2632⟩,⟨Z3593,(R (R Z7412 u16 16) u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,Z7715,(R u65 Z32 65)⟩,⟨Z1050,(R (R (R Z5273 u42 42) u106 106) u117 117),Z1050,Z1050⟩,⟨Z1937,Z6020,Z1937,Z1937⟩,⟨(R u57 Z2941 57),Z6750,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4473 u42 42) u106 106),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u120 Z1212 120),(R Z5504 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2105 u42 42) u43 43),Z6232,(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,⟨(R u126 Z3206 126),Z6906,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4828 u42 42) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1555,(R Z5634 u117 117),Z1555,Z1555⟩,⟨(R u107 Z2433 107),Z6402,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3428,Z7147,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5134 u84 84) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1759 u106 106),(R (R Z5774 u42 42) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u116 Z2694 116),(R Z6566 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3642,(R (R (R Z7464 u16 16) u80 80) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4149 u42 42) u84 84) u106 106),(R Z7778 u108 108),(R u65 Z65 65)⟩,⟨Z1108,(R Z5308 u117 117),Z1108,Z1108⟩,⟨Z1974,Z6070,Z1974,Z1974⟩,⟨(R u121 Z2960 121),Z6795,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4566 u42 42) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R Z5532 u42 42) u93 93) u106 106),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2241 107),Z6276,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3259,(R (R (R Z6942 u16 16) u80 80) u108 108),Z3259,Z3259⟩⟩,⟨⟨(R u107 Z535 107),(R (R (R Z4864 u42 42) u106 106) u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1600 u93 93),(R (R Z5667 u42 42) u106 106),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6440,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3505,(R (R Z7293 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z854 65),(R Z5165 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1805 107),Z5827,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2738,Z6618,Z2738,Z2738⟩,⟨Z3737,(R Z7512 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z160,(R Z4313 u93 93),Z160,Z160⟩,⟨(R u7 Z1137 7),Z5441,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),Z6118,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3048 121),Z6828,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4636 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1376,(R Z5560 u93 93),Z1376,Z1376⟩,⟨Z2325,(R (R Z6322 u16 16) u80 80),Z2325,Z2325⟩,⟨Z3319,(R Z7012 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z596 u108 108),(R Z5065 u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1653 u80 80),(R (R Z5712 u42 42) u106 106),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2542 121),Z6484,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3547,(R Z7333 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R Z913 u84 84),(R Z5192 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1850 116),(R Z5871 u117 117),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u126 Z2816 126),Z6672,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3783,(R Z7557 u108 108),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R (R Z7648 u28 28) u108 108),(R u65 Z19 65)⟩,⟨Z973,Z5257,Z973,Z973⟩,⟨Z1902,Z5994,Z1902,Z1902⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6734,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4406 u93 93) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1187,Z5482,Z1187,Z1187⟩,⟨Z2067,Z6192,Z2067,Z2067⟩,⟨(R u62 Z3191 62),Z6863,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4764 u84 84) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5611 u42 42) u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6368,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3375,Z7084,Z3375,Z3375⟩⟩,⟨⟨Z705,(R (R (R Z5111 u84 84) u93 93) u117 117),Z705,Z705⟩,⟨(R u65 Z1701 65),Z5752,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2637 u52 52),(R Z6534 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3608,(R (R (R Z7430 u16 16) u80 80) u108 108),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R Z7735 u28 28),(R u1 Z36 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5286,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1954,Z6040,Z1954,Z1954⟩,⟨(R u57 Z2947 57),(R (R Z6764 u16 16) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4512,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 Z1224 120),(R (R (R Z5511 u42 42) u93 93) u106 106),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2126 121),Z6244,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3210 126),Z6926,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4836,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1566,Z5642,Z1566,Z1566⟩,⟨(R u107 Z2438 107),(R Z6412 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3443,(R Z7159 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z817 1),(R Z5140 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1763 u106 106),(R (R (R Z5779 u42 42) u106 106) u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6580,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3649,(R (R Z7471 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4171 u84 84),Z7803,(R u65 Z69 65)⟩,⟨Z1118,(R Z5420 u93 93),Z1118,Z1118⟩,⟨(R u7 Z1981 7),Z6078,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2964 121),Z6801,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4572 u42 42) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,(R Z5537 u93 93),Z1358,Z1358⟩,⟨Z2262,(R (R Z6294 u16 16) u80 80),Z2262,Z2262⟩,⟨(R u126 Z3291 126),Z6954,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z548,Z4878,Z548,Z548⟩,⟨(R Z1605 u93 93),(R Z5683 u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2501 u108 108),Z6452,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3515,(R (R Z7298 u16 16) u80 80),Z3515,Z3515⟩⟩,⟨⟨(R u26 Z866 26),(R Z5170 u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1819,(R Z5834 u117 117),Z1819,Z1819⟩,⟨Z2745,Z6632,Z2745,Z2745⟩,⟨Z3754,Z7517,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4331 u42 42) u106 106),Z164,Z164⟩,⟨(R u7 Z1145 7),(R (R Z5454 u42 42) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z6138,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6835 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4650,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1384,(R Z5565 u93 93),Z1384,Z1384⟩,⟨Z2336,(R (R Z6330 u16 16) u80 80),Z2336,Z2336⟩,⟨Z3325,(R (R Z7038 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z5069 u84 84) u117 117),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R Z1657 u80 80),Z5725,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2560,(R Z6496 u28 28),Z2560,Z2560⟩,⟨Z3564,Z7338,Z3564,Z3564⟩⟩,⟨⟨Z926,Z5216,Z926,Z926⟩,⟨Z1857,Z5958,Z1857,Z1857⟩,⟨Z2837,Z6686,Z2837,Z2837⟩,⟨Z3789,(R Z7578 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R Z7690 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z5262,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1922 u117 117),Z6002,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6738 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z270,(R (R Z4431 u42 42) u106 106),Z270,Z270⟩,⟨Z1199,Z5487,Z1199,Z1199⟩,⟨(R u120 Z2072 120),Z6202,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u126 Z3198 126),(R Z6870 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4778,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1469 u30 30),(R (R Z5616 u42 42) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2417,Z6378,Z2417,Z2417⟩,⟨Z3385,(R Z7103 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z722 7),(R Z5119 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R (R (R Z5764 u42 42) u106 106) u117 117),Z1712,Z1712⟩,⟨(R u116 Z2646 116),(R Z6544 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3614,(R (R (R Z7440 u16 16) u80 80) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,(R Z7742 u28 28),(R u1 Z41 1)⟩,⟨Z1082,Z5291,Z1082,Z1082⟩,⟨Z1961,Z6048,Z1961,Z1961⟩,⟨(R u121 Z2952 121),(R (R Z6779 u16 16) u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4540 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5519 u93 93),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u107 Z2232 107),(R Z6254 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3230,(R (R Z6934 u16 16) u80 80),Z3230,Z3230⟩⟩,⟨⟨(R Z517 u43 43),(R Z4845 u117 117),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1579,(R (R Z5653 u42 42) u106 106),Z1579,Z1579⟩,⟨Z2443,Z6420,Z2443,Z2443⟩,⟨Z3456,(R (R Z7195 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z830 1),(R Z5146 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1788,(R (R (R Z5785 u42 42) u106 106) u117 117),Z1788,Z1788⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6592,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3677,(R Z7491 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4187 u84 84),Z7822,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1124,(R Z5426 u93 93),Z1124,Z1124⟩,⟨(R u7 Z1990 7),Z6090,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3019 57),Z6811,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4582 u42 42) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5543 u42 42) u93 93) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2304,(R (R Z6304 u16 16) u80 80),Z2304,Z2304⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6982 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4885 u117 117),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5698 u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6462,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3522,(R (R Z7302 u16 16) u80 80),Z3522,Z3522⟩⟩,⟨⟨(R u26 Z878 26),(R Z5176 u84 84),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1825,Z5845,Z1825,Z1825⟩,⟨(R u62 Z2781 62),Z6642,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3760,(R Z7524 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z189,(R Z4356 u117 117),Z189,Z189⟩,⟨(R u71 Z1158 71),Z5459,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z6150,Z2030,Z2030⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6842 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4668,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1390,(R Z5579 u93 93),Z1390,Z1390⟩,⟨Z2346,(R (R Z6338 u16 16) u80 80),Z2346,Z2346⟩,⟨Z3333,(R (R Z7068 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z625,(R (R (R Z5092 u42 42) u84 84) u106 106),Z625,Z625⟩,⟨(R u1 Z1666 1),Z5730,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2585 u58 58),Z6506,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3570,(R (R Z7358 u28 28) u108 108),Z3570,Z3570⟩⟩,⟨⟨Z940,(R Z5227 u93 93),Z940,Z940⟩,⟨Z1871,(R (R Z5970 u16 16) u80 80),Z1871,Z1871⟩,⟨(R Z2849 u56 56),(R Z6698 u108 108),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3805,(R Z7591 u28 28),Z3805,Z3805⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35007 ok35007)
