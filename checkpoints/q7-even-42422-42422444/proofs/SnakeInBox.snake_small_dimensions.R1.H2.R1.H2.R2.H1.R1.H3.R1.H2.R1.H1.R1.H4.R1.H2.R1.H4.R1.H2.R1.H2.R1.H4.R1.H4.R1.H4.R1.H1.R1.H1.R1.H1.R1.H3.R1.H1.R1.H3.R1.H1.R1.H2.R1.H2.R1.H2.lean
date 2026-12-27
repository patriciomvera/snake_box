import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s32774 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9060401192) (lf 90117) (lf 90117)) (node (lf 10847144912192706764834) (lf 1117021360918298730) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 48933972254741) (lf 1144040757645852744) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 7453367392674450538516) (lf 8121147447) (lf 8121147447))) (node (node (lf 1155085) (lf 131948912345099) (lf 1155085) (lf 1155085)) (node (lf 1369121227842846736) (lf 139646433148968) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1810645) (lf 9372063002007264231514) (lf 1810645) (lf 1810645)) (node (lf 3211535) (lf 6125057710773940551712) (lf 3211535) (lf 3211535))) (node (node (lf 14161240211) (lf 128655746220056) (lf 14161240211) (lf 14161240211)) (node (lf 106115221553312) (lf 136350985551958) (lf 106115221553312) (lf 106115221553312)) (node (lf 131407277777095) (lf 1103478676869480486) (lf 131407277777095) (lf 131407277777095)) (node (lf 3490121) (lf 7969930278730879074340) (lf 3490121) (lf 3490121))) (node (node (lf 990879889489035404) (lf 119858311430234) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 99740291179273090748661770) (lf 116561118265428) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203907735787) (lf 7453178237092054122508) (lf 140203907735787) (lf 140203907735787)) (node (lf 3482023) (lf 936859785516154954) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204359) (lf 131952938975243) (lf 1204359) (lf 1204359)) (node (lf 10994736874783047434250) (lf 139649520484392) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9003002018649834291348) (lf 1117012562409111628) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 206716307161176) (lf 828750302432985110) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 647215) (lf 10469572632) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 100067101474870) (lf 1466419) (lf 1466419)) (node (lf 1144036915530023070) (lf 1103463281961631756) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3244315) (lf 882806692772347936) (lf 3244315) (lf 3244315))) (node (node (lf 116558702747780) (lf 136347495530520) (lf 116558702747780) (lf 116558702747780)) (node (lf 15235342531) (lf 1053947878135644214) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266164902) (lf 1103500667773452336) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375445) (lf 972878685722574886) (lf 3375445) (lf 3375445))) (node (node (lf 14966579355) (lf 116561118724180) (lf 14966579355) (lf 14966579355)) (node (lf 12248998395249496195084) (lf 1144034165005467738) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8855513644349823500462) (lf 7969885229540465754124) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3416479) (lf 127556636950590) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 139650862661643) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125925) (lf 131954281152552) (lf 130303739125925) (lf 130303739125925)) (node (lf 48934106505241) (lf 9371927890719907987540) (lf 48934106505241) (lf 48934106505241)) (node (lf 1720444884563640414) (lf 7305703369191469744150) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7600842271574581133446) (lf 119852807553048) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107957927) (lf 131954281644144) (lf 101717107957927) (lf 101717107957927)) (node (lf 1859683) (lf 134702523645972) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 828753601907441700) (lf 3244331) (lf 3244331))) (node (node (lf 18143619768341) (lf 1053962166686400536) (lf 18143619768341) (lf 18143619768341)) (node (lf 116561454579844) (lf 9150539923744552026166) (lf 116561454579844) (lf 116561454579844)) (node (lf 131407546245347) (lf 1103500669115629636) (lf 131407546245347) (lf 131407546245347)) (node (lf 3440987) (lf 7674728333653995716650) (lf 3440987) (lf 3440987))) (node (node (lf 864779649745649808) (lf 131951865233480) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14027448519) (lf 6711509064) (lf 14027448519) (lf 14027448519)) (node (lf 132507057856721) (lf 7674566191972782178324) (lf 132507057856721) (lf 132507057856721)) (node (lf 100064618266648) (lf 8781623064364780814404) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 4899282961) (lf 128649974611979) (lf 4899282961) (lf 4899282961)) (node (lf 3154468903) (lf 131948912148520) (lf 3154468903) (lf 3154468903)) (node (lf 1558297154224209946) (lf 1053968763756265558) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3482023) (lf 7969885235038023893014) (lf 3482023) (lf 3482023))) (node (node (lf 14027071633) (lf 131952938975256) (lf 14027071633) (lf 14027071633)) (node (lf 16644513974) (lf 11543543884) (lf 16644513974) (lf 16644513974)) (node (lf 195719848542244) (lf 134702523695130) (lf 195719848542244) (lf 195719848542244)) (node (lf 3211583) (lf 127555698196516) (lf 3211583) (lf 3211583))) (node (node (lf 120407060603027) (lf 10469605416) (lf 120407060603027) (lf 120407060603027)) (node (lf 1035941177349128326) (lf 12885721160) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131957302050988) (lf 5903624713299868942348) (lf 131957302050988) (lf 131957302050988)) (node (lf 3408231) (lf 7969930285327948841008) (lf 3408231) (lf 3408231))) (node (node (lf 8338730055520019054755) (lf 1144030864054665300) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16174948559) (lf 126450683002952) (lf 16174948559) (lf 16174948559)) (node (lf 2007267) (lf 7674593213570546450452) (lf 2007267) (lf 2007267)) (node (lf 10470088776) (lf 1044957173836922968) (lf 10470088776) (lf 10470088776))))) (node (node (node (node (lf 155659) (lf 131950724382760) (lf 155659) (lf 155659)) (node (lf 127005338427555) (lf 100067101294632) (lf 127005338427555) (lf 127005338427555)) (node (lf 1531272257522401300) (lf 1117024657037197384) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 7986798679) (lf 1044942875622146068) (lf 7986798679) (lf 7986798679))) (node (node (lf 95118293082253) (lf 1053968763756265483) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030849709) (lf 1117012562409111592) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825364451415) (lf 1080992560946430052) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326223) (lf 7305649331493499338784) (lf 3326223) (lf 3326223))) (node (node (lf 5704425491) (lf 5100863512) (lf 5704425491) (lf 5704425491)) (node (lf 106115221553312) (lf 1117012565899018330) (lf 106115221553312) (lf 106115221553312)) (node (lf 128108608413863) (lf 1103492970520854566) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342667) (lf 1044957170347261988) (lf 3342667) (lf 3342667))) (node (node (lf 4228128799) (lf 136350985846904) (lf 4228128799) (lf 4228128799)) (node (lf 129207314800843) (lf 1117009268706312276) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192058063) (lf 1044925282898968588) (lf 132507192058063) (lf 132507192058063)) (node (lf 3473779) (lf 999913478834339920) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1335435) (lf 105565330522123) (lf 1335435) (lf 1335435)) (node (lf 129204361732267) (lf 100061329932328) (lf 129204361732267) (lf 129204361732267)) (node (lf 52232641470487) (lf 139646433263692) (lf 52232641470487) (lf 52232641470487)) (node (lf 136905775325369) (lf 6125057705276382412822) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1302673) (lf 119857237147672) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 1053942379906416694) (lf 12282388627) (lf 12282388627)) (node (lf 14967054545) (lf 1103478675124649996) (lf 14967054545) (lf 14967054545)) (node (lf 3178785) (lf 999900283084193824) (lf 3178785) (lf 3178785))) (node (node (lf 47830836387863) (lf 116554944118808) (lf 47830836387863) (lf 47830836387863)) (node (lf 1613893) (lf 954863182198407222) (lf 1613893) (lf 1613893)) (node (lf 136355549880550) (lf 134703463465030) (lf 136355549880550) (lf 136355549880550)) (node (lf 3490133) (lf 7305793449980110340134) (lf 3490133) (lf 3490133))) (node (node (lf 1297054836638023696) (lf 126456723374182) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1695823) (lf 136352327729252) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 6124994653782087483412) (lf 1974385) (lf 1974385)) (node (lf 3441023) (lf 8191246189211708604484) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221601413) (lf 5771952139) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 116553870278696) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426865689) (lf 1144030862041186388) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114775790) (lf 891813891356016662) (lf 17114775790) (lf 17114775790))) (node (node (lf 3288473613) (lf 136347495235608) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669463) (lf 116559775957064) (lf 135802102669463) (lf 135802102669463)) (node (lf 6778806307) (lf 1103496267847827476) (lf 6778806307) (lf 6778806307)) (node (lf 3244337) (lf 8191102056431446442020) (lf 3244337) (lf 3244337))) (node (node (lf 5972893719) (lf 131948912345112) (lf 5972893719) (lf 5972893719)) (node (lf 56630687899719) (lf 1053942375477182518) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411962059) (lf 1103500669249847366) (lf 131407411962059) (lf 131407411962059)) (node (lf 3211615) (lf 882806693846089776) (lf 3211615) (lf 3211615))) (node (node (lf 2886000675) (lf 10469687372) (lf 2886000675) (lf 2886000675)) (node (lf 14966972619) (lf 136347495530568) (lf 14966972619) (lf 14966972619)) (node (lf 1085498367919587536) (lf 6493992585651732906004) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 119855827861528) (lf 1044946177512521798) (lf 119855827861528) (lf 119855827861528)))) (node (node (node (lf 1188989886728896516) (lf 1035944469373550603) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 7449468967) (lf 981901273039798312) (lf 7449468967) (lf 7449468967)) (node (lf 121510733373595) (lf 1117021358502264918) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211529) (lf 1044953870872805398) (lf 3211529) (lf 3211529))) (node (node (lf 1543675923) (lf 100061329932312) (lf 1543675923) (lf 1543675923)) (node (lf 1458346) (lf 139649520484428) (lf 1458346) (lf 1458346)) (node (lf 1892455) (lf 1103490771094913056) (lf 1892455) (lf 1892455)) (node (lf 3326271) (lf 127554355183652) (lf 3326271) (lf 3326271))) (node (node (lf 8043492070650799079562) (lf 10469802024) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 48933703852103) (lf 136352327729224) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826572574823) (lf 6493920523659648335884) (lf 69826572574823) (lf 69826572574823)) (node (lf 3441003) (lf 15570763838) (lf 3441003) (lf 3441003))) (node (node (lf 6778298373) (lf 136349911810134) (lf 6778298373) (lf 6778298373)) (node (lf 5839167571) (lf 139646433149000) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 7231916391796985692180) (lf 2023635) (lf 2023635)) (lf 116558702665812)))) (node (node (node (node (lf 548883) (lf 11543314443) (lf 548883) (lf 548883)) (node (lf 1035927981061849222) (lf 116559775957032) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510599237829) (lf 1080980466318344268) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130791) (lf 1044943975133790228) (lf 16712130791) (lf 16712130791))) (node (node (lf 774698310208405636) (lf 1080992560946429963) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030833297) (lf 139646433263656) (lf 132503030833297) (lf 132503030833297)) (node (lf 12913148743045081579550) (lf 1144046255204073572) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162391) (lf 828753601639006240) (lf 3162391) (lf 3162391))) (node (node (lf 10182981044251920580612) (lf 6711476248) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 5033746499) (lf 1117021361992040554) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941383) (lf 134705745018918) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457357) (lf 7305703377987562766374) (lf 3457357) (lf 3457357))) (node (node (lf 6375596059) (lf 100066027733046) (lf 6375596059) (lf 6375596059)) (node (lf 1053962173196812426) (lf 128655746220118) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 131407411994831) (lf 891813890684928012) (lf 131407411994831) (lf 131407411994831)) (node (lf 3408249) (lf 127558248497246) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597603) (lf 100064618528822) (lf 1597603) (lf 1597603)) (node (lf 11745452195) (lf 12885491752) (lf 11745452195) (lf 11745452195)) (node (lf 103367511432038939215151174) (lf 1144042956669141068) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1121531563521802424) (lf 7305649325995941199894) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1433739) (lf 131951865233432) (lf 1433739) (lf 1433739)) (node (lf 417813) (lf 12886310984) (lf 417813) (lf 417813)) (node (lf 14832836769) (lf 1103492968776024076) (lf 14832836769) (lf 14832836769)) (node (lf 3326241) (lf 7305793446681575456800) (lf 3326241) (lf 3326241))) (node (node (lf 10256777044239291973655) (lf 119852807929880) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 55531042054213) (lf 1035927976699035702) (lf 55531042054213) (lf 55531042054213)) (node (lf 16644964585) (lf 134705074077790) (lf 16644964585) (lf 16644964585)) (node (lf 3424599) (lf 1044942876830105638) (lf 3424599) (lf 3424599))) (node (node (lf 158331889188880) (lf 139650862907518) (lf 158331889188880) (lf 158331889188880)) (node (lf 7449747535) (lf 1117019164310962278) (lf 7449747535) (lf 7449747535)) (node (lf 1657386792661942320) (lf 7674521155976508391444) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 9060024331) (lf 7969903274725300846660) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 1237127) (lf 126450682888203) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907596) (lf 128649974579240) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12691900403601495359512) (lf 1053962166686400598) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3162371) (lf 127555698081814) (lf 3162371) (lf 3162371))) (node (node (lf 663569) (lf 11543314456) (lf 663569) (lf 663569)) (node (lf 1107986675685277862) (lf 126455380754504) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 7181459491) (lf 1103473178237517846) (lf 7181459491) (lf 7181459491)) (node (lf 3424565) (lf 7305703376888051138596) (lf 3424565) (lf 3424565))) (node (node (lf 10330573015638421454868) (lf 1117021358502264856) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12027736550504451858498) (lf 8855491097756464660534) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1071986469458690250) (lf 1103496271471706186) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3514795) (lf 972874282441359408) (lf 3514795) (lf 3514795))) (node (node (lf 11476967587) (lf 131951865233484) (lf 11476967587) (lf 11476967587)) (node (lf 16040845519) (lf 116554944118856) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 7969732111551181389844) (lf 974947) (lf 974947)) (node (lf 128649974185995) (lf 8781587036667273412678) (lf 128649974185995) (lf 128649974185995)))) (node (node (node (lf 106507) (lf 126450683002891) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 1117009263874179112) (lf 16040468655) (lf 16040468655)) (node (lf 120410684874907) (lf 1053962166686482522) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326217) (lf 127555698114586) (lf 3326217) (lf 3326217))) (node (node (lf 10134659219) (lf 1116992771199516696) (lf 10134659219) (lf 10134659219)) (node (lf 11946770586) (lf 1035944474071318612) (lf 11946770586) (lf 11946770586)) (node (lf 61029808136231) (lf 134701180764196) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227973) (lf 1044942876695887908) (lf 3227973) (lf 3227973))) (node (node (lf 86322065875085) (lf 136349911810088) (lf 86322065875085) (lf 86322065875085)) (node (lf 5436416069) (lf 119859653066828) (lf 5436416069) (lf 5436416069)) (node (lf 61030076833839) (lf 7305577262904345001996) (lf 61030076833839) (lf 61030076833839)) (node (lf 3244399) (lf 972885284000301124) (lf 3244399) (lf 3244399))) (node (node (lf 11074289796) (lf 1117012564825276506) (lf 11074289796) (lf 11074289796)) (node (lf 14295916739) (lf 1144034160575987784) (lf 14295916739) (lf 14295916739)) (node (lf 1728691) (lf 972878684514615316) (lf 1728691) (lf 1728691)) (lf 128653330300939)))) (node (node (node (node (lf 1138821) (lf 119858310889483) (lf 1138821) (lf 1138821)) (node (lf 3288670247) (lf 126455380754472) (lf 3288670247) (lf 3288670247)) (node (lf 9003002018649834406084) (lf 128649974693964) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781943) (lf 1044953870738587668) (lf 16577781943) (lf 16577781943))) (node (node (lf 385041) (lf 10469310488) (lf 385041) (lf 385041)) (node (lf 1080961229026328720) (lf 1117024657037197352) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14967070879) (lf 9372063008604333998182) (lf 14967070879) (lf 14967070879)) (node (lf 3326231) (lf 7305676353091263610912) (lf 3326231) (lf 3326231))) (node (node (lf 954848892909928580) (lf 116553870311448) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14161584323) (lf 105565330669622) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394310) (lf 1103496269324222506) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244369) (lf 882806693175001126) (lf 3244369) (lf 3244369))) (node (node (lf 10805829787) (lf 1053942378832674870) (lf 10805829787) (lf 10805829787)) (node (lf 42336231399437) (lf 119859653148762) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773452495) (lf 7305793435686459179020) (lf 140203773452495) (lf 140203773452495)) (node (lf 3506553) (lf 972885277557686334) (lf 3506553) (lf 3506553)))) (node (node (node (lf 172037) (lf 119859653066763) (lf 172037) (lf 172037)) (node (lf 97318390292645) (lf 119859653066792) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106603593) (lf 1053958868151484500) (lf 48934106603593) (lf 48934106603593)) (node (lf 1941725) (lf 6494001593950499291158) (lf 1941725) (lf 1941725))) (node (node (lf 1695879) (lf 12885229592) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 119859653738586) (lf 1499191) (lf 1499191)) (node (lf 122060556402848) (lf 1103512759985618956) (lf 122060556402848) (lf 122060556402848)) (node (lf 3260711) (lf 1044942876427452448) (lf 3260711) (lf 3260711))) (node (node (lf 86871553228934) (lf 131948912230424) (lf 86871553228934) (lf 86871553228934)) (node (lf 14228693186) (lf 1144014369366540342) (lf 14228693186) (lf 14228693186)) (node (lf 1630363545429098538) (lf 134706147213374) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3277145) (lf 7969930279830390702118) (lf 3277145) (lf 3277145))) (node (node (lf 106113677893777) (lf 119857237147720) (lf 106113677893777) (lf 106113677893777)) (node (lf 6375989319) (lf 1117024661869101168) (lf 6375989319) (lf 6375989319)) (node (lf 132507192107185) (lf 6051252713483388846100) (lf 132507192107185) (lf 132507192107185)) (node (lf 10470088728) (lf 1044949475913236548) (lf 10470088728) (lf 10470088728)))) (node (node (node (lf 2751668229) (lf 136348770959432) (lf 2751668229) (lf 2751668229)) (node (lf 3288719403) (lf 116553870311464) (lf 3288719403) (lf 3288719403)) (node (lf 52232909905995) (lf 126450683117654) (lf 52232909905995) (lf 52232909905995)) (node (lf 3252619) (lf 7969876227838769135638) (lf 3252619) (lf 3252619))) (node (node (lf 10805715085) (lf 119858310889496) (lf 10805715085) (lf 10805715085)) (node (lf 136902151184567) (lf 139649520484424) (lf 136902151184567) (lf 136902151184567)) (node (lf 15772442819) (lf 1103490770423824406) (lf 15772442819) (lf 15772442819)) (node (lf 3359031) (lf 882806693040783396) (lf 3359031) (lf 3359031))) (node (node (lf 87421711769747) (lf 11544002600) (lf 87421711769747) (lf 87421711769747)) (node (lf 113263053914246) (lf 12885524552) (lf 113263053914246) (lf 113263053914246)) (node (lf 1071985919098699946) (lf 134705745428568) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3457381) (lf 1044942877501194288) (lf 3457381) (lf 3457381))) (node (node (lf 12013854883) (lf 1035944472997576788) (lf 12013854883) (lf 12013854883)) (node (lf 12396576851988690042896) (lf 1117009263874179144) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811059) (lf 828753600833699860) (lf 811059) (lf 811059)) (node (lf 10469310475) (lf 1044949476315889738) (lf 10469310475) (lf 10469310475)))) (node (node (node (lf 1155211) (lf 1035947767908483083) (lf 1155211) (lf 1155211)) (node (lf 1071953480082866342) (lf 126450683002920) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 990912328639266970) (lf 9150621008329054142554) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260685) (lf 1044943975536443418) (lf 3260685) (lf 3260685))) (node (node (lf 10403111059) (lf 12885606424) (lf 10403111059) (lf 10403111059)) (node (lf 1432213954964602910) (lf 119858310889558) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 131407277777123) (lf 1103503965503078436) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260743) (lf 8191246171619522560036) (lf 3260743) (lf 3260743))) (node (node (lf 720662262378037388) (lf 11544002632) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1663051) (lf 136352327729228) (lf 1663051) (lf 1663051)) (node (lf 110621361578709332567638062) (lf 8191020978444014092300) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3375473) (lf 936857586492899398) (lf 3375473) (lf 3375473))) (node (node (lf 56627600613411) (lf 136349911810148) (lf 56627600613411) (lf 56627600613411)) (node (lf 981901281160872082) (lf 136347495727176) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2023543) (lf 882786895388983316) (lf 2023543) (lf 2023543)) (lf 9060286504))))) (node (node (node (node (node (lf 155653) (lf 119852807553035) (lf 155653) (lf 155653)) (node (lf 10847144912193109426215) (lf 1144042958682570858) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1531272257522516036) (lf 1080992560946430024) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523800679) (lf 7674728321559367811092) (lf 8523800679) (lf 8523800679))) (node (node (lf 1206973497100812292) (lf 136347495727115) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11216124826914795094032) (lf 119853479051304) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1810589) (lf 1053968763756265572) (lf 1810589) (lf 1810589)) (node (lf 3244303) (lf 6493992592248802672672) (lf 3244303) (lf 3244303))) (node (node (lf 7748434236364146507923) (lf 131954281152536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953518256) (lf 139649520484438) (lf 12953518256) (lf 12953518256)) (node (lf 131407277777063) (lf 134702523793446) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162443) (lf 8191327236412815376420) (lf 3162443) (lf 3162443))) (node (node (lf 1302559) (lf 11544002660) (lf 1302559) (lf 1302559)) (node (lf 99740291233317385855918090) (lf 1035944475413495892) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507192090831) (lf 7231844329804901122060) (lf 132507192090831) (lf 132507192090831)) (node (lf 3359091) (lf 972888582535184458) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335431) (lf 136350985674872) (lf 1335431) (lf 1335431)) (node (lf 1342130966160039946) (lf 105565330522152) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 52232775721031) (lf 128649974808652) (lf 52232775721031) (lf 52232775721031)) (node (lf 25233924184) (lf 7305631311597431685142) (lf 25233924184) (lf 25233924184))) (node (node (lf 9961593105864873607178) (lf 10469605400) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 450611) (lf 954863188104085558) (lf 450611) (lf 450611)) (node (lf 14967087321) (lf 1103466580496564236) (lf 14967087321) (lf 14967087321)) (node (lf 3277083) (lf 891813892027105312) (lf 3277083) (lf 3277083))) (node (node (lf 1237015) (lf 139646433067032) (lf 1237015) (lf 1237015)) (node (lf 14161633475) (lf 1116998272918945846) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 134705745100848) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391829) (lf 999900283486847014) (lf 3391829) (lf 3391829))) (node (node (lf 14966579351) (lf 12886179926) (lf 14966579351) (lf 14966579351)) (node (lf 1495239061920104460) (lf 126456722931812) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 9372026984762365821102) (lf 7969930265536739541004) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3359103) (lf 7453376426261984362564) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4630683653) (lf 116557292929096) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125901) (lf 136352327729192) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526426882073) (lf 1053958868151599188) (lf 66526426882073) (lf 66526426882073)) (node (lf 1720444884563640382) (lf 7969786155846221561878) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1187857) (lf 6711214104) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 136352328155256) (lf 101717107957911) (lf 101717107957911)) (node (lf 6913040483) (lf 134700107022356) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 7231871364596804927524) (lf 3309867) (lf 3309867))) (node (node (lf 1677910037) (lf 1117012562409111576) (lf 1677910037) (lf 1677910037)) (node (lf 14228693124) (lf 100062269718582) (lf 14228693124) (lf 14228693124)) (node (lf 131407546245323) (lf 134705745264708) (lf 131407546245323) (lf 131407546245323)) (node (lf 3473755) (lf 7969876238833885413418) (lf 3473755) (lf 3473755))) (node (node (lf 1335331) (lf 136349911810120) (lf 1335331) (lf 1335331)) (node (lf 14966989007) (lf 126450682921032) (lf 14966989007) (lf 14966989007)) (node (lf 132507057856689) (lf 7969714097152671875092) (lf 132507057856689) (lf 132507057856689)) (node (lf 12886007832) (lf 1044957172494745668) (lf 12886007832) (lf 12886007832)))) (node (node (node (lf 4899282969) (lf 116557292945492) (lf 4899282969) (lf 4899282969)) (node (lf 4228243499) (lf 136347495530536) (lf 4228243499) (lf 4228243499)) (node (lf 1558295504352788506) (lf 1080990361923141718) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3514795) (lf 8191246163922941165590) (lf 3514795) (lf 3514795))) (node (node (lf 14027202705) (lf 136350985551896) (lf 14027202705) (lf 14027202705)) (node (lf 136352328261814) (lf 126455380754508) (lf 136352328261814) (lf 136352328261814)) (node (lf 1603336999258325028) (lf 1103472079396962336) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244351) (lf 891802890870964260) (lf 3244351) (lf 3244351))) (node (node (lf 14698127515) (lf 116558702215208) (lf 14698127515) (lf 14698127515)) (node (lf 44535120453701) (lf 126456722931784) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 6051198665889813790732) (lf 1957999) (lf 1957999)) (node (lf 3457383) (lf 107764488110142) (lf 3457383) (lf 3457383))) (node (node (lf 1351717) (lf 10469802070) (lf 1351717) (lf 1351717)) (node (lf 16174948497) (lf 128649974693960) (lf 16174948497) (lf 16174948497)) (node (lf 2007251) (lf 7969741118750436147220) (lf 2007251) (lf 2007251)) (lf 10469605387)))) (node (node (node (node (lf 286731) (lf 136347495235595) (lf 286731) (lf 286731)) (node (lf 127005875298467) (lf 12886310952) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311307530437) (lf 1144046255204073544) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798647) (lf 7674737328758622568468) (lf 7986798647) (lf 7986798647))) (node (node (lf 95118293049477) (lf 1080990361923141643) (lf 95118293049477) (lf 95118293049477)) (node (lf 132504104607919) (lf 1144034160575987752) (lf 132504104607919) (lf 132504104607919)) (node (lf 69825364451359) (lf 1117021358502264932) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178773) (lf 7969732118148251156512) (lf 3178773) (lf 3178773))) (node (node (lf 1677893637) (lf 116553870278680) (lf 1677893637) (lf 1677893637)) (node (lf 1597507) (lf 1144034163663290458) (lf 1597507) (lf 1597507)) (node (lf 131407143526599) (lf 1103496269055787046) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375437) (lf 1071984265669754916) (lf 3375437) (lf 3375437))) (node (node (lf 6375612447) (lf 139649520730238) (lf 6375612447) (lf 6375612447)) (node (lf 981897982089117834) (lf 1144030866470584404) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140203907735759) (lf 828753600296828940) (lf 140203907735759) (lf 140203907735759)) (node (lf 3506547) (lf 127557308973136) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597579) (lf 100064618414134) (lf 1597579) (lf 1597579)) (node (lf 11611234467) (lf 981884780365135912) (lf 11611234467) (lf 11611234467)) (node (lf 47834326425623) (lf 1117019159478976588) (lf 47834326425623) (lf 47834326425623)) (node (lf 136904835801273) (lf 6493992586751244533782) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1433745) (lf 10469802008) (lf 1433745) (lf 1433745)) (node (lf 1466531) (lf 1080963977670688822) (lf 1466531) (lf 1466531)) (node (lf 14967054497) (lf 134702523580428) (lf 14967054497) (lf 14967054497)) (node (lf 3211553) (lf 127555698163744) (lf 3211553) (lf 3211553))) (node (node (lf 47832447000599) (lf 1053958868151468056) (lf 47832447000599) (lf 47832447000599)) (node (lf 46734143692867) (lf 100061330079798) (lf 46734143692867) (lf 46734143692867)) (node (lf 16108036326) (lf 134703731900490) (lf 16108036326) (lf 16108036326)) (node (lf 3539285) (lf 7674728331454972461094) (lf 3539285) (lf 3539285))) (node (node (lf 1297054836638023696) (lf 128655746629738) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 5436465227) (lf 139650862661732) (lf 5436465227) (lf 5436465227)) (node (lf 62129856716849) (lf 828744804740546580) (lf 62129856716849) (lf 62129856716849)) (node (lf 3473791) (lf 1044943978355015748) (lf 3473791) (lf 3473791)))) (node (node (node (lf 11074183301) (lf 9328836680) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 5771952168) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426767385) (lf 9371999948313946046548) (lf 66526426767385) (lf 66526426767385)) (node (lf 17114775774) (lf 936849887629803542) (lf 17114775774) (lf 17114775774))) (node (node (lf 5435957261) (lf 139646432772120) (lf 5435957261) (lf 5435957261)) (node (lf 100617327796375) (lf 11543429192) (lf 100617327796375) (lf 100617327796375)) (node (lf 7181492323) (lf 1103503964429336596) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 1044926384021225508) (lf 3309873) (lf 3309873))) (node (node (lf 2214797333) (lf 136347495727128) (lf 2214797333) (lf 2214797333)) (node (lf 56630687883331) (lf 1080963973644058678) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407411962027) (lf 1103503967784779846) (lf 131407411962027) (lf 131407411962027)) (node (lf 3244383) (lf 891813893100847152) (lf 3244383) (lf 3244383))) (node (node (lf 3422871587) (lf 10469802060) (lf 3422871587) (lf 3422871587)) (node (lf 16040714443) (lf 139646433067080) (lf 16040714443) (lf 16040714443)) (node (lf 1085498367919587504) (lf 828752501322055700) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 9060515864) (lf 7969930297422576746566) (lf 9060515864) (lf 9060515864)))) (node (node (node (lf 1188989886728962052) (lf 1053958868151468043) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 7449600047) (lf 116554944118824) (lf 7449600047) (lf 7449600047)) (node (lf 122610245066955) (lf 1117024657037197398) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 828753601236353050) (lf 3227913) (lf 3227913))) (node (node (lf 1812111379) (lf 981884780365135896) (lf 1812111379) (lf 1812111379)) (node (lf 1458330) (lf 116559775973460) (lf 1458330) (lf 1458330)) (node (lf 61029808365607) (lf 1103473179177041956) (lf 61029808365607) (lf 61029808365607)) (node (lf 3350935) (lf 7305793448880598712356) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397525) (lf 126454307012648) (lf 88521223397525) (lf 88521223397525)) (node (lf 5436416071) (lf 139650862661704) (lf 5436416071) (lf 5436416071)) (node (lf 62129856897071) (lf 828743704692031500) (lf 62129856897071) (lf 62129856897071)) (node (lf 3457387) (lf 891820490707484740) (lf 3457387) (lf 3457387))) (node (node (lf 94569074278532) (lf 139648446742614) (lf 94569074278532) (lf 94569074278532)) (node (lf 6107603027) (lf 119853479051336) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 882806691967041556) (lf 2023603) (lf 2023603)) (lf 119857237147659)))) (node (node (node (node (lf 548899) (lf 11543863368) (lf 548899) (lf 548899)) (node (lf 1035927981531652230) (lf 11543429160) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510599237781) (lf 1117009263874179148) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130743) (lf 7674755343157132083220) (lf 16712130743) (lf 16712130743))) (node (node (lf 774704907479523466) (lf 1117021358502264843) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 132504104607889) (lf 1117019159478976552) (lf 132504104607889) (lf 132504104607889)) (node (lf 12913288357382577569822) (lf 1144050653250650212) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227927) (lf 7231871362397781671968) (lf 3227927) (lf 3227927))) (node (node (lf 117108525670547) (lf 128649974579224) (lf 117108525670547) (lf 117108525670547)) (node (lf 5570617411) (lf 1144042959756312682) (lf 5570617411) (lf 5570617411)) (node (lf 135805726941351) (lf 1103512761730449446) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490125) (lf 7969786164642314584102) (lf 3490125) (lf 3490125))) (node (node (lf 4228112407) (lf 954863187030343734) (lf 4228112407) (lf 4228112407)) (node (lf 8634058124478159274122) (lf 131954281152598) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411994799) (lf 909828289194442764) (lf 131407411994799) (lf 131407411994799)) (node (lf 3424633) (lf 130857454469230) (lf 3424633) (lf 3424633)))) (node (node (node (lf 7158066364012550996100) (lf 12886007880) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 12885524520) (lf 15772016811) (lf 15772016811)) (node (lf 103367511432038939215151126) (lf 1117024657037197388) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1121530463204868280) (lf 7969732112650693017622) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1695883) (lf 136349911810072) (lf 1695883) (lf 1695883)) (node (lf 3422855189) (lf 12886310988) (lf 3422855189) (lf 3422855189)) (node (lf 14832771233) (lf 1103496267310956556) (lf 14832771233) (lf 14832771233)) (node (lf 3162407) (lf 7674728328156437577760) (lf 3162407) (lf 3162407))) (node (node (lf 10256777044239291965458) (lf 6711590936) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 55531042086981) (lf 1053942375476953142) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925227) (lf 16443572408) (lf 1925227) (lf 1925227)) (node (lf 3490135) (lf 7674737338654227218470) (lf 3490135) (lf 3490135))) (node (node (lf 106113677910173) (lf 10469605448) (lf 106113677910173) (lf 106113677910173)) (node (lf 5302214727) (lf 1144040762075234406) (lf 5302214727) (lf 5302214727)) (node (lf 202317723467824) (lf 7969669061156398088212) (lf 202317723467824) (lf 202317723467824)) (node (lf 9060319243) (lf 1044946177378304068) (lf 9060319243) (lf 9060319243)))) (node (node (node (lf 1368199) (lf 128649974579211) (lf 1368199) (lf 1368199)) (node (lf 1062944631225090188) (lf 131948912115752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16711885013) (lf 1080983764853276758) (lf 16711885013) (lf 16711885013)) (node (lf 3187075) (lf 1071957876451164182) (lf 3187075) (lf 3187075))) (node (node (lf 3288604689) (lf 11543347224) (lf 3288604689) (lf 3288604689)) (node (lf 1107986675685277846) (lf 128654404042824) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15772475619) (lf 1103478675795738646) (lf 15772475619) (lf 15772475619)) (node (lf 3473717) (lf 7969786163542802956324) (lf 3473717) (lf 3473717))) (node (node (lf 1269787) (lf 1144042956669141016) (lf 1269787) (lf 1269787)) (node (lf 12027736550504854519879) (lf 9150666024534118629430) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1071986469458690218) (lf 1103500669920936016) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3375461) (lf 7305793455477668479024) (lf 3375461) (lf 3375461))) (node (node (lf 12013838499) (lf 136349911810124) (lf 12013838499) (lf 12013838499)) (node (lf 8781650092566125297862) (lf 1035944469373550664) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974931) (lf 1044925283435839508) (lf 974931) (lf 974931)) (node (lf 131950455947288) (lf 8191327255104513048646) (lf 131950455947288) (lf 131950455947288)))) (node (node (node (lf 221195) (lf 136347495612427) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 1144030862041055272) (lf 11745452199) (lf 11745452199)) (node (lf 999920078253867210) (lf 1080983764853358682) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178765) (lf 1044942876024799258) (lf 3178765) (lf 3178765))) (node (node (lf 10403094675) (lf 12885491736) (lf 10403094675) (lf 10403094675)) (node (lf 69823216672815) (lf 1053958872580833364) (lf 69823216672815) (lf 69823216672815)) (node (lf 13208400242012121219142) (lf 1103489671851704356) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3162439) (lf 7453376408669798318116) (lf 3162439) (lf 3162439))) (node (node (lf 88521223348365) (lf 139648446742568) (lf 88521223348365) (lf 88521223348365)) (node (lf 5973286981) (lf 12885721164) (lf 5973286981) (lf 5973286981)) (node (lf 69826438324303) (lf 7453151215494289850380) (lf 69826438324303) (lf 69826438324303)) (node (lf 3285391) (lf 999906881764573252) (lf 3285391) (lf 3285391))) (node (node (lf 94569074278532) (lf 126454307012708) (lf 94569074278532) (lf 94569074278532)) (node (lf 14295916691) (lf 126450683117640) (lf 14295916691) (lf 14295916691)) (node (lf 1108019663920054450) (lf 999900282278887444) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 136349911810059)))) (node (node (node (node (lf 1204357) (lf 11543543819) (lf 1204357) (lf 1204357)) (node (lf 3288670245) (lf 128654404042792) (lf 3288670245) (lf 3288670245)) (node (lf 9003002018649834406036) (lf 131948912230476) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2039929) (lf 1044957169273520148) (lf 2039929) (lf 2039929))) (node (node (lf 647185) (lf 11544002584) (lf 647185) (lf 647185)) (node (lf 8855301943827497320592) (lf 1144050653250650152) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 17114587343) (lf 9150666053121420951658) (lf 17114587343) (lf 17114587343)) (node (lf 3408153) (lf 7231916398394055458848) (lf 3408153) (lf 3408153))) (node (node (lf 116558702747794) (lf 5771984920) (lf 116558702747794) (lf 116558702747794)) (node (lf 15235326147) (lf 954868686333313078) (lf 15235326147) (lf 15235326147)) (node (lf 9076870068535266394278) (lf 1103489672657010736) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260753) (lf 891813892429758502) (lf 3260753) (lf 3260753))) (node (node (lf 10805829783) (lf 1116992773615976502) (lf 10805829783) (lf 10805829783)) (node (lf 44535388872717) (lf 1053962172457893978) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 7969876222341210996748) (lf 140203773452463) (lf 140203773452463)) (node (lf 3539321) (lf 999906875724562494) (lf 3539321) (lf 3539321)))) (node (node (node (lf 303109) (lf 12885721099) (lf 303109) (lf 303109)) (node (lf 97318390292621) (lf 12885721128) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426882133) (lf 1117009263874195540) (lf 66526426882133) (lf 66526426882133)) (node (lf 16376496348) (lf 828753600967917590) (lf 16376496348) (lf 16376496348))) (node (node (lf 1433759) (lf 4832165912) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 12886311012) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060556337312) (lf 1103472078591655956) (lf 122060556337312) (lf 122060556337312)) (node (lf 3309863) (lf 7674737335355692335136) (lf 3309863) (lf 3309863))) (node (node (lf 100065692762246) (lf 136347495612440) (lf 100065692762246) (lf 100065692762246)) (node (lf 116561454579844) (lf 1116992771199696950) (lf 116561454579844) (lf 116561454579844)) (node (lf 1630363545428901930) (lf 1103490773510832196) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3342681) (lf 1071984265803972646) (lf 3342681) (lf 3342681))) (node (node (lf 10805813393) (lf 10469802056) (lf 10805813393) (lf 10805813393)) (node (lf 7449731143) (lf 1144050657679884408) (lf 7449731143) (lf 7449731143)) (node (lf 132507192074449) (lf 828750302298767380) (lf 132507192074449) (lf 132507192074449)) (node (lf 10469179403) (lf 8781587035567761784900) (lf 10469179403) (lf 10469179403)))) (node (node (node (lf 4899151877) (lf 139646433034251) (lf 4899151877) (lf 4899151877)) (node (lf 3288719399) (lf 5771984936) (lf 3288719399) (lf 3288719399)) (node (lf 52232909840411) (lf 128649974808662) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 8191237156723686408214) (lf 3260675) (lf 3260675))) (node (node (lf 11879456909) (lf 11543543832) (lf 11879456909) (lf 11879456909)) (node (lf 12886417590) (lf 116559775957068) (lf 12886417590) (lf 12886417590)) (node (lf 15772442787) (lf 1103496267982045206) (lf 15772442787) (lf 15772442787)) (node (lf 3408183) (lf 891813892295540772) (lf 3408183) (lf 3408183))) (node (node (lf 10671595675) (lf 100066027552808) (lf 10671595675) (lf 10671595675)) (node (lf 1035941177349128326) (lf 116561118134344) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177963) (lf 134706148212846) (lf 16175177963) (lf 16175177963)) (node (lf 3506533) (lf 7674737344151785357360) (lf 3506533) (lf 3506533))) (node (node (lf 15235080355) (lf 1053958871507091540) (lf 15235080355) (lf 15235080355)) (node (lf 101553901283135817486237712) (lf 1144030862041055304) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 679987) (lf 747678906165018644) (lf 679987) (lf 679987)) (node (lf 11544002571) (lf 1044953874362466378) (lf 11544002571) (lf 11544002571)))) (node (node (node (lf 1269899) (lf 1053962166686400523) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 128649974693928) (lf 1450033) (lf 1450033)) (node (lf 1810651) (lf 9150639022727563657306) (lf 1810651) (lf 1810651)) (node (lf 3293453) (lf 7969930273233320935450) (lf 3293453) (lf 3293453))) (node (node (lf 12013723795) (lf 119859653066776) (lf 12013723795) (lf 12013723795)) (node (lf 11732696719070564040734) (lf 11543543894) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 128108608643271) (lf 134705745002532) (lf 128108608643271) (lf 128108608643271)) (node (lf 3293511) (lf 1044943976207532068) (lf 3293511) (lf 3293511))) (node (node (lf 990879889489084564) (lf 11544002636) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 50032947060803) (lf 139650862661708) (lf 50032947060803) (lf 50032947060803)) (node (lf 110621361578709332299202606) (lf 1044916486805815308) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3408241) (lf 972886383511928902) (lf 3408241) (lf 3408241))) (node (node (lf 56628540153895) (lf 139648446742628) (lf 56628540153895) (lf 56628540153895)) (node (lf 1744981) (lf 139646433263688) (lf 1744981) (lf 1744981)) (node (lf 8523817079) (lf 936830091722735636) (lf 8523817079) (lf 8523817079)) (lf 9328721960))))) (node (node (node (node (node (lf 286725) (lf 126453166161960) (lf 286725) (lf 286725)) (node (lf 10847144912193109418018) (lf 1117024659453182064) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1531272257522515988) (lf 1117021358502264904) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523800663) (lf 7969876226739257507860) (lf 8523800663) (lf 8523800663))) (node (node (lf 9887797105876965343236) (lf 136348770959460) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11216124826914795094032) (lf 1053962166686400552) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14832803997) (lf 1080990361923141732) (lf 14832803997) (lf 14832803997)) (node (lf 3260687) (lf 828752502127362080) (lf 3260687) (lf 3260687))) (node (node (lf 1220629) (lf 136352327729176) (lf 1220629) (lf 1220629)) (node (lf 12953518240) (lf 119858310971482) (lf 12953518240) (lf 12953518240)) (node (lf 135805324288199) (lf 1103489671985922086) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195211) (lf 1044953871812329508) (lf 3195211) (lf 3195211))) (node (node (lf 2214846491) (lf 126455381196902) (lf 2214846491) (lf 2214846491)) (node (lf 99740291233317385788735498) (lf 1053958873923010644) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090799) (lf 7305631306099873546252) (lf 132507192090799) (lf 132507192090799)) (node (lf 3391859) (lf 127556906319946) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597575) (lf 136350985551883) (lf 1597575) (lf 1597575)) (node (lf 10994736874783047434250) (lf 100060390408232) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 52232775720983) (lf 131948912345164) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905775456473) (lf 7969714098252183502870) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1187979) (lf 116558702215192) (lf 1187979) (lf 1187979)) (node (lf 1499315) (lf 981884785868357686) (lf 1499315) (lf 1499315)) (node (lf 14967087313) (lf 1103469879031496716) (lf 14967087313) (lf 14967087313)) (node (lf 3293467) (lf 936849888300892192) (lf 3293467) (lf 3293467))) (node (node (lf 47830433718291) (lf 116554004594712) (lf 47830433718291) (lf 47830433718291)) (node (lf 15235375299) (lf 1144019870683217974) (lf 15235375299) (lf 15235375299)) (node (lf 136905372803303) (lf 16443179070) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424597) (lf 127555698212902) (lf 3424597) (lf 3424597))) (node (node (lf 999887088878043286) (lf 119859653607514) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1495237412451287052) (lf 128655746220132) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9372026984762097385646) (lf 5903633724897170210836) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3383707) (lf 7674737355146901635140) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 116553870278667) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 139650862661672) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426865737) (lf 1080980466318475348) (lf 66526426865737) (lf 66526426865737)) (node (lf 1720444884563509310) (lf 101165136592918) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 139277) (lf 128649974317080) (lf 139277) (lf 139277)) (node (lf 101717107859607) (lf 139650863038590) (lf 101717107859607) (lf 101717107859607)) (node (lf 7181475939) (lf 1103489670777962516) (lf 7181475939) (lf 7181475939)) (node (lf 3326251) (lf 7305658340891777351716) (lf 3326251) (lf 3326251))) (node (node (lf 2214797335) (lf 1144034160575987736) (lf 2214797335) (lf 2214797335)) (node (lf 1630279) (lf 1080963973643943990) (lf 1630279) (lf 1630279)) (node (lf 131407546245291) (lf 1103512763743715396) (lf 131407546245291) (lf 131407546245291)) (node (lf 3490139) (lf 7674737340853250474026) (lf 3490139) (lf 3490139))) (node (node (lf 2617548835) (lf 139648446742600) (lf 2617548835) (lf 2617548835)) (node (lf 16040730831) (lf 128649974612040) (lf 16040730831) (lf 16040730831)) (node (lf 132507057660081) (lf 1044923084412551188) (lf 132507057660081) (lf 132507057660081)) (node (lf 9060286488) (lf 1071984267817238596) (lf 9060286488) (lf 9060286488)))) (node (node (node (lf 1188972293469110276) (lf 116554944118795) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 7449468971) (lf 139646433067048) (lf 7449468971) (lf 7449468971)) (node (lf 12765570287405265141786) (lf 1117019159478976598) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3547567) (lf 1044943975268007958) (lf 3547567) (lf 3547567))) (node (node (lf 936845490254913676) (lf 139649520484376) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16644571321) (lf 128654404042828) (lf 16644571321) (lf 16644571321)) (node (lf 1603336999258325028) (lf 134702523744288) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277119) (lf 972867685371592740) (lf 3277119) (lf 3277119))) (node (node (lf 14698143899) (lf 10469687336) (lf 14698143899) (lf 14698143899)) (node (lf 48933166964805) (lf 128655746220104) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856929895) (lf 6124985642184786214924) (lf 62129856929895) (lf 62129856929895)) (node (lf 3359083) (lf 108863999754302) (lf 3359083) (lf 3359083))) (node (node (lf 6778298403) (lf 126454307012694) (lf 6778298403) (lf 6778298403)) (node (lf 131955422773392) (lf 131948912230472) (lf 131955422773392) (lf 131955422773392)) (node (lf 2007219) (lf 828759098391920660) (lf 2007219) (lf 2007219)) (lf 116558702633044)))) (node (node (node (node (lf 548875) (lf 12886310923) (lf 548875) (lf 548875)) (node (lf 819750800901554310) (lf 11543314472) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311307530389) (lf 1144050653250650184) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 7969885233938512265236) (lf 7986667575) (lf 7986667575))) (node (node (lf 6346382602072256233604) (lf 1117019159478976523) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751766673) (lf 128649974808616) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825364418639) (lf 1144042956669141092) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195157) (lf 1044925284241145888) (lf 3195157) (lf 3195157))) (node (node (lf 5704458261) (lf 5771952152) (lf 5704458261) (lf 5704458261)) (node (lf 4765294659) (lf 126455380754532) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526567) (lf 1103500667102363686) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391821) (lf 828755801064947750) (lf 3391821) (lf 3391821))) (node (node (lf 2080595991) (lf 105565331357750) (lf 2080595991) (lf 2080595991)) (node (lf 1053955576127045770) (lf 12885721174) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 140203907735727) (lf 1044926382410612748) (lf 140203907735727) (lf 140203907735727)) (node (lf 3252619) (lf 999917876880851032) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 100060390408203) (lf 1335443) (lf 1335443)) (node (lf 129204227498147) (lf 1053942375476805672) (lf 129204227498147) (lf 129204227498147)) (node (lf 52232641372183) (lf 1080992560946430028) (lf 52232641372183) (lf 52232641372183)) (node (lf 1121531563521933528) (lf 828752501456273430) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1695889) (lf 126454307012632) (lf 1695889) (lf 1695889)) (node (lf 1466515) (lf 1116992774689718326) (lf 1466515) (lf 1466515)) (node (lf 14966988961) (lf 1103489670241091596) (lf 14966988961) (lf 14966988961)) (node (lf 3244321) (lf 1071957877122252832) (lf 3244321) (lf 3244321))) (node (node (lf 10256632915856673923090) (lf 1117009263874179096) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 46734412161093) (lf 981884780365283382) (lf 46734412161093) (lf 46734412161093)) (node (lf 16644907238) (lf 134704134553680) (lf 16644907238) (lf 16644907238)) (node (lf 3359063) (lf 7969876236634862157862) (lf 3359063) (lf 3359063))) (node (node (lf 158331889238032) (lf 131954281513072) (lf 158331889238032) (lf 158331889238032)) (node (lf 5436465223) (lf 1053968769527660646) (lf 5436465223) (lf 5436465223)) (node (lf 202317723713616) (lf 7231799298206673846292) (lf 202317723713616) (lf 202317723713616)) (node (lf 3506559) (lf 8781541999571487998020) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13221666949) (lf 6711476235) (lf 13221666949) (lf 13221666949)) (node (lf 792728653582860428) (lf 119852807815208) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12691760790363645214744) (lf 9372062998708729348180) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17114710238) (lf 972878684648833046) (lf 17114710238) (lf 17114710238))) (node (node (lf 270353) (lf 100067101294616) (lf 270353) (lf 270353)) (node (lf 135801968320663) (lf 119858310889544) (lf 135801968320663) (lf 135801968320663)) (node (lf 6913024067) (lf 134705744871444) (lf 6913024067) (lf 6913024067)) (node (lf 3375413) (lf 828759099465662500) (lf 3375413) (lf 3375413))) (node (node (lf 5972893717) (lf 139646433263640) (lf 5972893717) (lf 5972893717)) (node (lf 12027664488512367419458) (lf 1116992771199893558) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 131407411765419) (lf 134705745281094) (lf 131407411765419) (lf 131407411765419)) (node (lf 3277151) (lf 972878686393663536) (lf 3277151) (lf 3277151))) (node (node (lf 6644097059) (lf 126454307012684) (lf 6644097059) (lf 6644097059)) (node (lf 14966972615) (lf 116554004594760) (lf 14966972615) (lf 14966972615)) (node (lf 1085498367919390896) (lf 738671706910261268) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 6711083019) (lf 8191291226307494019142) (lf 6711083019) (lf 6711083019)))) (node (node (node (lf 1188989886728962064) (lf 6711590923) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 11879702699) (lf 1053958868151468072) (lf 11879702699) (lf 11879702699)) (node (lf 122610245066907) (lf 1144046255204073558) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260681) (lf 882806692369694746) (lf 3260681) (lf 3260681))) (node (node (lf 3422724115) (lf 1053942375476805656) (lf 3422724115) (lf 3422724115)) (node (lf 1392794) (lf 981901278542774356) (lf 1392794) (lf 1392794)) (node (lf 56631493189671) (lf 1103478676735262756) (lf 56631493189671) (lf 56631493189671)) (node (lf 3547567) (lf 7674728330355460833316) (lf 3547567) (lf 3547567))) (node (node (lf 88521223397517) (lf 128653330300968) (lf 88521223397517) (lf 88521223397517)) (node (lf 5973286983) (lf 116561118134348) (lf 5973286983) (lf 5973286983)) (node (lf 69826572574767) (lf 666609714825691148) (lf 69826572574767) (lf 69826572574767)) (node (lf 3506539) (lf 909834889216999492) (lf 3506539) (lf 3506539))) (node (node (lf 11544076450) (lf 119857237229658) (lf 11544076450) (lf 11544076450)) (node (lf 6107619411) (lf 1053962166686400584) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 891813891221798932) (lf 1859795) (lf 1859795)) (lf 10469801995)))) (node (node (node (node (lf 9518817198302440800260) (lf 11543347211) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 8486322024707295297670) (lf 119858310889512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311307415701) (lf 1144030862041055308) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783975) (lf 7969930269934786052116) (lf 17114783975) (lf 17114783975))) (node (node (lf 774704907278172292) (lf 1117024657037197323) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 864788446912544912) (lf 1080992560946429992) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967070927) (lf 9150639029324633423974) (lf 14967070927) (lf 14967070927)) (node (lf 3277079) (lf 7305658338692754096160) (lf 3277079) (lf 3277079))) (node (node (lf 117108525670533) (lf 136347495497752) (lf 117108525670533) (lf 117108525670533)) (node (lf 13356277955) (lf 1117024660526923888) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 134702523826218) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178833) (lf 1044931881713664038) (lf 3178833) (lf 3178833))) (node (node (lf 6375596055) (lf 100066027814966) (lf 6375596055) (lf 6375596055)) (node (lf 44535388921925) (lf 136352327729238) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773485263) (lf 936849886958714892) (lf 140203773485263) (lf 140203773485263)) (node (lf 3449251) (lf 891820483057057854) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 12885491723) (lf 1089541) (lf 1089541)) (node (lf 15771984035) (lf 116561118134312) (lf 15771984035) (lf 15771984035)) (node (lf 103367511405016791359471638) (lf 1144050653250650188) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007277) (lf 8191093041535610290198) (lf 2007277) (lf 2007277))) (node (node (lf 1302663) (lf 139648446742552) (lf 1302663) (lf 1302663)) (node (lf 303125) (lf 116561118855252) (lf 303125) (lf 303125)) (node (lf 14564335777) (lf 1103503963892465676) (lf 14564335777) (lf 14564335777)) (node (lf 3211559) (lf 7969876233336327274528) (lf 3211559) (lf 3211559))) (node (node (lf 100615985488019) (lf 126450683002904) (lf 100615985488019) (lf 100615985488019)) (node (lf 97926090784102505085681668) (lf 1080963973643829302) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076604459) (lf 134706147819630) (lf 61030076604459) (lf 61030076604459)) (node (lf 3178841) (lf 7969885243834116915238) (lf 3178841) (lf 3178841))) (node (node (lf 10805829789) (lf 116558702215240) (lf 10805829789) (lf 10805829789)) (node (lf 6375989323) (lf 1117021363334217834) (lf 6375989323) (lf 6375989323)) (node (lf 132507192107241) (lf 1044917586854330388) (lf 132507192107241) (lf 132507192107241)) (node (lf 9060401163) (lf 7969930296323065118788) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1630343) (lf 131948912115723) (lf 1630343) (lf 1630343)) (node (lf 1062946280693858444) (lf 136347495497768) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16644776148) (lf 1117012562409111638) (lf 16644776148) (lf 16644776148)) (node (lf 3195139) (lf 7305793441184017317910) (lf 3195139) (lf 3195139))) (node (node (lf 5436088337) (lf 116559775957016) (lf 5436088337) (lf 5436088337)) (node (lf 1107986675685179542) (lf 131952938975304) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15504007363) (lf 134702523662358) (lf 15504007363) (lf 15504007363)) (node (lf 3506485) (lf 1044931881579446308) (lf 3506485) (lf 3506485))) (node (node (lf 1270031589404983306) (lf 1117024657037197336) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12027736550504854511682) (lf 9372026953419035902006) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1071986469458493610) (lf 134705745363024) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3391845) (lf 7674728336952530599984) (lf 3391845) (lf 3391845))) (node (node (lf 15235063971) (lf 139648446742604) (lf 15235063971) (lf 15235063971)) (node (lf 1712209) (lf 1053958868151468104) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 8781388850795878055956) (lf 974899) (lf 974899)) (node (lf 136348502523928) (lf 1044953874094030918) (lf 136348502523928) (lf 136348502523928)))) (node (node (node (lf 352267) (lf 139646433148939) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 119852807929896) (lf 16040452267) (lf 16040452267)) (node (lf 999920078253867162) (lf 1117012562409193562) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195149) (lf 7674737332057157451802) (lf 3195149) (lf 3195149))) (node (node (lf 12013707411) (lf 12885524504) (lf 12013707411) (lf 12013707411)) (node (lf 69823216672799) (lf 1117009267364134996) (lf 69823216672799) (lf 69823216672799)) (node (lf 13208400242012121219110) (lf 1103490771363348516) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3211591) (lf 7674737337554715590692) (lf 3211591) (lf 3211591))) (node (node (lf 121506840682645) (lf 100067102130230) (lf 121506840682645) (lf 121506840682645)) (node (lf 5973352521) (lf 128655746220108) (lf 5973352521) (lf 5973352521)) (node (lf 69826438291535) (lf 7674512144379207122956) (lf 69826438291535) (lf 69826438291535)) (node (lf 3309935) (lf 127556503666756) (lf 3309935) (lf 3309935))) (node (node (lf 11544076420) (lf 128653330301028) (lf 11544076420) (lf 11544076420)) (node (lf 14698569923) (lf 128649974808648) (lf 14698569923) (lf 14698569923)) (node (lf 2040053) (lf 127555698065428) (lf 2040053) (lf 2040053)) (lf 100064618266664)))) (node (node (node (node (lf 1335429) (lf 126455380754443) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 131952938975272) (lf 1400875) (lf 1400875)) (node (lf 9002984002601856041108) (lf 136347495612492) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 206716307161176) (lf 1071984264596013076) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 385055) (lf 100066027552792) (lf 385055) (lf 385055)) (node (lf 1080969475564880016) (lf 105565331488822) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 17114587295) (lf 9372063010803357253738) (lf 17114587295) (lf 17114587295)) (node (lf 3162395) (lf 7305703374689027883040) (lf 3162395) (lf 3162395))) (node (node (lf 116558232961156) (lf 6711509016) (lf 116558232961156) (lf 116558232961156)) (node (lf 13624729795) (lf 105565330784310) (lf 13624729795) (lf 13624729795)) (node (lf 8781695141208057757862) (lf 1103490772168654896) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293521) (lf 909828290939273254) (lf 3293521) (lf 3293521))) (node (node (lf 14966595743) (lf 12886179912) (lf 14966595743) (lf 14966595743)) (node (lf 1495239061920104516) (lf 1080983770222166106) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9372026984762366017742) (lf 1044942875085275148) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3187075) (lf 127556502716478) (lf 3187075) (lf 3187075)))) (node (node (node (lf 565253) (lf 128655746220043) (lf 565253) (lf 565253)) (node (lf 130304007577771) (lf 126456722931752) (lf 130304007577771) (lf 130304007577771)) (node (lf 48934106603545) (lf 1144030862041071700) (lf 48934106603545) (lf 48934106603545)) (node (lf 2089087) (lf 7305658333195195957270) (lf 2089087) (lf 2089087))) (node (node (lf 1695903) (lf 5100601368) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578646) (lf 126456723505254) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060287901856) (lf 1103473178103300116) (lf 122060287901856) (lf 122060287901856)) (node (lf 3162411) (lf 7969885240535582031904) (lf 3162411) (lf 3162411))) (node (node (lf 100066162565254) (lf 139646433148952) (lf 100066162565254) (lf 100066162565254)) (node (lf 13222035588) (lf 8634031089679745056822) (lf 13222035588) (lf 13222035588)) (node (lf 1630361895557480490) (lf 1103492972534120516) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3359067) (lf 127555698245674) (lf 3359067) (lf 3359067))) (node (node (lf 12953329821) (lf 126454307012680) (lf 12953329821) (lf 12953329821)) (node (lf 7449862223) (lf 5771984968) (lf 7449862223) (lf 7449862223)) (node (lf 132507192074417) (lf 7231844334202947633172) (lf 132507192074417) (lf 132507192074417)) (node (lf 10470121496) (lf 8191327254005001420868) (lf 10470121496) (lf 10470121496)))) (node (node (node (lf 2751668241) (lf 6711509003) (lf 2751668241) (lf 2751668241)) (node (lf 4228259887) (lf 6711509032) (lf 4228259887) (lf 4228259887)) (node (lf 1558297154224275530) (lf 131948912345174) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3318163) (lf 1044942875756363798) (lf 3318163) (lf 3318163))) (node (node (lf 14026940557) (lf 126455380754456) (lf 14026940557) (lf 14026940557)) (node (lf 136352328261814) (lf 11543429196) (lf 136352328261814) (lf 136352328261814)) (node (lf 55531981545509) (lf 134705744887830) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522871) (lf 936849888569327652) (lf 3522871) (lf 3522871))) (node (node (lf 120407194837147) (lf 12886179880) (lf 120407194837147) (lf 120407194837147)) (node (lf 126457193447558) (lf 12885606472) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906726061) (lf 5534689831825006821388) (lf 15906726061) (lf 15906726061)) (node (lf 3539301) (lf 7969885249331675054128) (lf 3539301) (lf 3539301))) (node (node (lf 12013887651) (lf 1080980469271363668) (lf 12013887651) (lf 12013887651)) (node (lf 12396716465226540220432) (lf 119852807929928) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1666396739890462770) (lf 7231871355800711905300) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 100066027552779) (lf 1044953874765119568) (lf 100066027552779) (lf 100066027552779)))) (node (node (node (lf 1400971) (lf 126450683117579) (lf 1400971) (lf 1400971)) (node (lf 62125695688745) (lf 131948912230440) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832853205) (lf 9371999951612480929882) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 1044949473094664218) (lf 3326221) (lf 3326221))) (node (node (lf 14161207443) (lf 12885721112) (lf 14161207443) (lf 14161207443)) (node (lf 11732696719070564040734) (lf 126455380754518) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 128108608643239) (lf 1103512761596231716) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342663) (lf 8781541981979301953572) (lf 3342663) (lf 3342663))) (node (node (lf 990879889489084556) (lf 116559776546900) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 58829979623499) (lf 116561118150740) (lf 58829979623499) (lf 58829979623499)) (node (lf 110621361574202983892762670) (lf 8781316788803793485836) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3441009) (lf 999907981276201030) (lf 3441009) (lf 3441009))) (node (node (lf 10846928735012546469922) (lf 1117019161895043174) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 48933972369477) (lf 1053968763756265544) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147495) (lf 972858889278570516) (lf 8121147495) (lf 8121147495)) (lf 5100601355))))) (node (node (node (node (node (lf 548869) (lf 128652189450280) (lf 548869) (lf 548869)) (node (lf 100617059360931) (lf 1144050655263965304) (lf 100617059360931) (lf 100617059360931)) (node (lf 1531270608053633044) (lf 1144042956669141064) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800631) (lf 8191237155624174780436) (lf 8523800631) (lf 8523800631))) (node (node (lf 9887797105876965343236) (lf 139646433263627) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 106114751783085) (lf 1080983764853276712) (lf 106114751783085) (lf 106114751783085)) (node (lf 1826911) (lf 1117019159478976612) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 738678303980027936) (lf 3293455) (lf 3293455))) (node (node (lf 1677893651) (lf 139650862661656) (lf 1677893651) (lf 1677893651)) (node (lf 12953452704) (lf 1053962171115716698) (lf 12953452704) (lf 12953452704)) (node (lf 135805324288167) (lf 1103490771497566246) (lf 135805324288167) (lf 135805324288167)) (node (lf 3293515) (lf 8781623046772594769956) (lf 3293515) (lf 3293515))) (node (node (lf 2214846487) (lf 128654404452458) (lf 2214846487) (lf 2214846487)) (node (lf 120410416439491) (lf 1080980471687282772) (lf 120410416439491) (lf 120410416439491)) (node (lf 140203907735783) (lf 7231862344203410636812) (lf 140203907735783) (lf 140203907735783)) (node (lf 3424627) (lf 972891881070067792) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1204363) (lf 136350985707640) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 954863182198259752) (lf 11745468587) (lf 11745468587)) (node (lf 48934106488855) (lf 136347495727180) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775456441) (lf 1044923084546768918) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1187975) (lf 10469687320) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 100067101671478) (lf 12282388643) (lf 12282388643)) (node (lf 14967087265) (lf 1103472078054785036) (lf 14967087265) (lf 14967087265)) (node (lf 3326235) (lf 972878685319921696) (lf 3326235) (lf 3326235))) (node (node (lf 30238650343447) (lf 981901273039798296) (lf 30238650343447) (lf 30238650343447)) (node (lf 8338874188302428700867) (lf 100060658991158) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136355549880550) (lf 134703329247300) (lf 136355549880550) (lf 136355549880550)) (node (lf 3473749) (lf 1071957877524906022) (lf 3473749) (lf 3473749))) (node (node (lf 1318945) (lf 12886179940) (lf 1318945) (lf 1318945)) (node (lf 1495239061920055308) (lf 131954281152612) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9372022478413690945710) (lf 6051207677487115059220) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3408255) (lf 7969885260326791331908) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074117765) (lf 9060401224) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577765) (lf 5100863528) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933972287513) (lf 1117009263874310228) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204243271902) (lf 882806692101259286) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 2214731789) (lf 131948911853592) (lf 2214731789) (lf 2214731789)) (node (lf 135802102669479) (lf 11543347272) (lf 135802102669479) (lf 135802102669479)) (node (lf 6778806339) (lf 1103490770289606676) (lf 6778806339) (lf 6778806339)) (node (lf 3178801) (lf 7969741127546529169444) (lf 3178801) (lf 3178801))) (node (node (lf 48930482233367) (lf 128649974808600) (lf 48930482233367) (lf 48930482233367)) (node (lf 47834058006599) (lf 1116992771199778870) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307900137643) (lf 1103496271203270726) (lf 130307900137643) (lf 130307900137643)) (node (lf 3162463) (lf 1044943976610185258) (lf 3162463) (lf 3162463))) (node (node (lf 2885984291) (lf 116558702215244) (lf 2885984291) (lf 2885984291)) (node (lf 13893198023) (lf 131948912148552) (lf 13893198023) (lf 13893198023)) (node (lf 132506789224625) (lf 6125057704176870785044) (lf 132506789224625) (lf 132506789224625)) (node (lf 9060401176) (lf 7674755370644922777670) (lf 9060401176) (lf 9060401176)))) (node (node (node (lf 1188989885655154692) (lf 1035944471588290644) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 4228243495) (lf 116554004594728) (lf 4228243495) (lf 4228243495)) (node (lf 122610379350219) (lf 1080992560946430038) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178761) (lf 7969930271034297679894) (lf 3178761) (lf 3178761))) (node (node (lf 1204243) (lf 100060390408216) (lf 1204243) (lf 1204243)) (node (lf 12013887643) (lf 136350985551948) (lf 12013887643) (lf 12013887643)) (node (lf 195719848296484) (lf 1103489671583268896) (lf 195719848296484) (lf 195719848296484)) (node (lf 3309887) (lf 999889283538468900) (lf 3309887) (lf 3309887))) (node (node (lf 14698111123) (lf 119857237147688) (lf 14698111123) (lf 14698111123)) (node (lf 4899528773) (lf 131954281152584) (lf 4899528773) (lf 4899528773)) (node (lf 69826572574827) (lf 6272559594774731063308) (lf 69826572574827) (lf 69826572574827)) (node (lf 3391851) (lf 118759604551742) (lf 3391851) (lf 3391851))) (node (node (lf 6778331173) (lf 128653330301014) (lf 6778331173) (lf 6778331173)) (node (lf 1728595) (lf 136347495612488) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 792714902438805524) (lf 2023651) (lf 2023651)) (lf 116558702215179)))) (node (node (node (node (lf 286739) (lf 11543830600) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 11543347240) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117112149942421) (lf 1053958868151468108) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114800375) (lf 8191246162823429537812) (lf 17114800375) (lf 17114800375))) (node (node (lf 702640716170477700) (lf 1144040757645852683) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 132504104607917) (lf 131948912345128) (lf 132504104607917) (lf 132504104607917)) (node (lf 12913288357382577635406) (lf 1117024657037197412) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3227925) (lf 6494001599448057430048) (lf 3227925) (lf 3227925))) (node (node (lf 5704425477) (lf 119852807815192) (lf 5704425477) (lf 5704425477)) (node (lf 5033730115) (lf 136350985551972) (lf 5033730115) (lf 5033730115)) (node (lf 127008828350631) (lf 1103503965637296166) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440973) (lf 828759099599880230) (lf 3440973) (lf 3440973))) (node (node (lf 4228112411) (lf 100066027700278) (lf 4228112411) (lf 4228112411)) (node (lf 1053962173398212746) (lf 126456722931798) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 140203773485287) (lf 882806691430170636) (lf 140203773485287) (lf 140203773485287)) (node (lf 3375481) (lf 127557845844056) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597587) (lf 954863185621057590) (lf 1597587) (lf 1597587)) (node (lf 15772000427) (lf 1080963973643681832) (lf 15772000427) (lf 15772000427)) (node (lf 65426780905495) (lf 1117021358502264908) (lf 65426780905495) (lf 65426780905495)) (node (lf 1121531563521933496) (lf 738672806421889046) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1302667) (lf 128653330300952) (lf 1302667) (lf 1302667)) (node (lf 417829) (lf 1144014372453990454) (lf 417829) (lf 417829)) (node (lf 14832836817) (lf 1103490769752735756) (lf 14832836817) (lf 14832836817)) (node (lf 3277089) (lf 891800691847708704) (lf 3277089) (lf 3277089))) (node (node (lf 10256777031044749778962) (lf 1144030862041055256) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 55530505183301) (lf 100062269603894) (lf 55530505183301) (lf 55530505183301)) (node (lf 136355549880550) (lf 134704671424600) (lf 136355549880550) (lf 136355549880550)) (node (lf 3408215) (lf 8191237165519779430438) (lf 3408215) (lf 3408215))) (node (node (lf 1297054836638023696) (lf 136352328024184) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 6376005711) (lf 1080990367291932774) (lf 6376005711) (lf 6376005711)) (node (lf 202317723713584) (lf 7305586274501646270484) (lf 202317723713584) (lf 202317723713584)) (node (lf 9059893259) (lf 7674755369545411149892) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 13221798021) (lf 9328951368) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693907620) (lf 6711476264) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12691900403601495457816) (lf 1035947767908483158) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 140204243271902) (lf 999900282413105174) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 401425) (lf 12886310936) (lf 401425) (lf 401425)) (node (lf 828762948696850582) (lf 11543543880) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6913024035) (lf 1103512760522489876) (lf 6913024035) (lf 6913024035)) (node (lf 3391797) (lf 7231916400593078714404) (lf 3391797) (lf 3391797))) (node (node (lf 5972959257) (lf 1117019159478976536) (lf 5972959257) (lf 5972959257)) (node (lf 12027736546106405347394) (lf 1144014369366769718) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 129207851638955) (lf 1103512763877933126) (lf 129207851638955) (lf 129207851638955)) (node (lf 3318163) (lf 127555698294832) (lf 3318163) (lf 3318163))) (node (node (lf 11208532131) (lf 128653330301004) (lf 11208532131) (lf 11208532131)) (node (lf 16040714439) (lf 981901273039798344) (lf 16040714439) (lf 16040714439)) (node (lf 1085497268139327664) (lf 7231862348601457147924) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 126452897726488) (lf 1044949476047454278) (lf 126452897726488) (lf 126452897726488)))) (node (node (node (lf 1138699) (lf 126452897726550) (lf 1138699) (lf 1138699)) (node (lf 11879702695) (lf 1080980466318344232) (lf 11879702695) (lf 11879702695)) (node (lf 122610245001371) (lf 1144050653250650198) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293449) (lf 936849887898239002) (lf 3293449) (lf 3293449))) (node (node (lf 1812127763) (lf 1080963973643681816) (lf 1812127763) (lf 1812127763)) (node (lf 11946770586) (lf 116559776088148) (lf 11946770586) (lf 11946770586)) (node (lf 65428391780423) (lf 134702523777060) (lf 65428391780423) (lf 65428391780423)) (node (lf 3178821) (lf 7969876235535350530084) (lf 3178821) (lf 3178821))) (node (node (lf 121506840682651) (lf 131951865233448) (lf 121506840682651) (lf 121506840682651)) (node (lf 48933703852101) (lf 12885606476) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438324327) (lf 7231790286609372577804) (lf 69826438324327) (lf 69826438324327)) (node (lf 3162479) (lf 936856486981271620) (lf 3162479) (lf 3162479))) (node (node (lf 94569074278532) (lf 1053962170041974874) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698586323) (lf 1117012562409111624) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 936849887495585812) (lf 1859763) (lf 1859763)) (lf 126454307012619)))) (node (node (node (node (lf 1106053) (lf 116559775957003) (lf 1106053) (lf 1106053)) (node (lf 2751782949) (lf 11543543848) (lf 2751782949) (lf 2751782949)) (node (lf 121510330671253) (lf 126450683002956) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783927) (lf 1044949472692011028) (lf 17114783927) (lf 17114783927))) (node (node (lf 253969) (lf 1144050653250650123) (lf 253969) (lf 253969)) (node (lf 1080969475564880044) (lf 1144042956669141032) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 17114587355) (lf 9150666050922397696102) (lf 17114587355) (lf 17114587355)) (node (lf 3293463) (lf 7674593220167616217120) (lf 3293463) (lf 3293463))) (node (node (lf 85771907383428) (lf 139646433034264) (lf 85771907383428) (lf 85771907383428)) (node (lf 13624713411) (lf 1144050656337707128) (lf 13624713411) (lf 13624713411)) (node (lf 135805189808295) (lf 1103489672254357546) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211601) (lf 101166210334758) (lf 3211601) (lf 3211601))) (node (node (lf 6375858207) (lf 100066027929654) (lf 6375858207) (lf 6375858207)) (node (lf 44535388921869) (lf 139650862661718) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773485231) (lf 127555697999884) (lf 140203773485231) (lf 140203773485231)) (node (lf 3473785) (lf 936856480001851454) (lf 3473785) (lf 3473785)))) (node (node (node (lf 106501) (lf 12885606411) (lf 106501) (lf 106501)) (node (lf 8633859947400709554314) (lf 12885606440) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1777753) (lf 1035944469373567060) (lf 1777753) (lf 1777753)) (node (lf 2007261) (lf 1044925283570057238) (lf 2007261) (lf 2007261))) (node (node (lf 1433735) (lf 11543052312) (lf 1433735) (lf 1433735)) (node (lf 169328146415636) (lf 12886310998) (lf 169328146415636) (lf 169328146415636)) (node (lf 122060556402896) (lf 134705744805900) (lf 122060556402896) (lf 122060556402896)) (node (lf 3227943) (lf 8191237162221244547104) (lf 3227943) (lf 3227943))) (node (node (lf 819742003734659206) (lf 128649974693912) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 97926681079912863791333380) (lf 1116992771199664182) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630363545429098570) (lf 16443572286) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3227993) (lf 1044943976341749798) (lf 3227993) (lf 3227993))) (node (node (lf 12953329823) (lf 10469687368) (lf 12953329823) (lf 12953329823)) (node (lf 7449731147) (lf 1144042961098489962) (lf 7449731147) (lf 7449731147)) (node (lf 132507192107217) (lf 6051225691885624573972) (lf 132507192107217) (lf 132507192107217)) (node (lf 126452897726475) (lf 8191291225207982391364) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 2751602693) (lf 136348502523976) (lf 2751602693) (lf 2751602693)) (node (lf 1433647) (lf 139646433034280) (lf 1433647) (lf 1433647)) (node (lf 1794139) (lf 1144034160575987798) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 7674728322658879438870) (lf 3227907) (lf 3227907))) (node (node (lf 5436219409) (lf 11543429144) (lf 5436219409) (lf 5436219409)) (node (lf 1107986125593821334) (lf 136350985551944) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15504007331) (lf 1103489670912180246) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 101166076117028) (lf 3522869) (lf 3522869))) (node (node (lf 10404368998033136959498) (lf 1144050653250650136) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 127007486173379) (lf 9372062982216054931510) (lf 127007486173379) (lf 127007486173379)) (node (lf 1062978719843958954) (lf 1103512764549021776) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3424613) (lf 7969876242132420296752) (lf 3424613) (lf 3424613))) (node (node (lf 11476983971) (lf 116558702346324) (lf 11476983971) (lf 11476983971)) (node (lf 62127843418185) (lf 1080980466318344264) (lf 62127843418185) (lf 62127843418185)) (node (lf 811091) (lf 6494001592850987663380) (lf 811091) (lf 811091)) (node (lf 139647037456408) (lf 1044957172628963398) (lf 139647037456408) (lf 139647037456408)))) (node (node (node (lf 614411) (lf 119853479051275) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 6711590952) (lf 16040452263) (lf 16040452263)) (node (lf 999920078253801626) (lf 1144034160576069722) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244301) (lf 7969885237237047148570) (lf 3244301) (lf 3244301))) (node (node (lf 14161191059) (lf 116561118134296) (lf 14161191059) (lf 14161191059)) (node (lf 1432179319744348190) (lf 1144030865128407124) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 13208400238163494748198) (lf 1103496268921569316) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3227975) (lf 7969885242734605287460) (lf 3227975) (lf 3227975))) (node (node (lf 121506840682637) (lf 12886311068) (lf 121506840682637) (lf 121506840682637)) (node (lf 12101460473106039095364) (lf 131954281152588) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 110620845065368920025317422) (lf 7969660049559096819724) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3342703) (lf 1071964475802632260) (lf 3342703) (lf 3342703))) (node (node (lf 1368103) (lf 131951865233508) (lf 1368103) (lf 1368103)) (node (lf 14698569875) (lf 131948912345160) (lf 14698569875) (lf 14698569875)) (node (lf 2007253) (lf 1071957876316946452) (lf 2007253) (lf 2007253)) (lf 100059182333963)))) (node (node (node (node (lf 1597573) (lf 128654404042763) (lf 1597573) (lf 1597573)) (node (lf 1342097980609806346) (lf 136350985551912) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 9003002017000365523092) (lf 1053962166686400588) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 25233924214) (lf 6125039690877872898070) (lf 25233924214) (lf 25233924214))) (node (node (lf 647199) (lf 12886179864) (lf 647199) (lf 647199)) (node (lf 1080969475564863632) (lf 100067101442102) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 140202699612319) (lf 9372063014101892137072) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195163) (lf 101165807681568) (lf 3195163) (lf 3195163))) (node (node (lf 954848892909928580) (lf 128649974611992) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 14161600707) (lf 105565330898998) (lf 14161600707) (lf 14161600707)) (node (lf 9076843046387410583718) (lf 1103496269726875696) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342673) (lf 936849888703545382) (lf 3342673) (lf 3342673))) (node (node (lf 10671579287) (lf 12886179916) (lf 10671579287) (lf 10671579287)) (node (lf 12248998395249496195084) (lf 1117012567241195610) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9372026984762366017710) (lf 7674737324360576057356) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3219847) (lf 936857579513495614) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 136352327729163) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 128655746220072) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426882121) (lf 9150566961834990714964) (lf 66526426882121) (lf 66526426882121)) (node (lf 69826438225983) (lf 7969741119849947774998) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695919) (lf 116553870016536) (lf 1695919) (lf 1695919)) (node (lf 11437512780695877238806) (lf 128655746760810) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120960776274080) (lf 1103478675661520916) (lf 120960776274080) (lf 120960776274080)) (node (lf 3195179) (lf 1044943975939096608) (lf 3195179) (lf 3195179))) (node (node (lf 819742003734659206) (lf 119853479051288) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 116561454579844) (lf 8855392018564662329398) (lf 116561454579844) (lf 116561454579844)) (node (lf 13355938164155175485482) (lf 1103496271069052996) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3391835) (lf 7305793452179133595690) (lf 3391835) (lf 3391835))) (node (node (lf 12953329809) (lf 128653330301000) (lf 12953329809) (lf 12953329809)) (node (lf 14027448523) (lf 119852807848008) (lf 14027448523) (lf 14027448523)) (node (lf 132507191877809) (lf 7305631310497920057364) (lf 132507191877809) (lf 132507191877809)) (node (lf 9060024344) (lf 1044953873959813188) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 4899151889) (lf 126450682920971) (lf 4899151889) (lf 4899151889)) (node (lf 7449485359) (lf 128649974612008) (lf 7449485359) (lf 7449485359)) (node (lf 1558297154224275482) (lf 136347495727190) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3350935) (lf 7674737329858134196246) (lf 3350935) (lf 3350935))) (node (node (lf 11879587985) (lf 128654404042776) (lf 11879587985) (lf 11879587985)) (node (lf 136352328261814) (lf 119858310889548) (lf 136352328261814) (lf 136352328261814)) (node (lf 195719848542276) (lf 1103512760656707606) (lf 195719848542276) (lf 195719848542276)) (node (lf 3162431) (lf 972878685588357156) (lf 3162431) (lf 3162431))) (node (node (lf 10537361555) (lf 10469572648) (lf 10537361555) (lf 10537361555)) (node (lf 126457663250566) (lf 119859653066824) (lf 126457663250566) (lf 126457663250566)) (node (lf 16175177901) (lf 5682263784414951669772) (lf 16175177901) (lf 16175177901)) (node (lf 3359079) (lf 1044943977012838448) (lf 3359079) (lf 3359079))) (node (node (lf 15235113123) (lf 1117009266290393172) (lf 15235113123) (lf 15235113123)) (node (lf 12396716465226540187664) (lf 6711590984) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2023669) (lf 7305658332095684329492) (lf 2023669) (lf 2023669)) (node (lf 12886179851) (lf 1044957173300052048) (lf 12886179851) (lf 12886179851)))) (node (node (node (lf 1663115) (lf 128649974808587) (lf 1663115) (lf 1663115)) (node (lf 62125695639569) (lf 136347495612456) (lf 62125695639569) (lf 62125695639569)) (node (lf 14832853149) (lf 9150666044325327929434) (lf 14832853149) (lf 14832853149)) (node (lf 3162383) (lf 1044953871141240858) (lf 3162383) (lf 3162383))) (node (node (lf 12013756563) (lf 126456722931736) (lf 12013756563) (lf 12013756563)) (node (lf 106115288670369) (lf 128654404042838) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805726957799) (lf 1103475378334548006) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457353) (lf 7969903257133114802212) (lf 3457353) (lf 3457353))) (node (node (lf 990878240020267148) (lf 11544002646) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 99739700883462732043010058) (lf 981901279884951636) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192090855) (lf 6272586616372495335436) (lf 132507192090855) (lf 132507192090855)) (node (lf 3457393) (lf 127556637884486) (lf 3457393) (lf 3457393))) (node (node (lf 10847144907794660253730) (lf 1080992563899269226) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 46734814781461) (lf 1117019159478976584) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 7305793440084505690132) (lf 8121147479) (lf 8121147479)) (lf 116557292929064))))))
set_option maxRecDepth 524288 in
private def p32774 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x106e2fb841a827b014409e413f80a204fa049c079012504ee028813a8273014409c44218bee108220ec5f7083910662fb8418883f17dc20f462f8bea18ba318c5f50c613fae03d8fea82d301ec0b4435d80aa0d721afc05506bd41063089040a02b0c7480a4fe580a63f92899c14f035541e60289078a26301cc0758154a25f136401950ad819e42b2896c0d9011f01e4047413780a2066c09b46bd84ba034c14042218d7a0882863c18f0576431a1adc021005e0d6a895c045022d0d8602a8360a2531574128512781c20f92373c74f0dcd1c263758708a24b19cc34ec79d0d39448e07481410259448603d81a12229447e0f38ff6a23b066c060511b80620d02342c2750b4d028e34280a2a2330bfc16d511781c60f04060511581c60f0c06050ed802a43b433b511380ea42ba888c6f30ccd197e03b865f21f1443e34f86f4a21b014c284835ea17f42fc0d7438586220e12846d08d014541a61309068a217038c88447058f3e1c12884c07d04da03021c7c07f071d19fe051867f0f3a199c034800521c9441e14880c0a11f028c847812e872701fc1c9510580a609bc060510386e20f6287fc18f00e643fa880c3c309411aee15d86baa1ff03bc15d90aea1fb02b414e50f3a1e60e4a043c037010d43ee33586c0a1f30eac18890f786d60d3a341c683014543d638a83daa1e7009406050f18b76147a341c68321df19ac03446898d12028a876c78d0cad43ae0a2812e870b14d41c250e98cd61c62861c1452185439e33f80a2a1cb07d40ff47858f421e142ee50e38b8e0a72870c21700760192364c66b0d91437e0a280cd0432096c35d50778306437235dd0970e9e1aec0fe800f000a41da84bc66f0d2e425a846d08d0405437631f82fa8dcb1dcc37250db8b8e0a62361c74f0d85436602881a302711bc63c686f0a1af074412850d58b7a403a37ec6eb0df9434e02390d1847e433e0e881ea8d031a04051507f814641fc0aa500b81460f7c805867ea19b186c17050cb818a020c03390c98cd619da863c0ef025941860299060a18b0fac201421f80ea087a861c0cd2183061c0d4812d217f1a4c35650bd851e07aa85dc71f0dd619f233dc6c30e9e19ea85cc0db048a0a52046c07901b60914046465d8cba1c7a85bc8af021a276a83ec26f0419416e1f5844920b5198e3318728a0c309bc83050238bf6187a3d3c7a70e7f1e8439f47938f2a1e4a343c68701451cce39987510f591c8e3d087228d7b1af48118280a0c706f4183505781b2418a3d1c7a50f46415a346c68d0f3e19a235cc3c5018115d634286b9014615d410246bf8442028c83e86bea16b1e7435e50b3839213c410246b78f1a1ada858c6ad0cd71e3433550ad843242b2857c0a3211e04ca856c03900c919d63cf86748d8f1b1c14150ab9fde1d4a854c4e120df17748378752811b011c04650a780ea072484d8221214b1ad4851c79f0d7d423684686b6a11306f418446b38146021433f879d0ce5197e37e865d8146197c34446538d661aec329865d0cce1bec84446f78d06028a32cc0a30cfe1a0c32986590cce1bdc844d08900d1428618680a3069e1a0c84fc78d0ded427635d874f0df5426e0e481fea1330c442168354a12f0194001812ca12b01fc849c3bf0181424684780a2a117422c05146938f1a1a4a465c8c70ace232a847c693211b1e34341508b8d0a407c09646cb8cba1b2a844c007069d418e03c817320c51a463ce8690a10f00ec0668145210b0194832c0a320ca199a351c7730d4541ce83986b2a107063409650818f3a1aca34fc79f0d3d1bce3ce86f2a0ff1a7c83ec79f0d0141ee35481aaa0f303c409b46958d2a1dcc35c5077825a019483ac69120e71e7433350718f3e1a32837c7a50f0541b632e86baa0d71e9c3b3c7a10ecd07d635d80a30cba1a1a0f6c1ed003a07d2834c1c903f9419e14086c781461b1c832c79d0cfd418e022808ca0c3073c106477f882a0472330c6610efd417e24384ba9fe317ec7f846dd8b0e1922332c6650db941760ec81db0be5416e20290598e521884331c6630f31415e2fd8644a0ab1e44367c7a10d9d414e30985f505b218c2820c5f5208141462fd8620a09f1c9420246d98f4a1b62826c3eb0809412e09582bc8f0f1e1c2ee47258f2a1c92824c60f0c91411e24d9036a08b1c8439ec7a50e79410e39e87a50f1d4106292862ca07f06f425f503d8e421cb63d2872ca0770bac17682ab046d1b463ca86d0a0730c1c81bc2930516030281ac1df04ea08da819c12b086540c61398236a05f10e4816c3e9080540ae00d802f067540a60e981d105dd401618e9004a04f01fc1e3831d0725409608b802d03e1408e3ce86c68dbf1e7436f435980aa0d62810c6f9203f1dcc34a501d86b6406e27d85050be5406605980b90065405e0e981d50be5405602a83c706b1404e07b83f88e8f1e743a346338bea18ca808c5f50c1e18c2807c0df05fe0a72806c3d90de6402e3ce8714a013183c30a8526a00f09c42d2500580fe0f1c1c55003896618ea800c4a50c753ff603f83171ff93ffe02a831506b53ff61df838a9ff70f041ac4ff986fa14ea7fbc61f09c23fd63c887558f421d527f9c37d08c53fc630f86430f1e3fbe3d287a29fdb17fc22186209fd704040b44fe98c0218827f3c3f107e600ca7f2c1d704e608527f1c3ed08b9) (ReplayFast.packedGroup 6 0x48121d0c73f240e0e82386c7230eaa119626f85d708050e8643e888b0e1a1fbc03b807110be0e84434833307490e8639f870d00ee01c4232841f065248341d0487987de107a438c16302fd05760ae888f0bf62144310843f10e11fbe3f791f723e221e408284830c7617dc434904f088a21428fbd1f110f247dc445881d0c72057444785fb00e601dc03a855d1112159c91087690eda1d9c3c987450ef6489423051f1a45247c48fc5229a43e1fba913c22f05dd47c623d815d111e17ec03b807523e222242b392210ed21dac3b387930f561dec3209225890e16b430e83d5244710dc25b52218ace14ea90fc47b02c60bac90ec5e50c75486e0de8304a4331d94385446580e601dc1f383ef08c9413e039807723c20fac8278740a42b1e4431051ff88fe47d60b18474a3e70fbc239415d82ba1d0c3b5920f23e647fc8fa8888a3e705743a1876b23e5483e24187eea41301dc03a853aa20f0a2488347b78bbe18ea232c46310f10576232921100e601dc90a886923c221e43f7920908ca481c3db806f08ea057490c86470bbe483a90cc58d0b16030490983e30975485e2c680c0a42b17dc9075213837606d4060520fa412481c8fb863a88cb01cc03b8487092e21e443883ed08c94826904920f10f148462f4864aa41f222c90585f90c1e223430f87910e1a217c03b8071074648361eb8850a417125c325520980e601dc23183ed10e1481e039807708f61204902c87923c221a2901c28f060d48061178552a3ff18ec2f2881d23fb08bc17451fb851e17328fcc88b23ef157c40e51f5a3de21f28f9c87d23de22248f8c55d103947be03b807523c547b63c98768a3d7069c18251e98f2618828f3c3c307c603028f2c07700ea156c43e888923c7131429e51e187d6118a8efc6fb213e41b48eec6f7001607fa8edc077076e1d428ecc07901b203028ebc01b03d5475618a8358a3a7012404751d1809607c28e7c34f222201a2810c42d0f3a4084099478b807e031c041878b0d2219ca8e6c25d05ed472e2698550a39309748e3c687238b1b9c17b51c381920e6402086b2a383120c0c051bf807a0d9c1a791bda222019a7aed1bb1eba0dcc7a951bb86ce0db47ab51b988f605a400d808e88db11b47f55165810645940d551b783260aec09651b5862a456a8aac0cb008245528d9c299017e0f92897c4af0c75144626d912e8a1700bc07a80f706c2142c28885f2a36318f425051af808a023a8d6c5f70c7546ae242863aa3530c8418f85f2a0ff01d4131907ea34f01d413186bea34b0aec863869503f9468e0bb808ea3430f041b0519f849202428cec76f0e8211728cdc58b0c8d466681481f0a32f07148709073a0e607f2871c0e321c546561e68360a3270ebc3a85191862a3fea8c7c03706e20e6c8c6c0672317432404251898ce21c7c1ef5187834604fa8c2c2710b7a0a6288ec0512239460e2e2863aa303091c31d517f84ca1bda8bec0df07ca1714801517b831e05528bcc2a505dd45de2af8252a2eb16942d1917389a6155a8b8c30d069945be2c180c0a2db1574129516b809e0cea8b4c13922cf00bc1ac51658cea1aaa8b1d0e7067d45861e6835ea2bf156c2ab515da16206aa8adc3cd06b1456634e8156a1ef19ac347869321ee019a33dc037018a19ea8abc5a90a5545561cd8084a2a700c40f85151a29e03641f2514f8b8218ea8a6c0310679452e3a886890cce1bf403480070699452686f863aa28f17d431d51458d221a2a8a1c42d026545063a8907aa1eb1d4487a513f8802044289ec02303d50886067825900ea088289dc4e906c144e6125863aa26f0f3c7ff5135861a0d3a896c71507b1448e39e845ca22f0c5419e510381ba024287fc315067d19ee041867b0449421e03a81c7210d43de0888439025d43ae0bb863aa1cf0c6c18c85f2a1bf011c1258090a19706443a850a787d60cb4201509d8c5614ba16ac04502e644b2167c2cf0bd60b5284cd09d069d421e12c82208d6701c4359457584d215d280ec0552039197e1d9865ea04b061c84347a581a2440a3d0c3af07bd0e1603b83848f3f099c87f479d876a42623cac07121951e3602590248f17061c891478980aa445a3c3c18721d51e060c390de8eef0eb487b408780e2021a3bac261214d1dce02581ea82ab01cc0aa415780e6055a041c07101050e0603b838086ff01dc1bf438380ee0e0a042c0710109089603a8224844701d4111476f8f2a1e1a398c7950e611d5e3ca87568e1b1e8438646578f1a195a39bc78d0e6d1a3e3c6868e8ea31e7487346518f3a1942381c79d0edd1bb63ce87028daf1bb436b47458ea21d12394c7510e511c4e3a887128e031d44380476b8f021daa3b1c7810ec51c463c087108dff1e0437f47598f021d6232dc7a50cb51d963d287648ebf1e943af46eb8dd61dda39dc6eb0e751c7e375871e8e9f1d3c3ba474d8ee61d3239cc7730e711abe3b986ae8cab1e7c32a45dd8f1617723c1c7890bb9196e3c185dc802b196c00a46578cae005232ac655002919463288014a10703bc8415131830a44c2886c3c1221941f6029907ca06b01f481a503180fa40c27fdc0551ff50e2e03f838a812b01e404a409180f20242106c05304190e3603f838c872301fc1c8421580a60852108c0530421083e029820e8427014c109423780fa08da316c5f50c59)) (q (ReplayFast.packedGroup 6 0x99c6fd47c180a6014425284a9095a38146f18db31b8605149a6841b0bd217c46fe82d70f814d9605c80a726c7453c1f25361a676381a9afc46f25cd07360c380a30d0e1abc8368187040a04ac0d741cb839a072c32d535d8c3a196c3c7535b8df2427c80f86f7001204ba3ccc7010f314d6631d93578b8614c2290c2670d75147629085e70a39331601280170bee0cfc66253559c8e051475053539eea0d9c7bf53519ef24d3e1b38f6ea69b009400b833ea6173b34985534b8c46198c81753498bb617542185347828a3ac26dfc05500a2388c0a18dbea68b17ec3205343842e1efa9a0c4e90a5d4cfe05c802526714cf623e863aa677009400b833ca673156c1c65337802600148e753358c1e18ba999c4c309bd4cc61478308a65f0dc472a532d80aa0dac1b88dfe90cf01446dd47ff90ce1ffa995c36b06e23daa994c61305b218ba993c10d0811387e02980510292053c70f53258b8618ea8dfc2a3264938a62138e289e230c348df4ec59d8a086c7884da980a601440a4814d1b514c9626192070c1641ba433c86703f620ba437c1490f8d20c6437883103f620026ddcdbb028a052c6d54dbb9b76050c7105323840a1a5409953218042005c08e531f8286392a98ec4130c753aa60a28ea8a637393c0a18df2a63311fc0b1817aa62f05140a58db0a62b121419d531384720a523f2c7e50f714c4623f863aa61f014c028930d854a0b5a3e0c2bb0f811f3e3e787c506921f1a3fac7bf100204ac3fa530b80a63c3c10d8ec09d9b086410b8ecca61308643df530780aa085c76d5305802e008c0f8530388d20e2a980c66d0df20dac1a6800700cd47360c491cca5ff194c0ff52fd854a0baa97dc19f02714be6186836506994bde0e292f584d207fa979c48508314bc61ec90efa1de1c62977d01906c14bb61e78360a5d7142493752e984e6075c11e90310ab60a62973c31707154b9630b86488193097c06486f6a5c741741064707870215dc3a78706a5c3116c0ab52df832e09ac86e52dd831a03bc09952db832a1a1a96cc3250be54b5e05380a5062e013401952d588de4012633c2610409314e03b853503921dd411286c521461bac340827f0aed15261e58549064a0e3260dc5ff0bf2306c9058c5298c7484c95f4c1b8bfe174c2fc86010bfa318c5a286490ac6163c1528c6705d20bac10e815318363fcc7fc92d38ed61d0a968c13905ad4b3e455810d13ad1f9608687e4a59b014c107802901814b2e30790490b6a18b2964c6130a5618b2963c33108121c9c39587590dae1394962c5d9056d4b0e19892c1898a137a95fc48309754af630b864aa5770cbc26f5055a5761d6427085d10bb2187c82a82b6a5771b4c3cb82b70baa187a835c53720d6190295cc1e7056e1b4c36a87590e5213842eb8404a56f0cc438643ff8bae0ffc27252b58c7205f40bd804501214ace389875aa3cb13148f28536a56313143a987650a6d45ce03f807d22e54abe13d85aea55b3c641b38f1aa5573c3478e85351e4d1df63ab877ca5531c8439684328dbb185436e52a787ae16b2952c6110c5d4a8e014820ca543171414c529f86664a762ee872908054a6e08e817ea53301e400c807d00524a0294bc7590da549fe03c807d051e49fa94ac63904a14a3e03c807b251d4a4e2bd874f0d0d4a4626284e0a51f120c0de817c8fd301fc03d847d250d1ef63de810d0fd1412e306904aa51b0fa421e8404a5170df429e52898dae1caa943c3ef08f14a1631c817ca50700dc032528183e2094a93fc55f04a149f600c802903e1199630086648f37091c14c4665857a1884332879aa4f700dc8c6527984e6075c1075277a0ea04b293ac26f24dd29ae024809094b329ac52c832f149149ce2e885d70861077e0ee81df0be549c603a82590d0d49be0e7820ea4db0714328526b80ee0ed43a8526984ce065c37b5267808a499606d823b0121190e3018642a4c7037c930c19d0181497e7b883711f0d49766f783711bd5496e1e7835ea4b3171c92bc3c107c93d0e7a1826d1ead1e8e3d1878ea4ab13147fb525389ce49467fa861ea49f1314272524d872e0e546b7524b8b5e49263308796a37b46f41a652479aee05246ae47a78f4e117a922c38b0ab1490e16d8630a483038406c8d74a47f00dc1cb8084a47b116c1bf523b8dd61b1291cc04b023948de0c680ef02a948d68648082a27f010c89f468d86e610043468066a46703a40778d5e8d1b1a3408850fba1f6087a918c04f03e148be0278032a45b135430c85f2a45709640e38224850b16ac1425229833e03e409f481d878e2072848c187212204c2912c5392433087417447ad8e8a1eb43a1876b0ace14dc2e88640a41f092406d8090853f18e40bd84ab08e90a5e14f80ab052d483615282e8a40f130c270520589ea47e63af8752a3ef1d5427050a9898642a28f8c4810c75223624084188237048400d811a9117159c3214889892a0e3243ec3ef0831217e22983a090a3156c31d481d863a0d821cfc55f0a55057640e887d10a2483c0ae888d0bea01dc038863b0abe157442f888b11120cbc1cf51e589be1d5c3b4439f87ae0e7a447c55d0c750d0e026833c86730ce400f8342873f0e7c90c91ee90d3013c1a147ef8e220e921d0c47d07de106a0aec3a10f2205721d0c7670742479439f807300ee481c31d85f72452) (ReplayFast.packedGroup 6 0x7ce92485ac8397105c02a80530c8a072c1b881f31bbe3ccc6838f370dfe4d920f9c645082e07cc11084af00aa1dfc663863a844307cc0e583710c8a4cec20b80551c16426c110479b85761e023b9c14522ba019237fc021002e104c24181188443008400b931d023907ce0e583710c8a015401186ff0f3608840e481c503e610ac7a287731de907ce02a801700463d1c77d824103e51e6e02a8e0b0856384237fc1cb06e24cec05c80a700aa4d440e693528443072c1b88645082e015402882211cca3f3c25a8ebf028a02dc05380550f7e086410b8f5f1df617143cd4221882e072c1b8864500aa18ac9ab842b1eb6086429880b700aa008c2e0855b0abe16d499f82371f8e3f441108f448397191499d8417039601540288f6b1bfe34ec72a81950dfe3e9406883af1f5618ac6628eb1096218ec6de805500a63ca49ab8f530432096c6cc8dad268207fa6dec05500a63ca401181c9038a3cfc775877384821dca6ccc05500a63ca412d86b720da1bdc93880711e7e366412190569b5b01540298f29016e008c2e1855b0abe16d499f8f53046e3eb47d18f3f0392088629a8220998b01547b58fab0c5637fc24381a708aa104c25d46ffa676191402a80511caa105c25a8eb1028a0f547b584371f560ddc31586ff0faa19763cb86228c8b0dac1b3933b082e072c05c80a700a2197466286451b5a18ac22a84131b7a1f1c216932c9b7b072c20b933b06ce0dac32e8cc51b5a18ac22a84130c8a02e405380511b7a4cb69b18e569b7b018c99681ca9b5b0dac1b3933b082e015402893511c8e36f40a284b51d4133160288dad085a33126dec65d06d60d9c99d81cb0172029c02a805300a24d447238f1907ca1ed42e38f48998b0ee405c80a700a601446628e031b5a37741f28195096a12bc2e38ebb1b7a37a46b7814500e236ba32ec36b06ce072c99d841700a23ee472e842d096a3ae40a287c687bb19741ee4fcd82da023a437c56909e51e663cc837690030db41b98f6a882f105c0128021002e120c240833b10de047c4004e698bfe1882437c021002e047c02a836d06e637fa400c0551c1a0d9c70244178396105c24384b6882f02e4053805110de0d9c1b69273082e4d8c7344417839621bc20b836706da3f34216933b100246ea7e6c05326763cb2437c05500a621bc79a837326763ca2437c0b9014e0154028886f19b24d8c732486f882e0154437933b1eb921be10c81cb10de01546a4863b26763f342e08fd48f6b0ee40ca842d0f6a36be067821904b61d44847866700060192400c219100121be2128800882f105c437836706da4cec702486f839601540288daf10de38329a4c4250f8d4d1e17f90e2a6870dac70a532d885a2002437c42510dd4c86990836d06d63e1a990cf7b06ea3de220bc41703953f567d583731fa9105e3228416a62f35241b98d3aa2fb0d9c1b68fbea137351c6a5c3711a75105e2438417097110be1b6836b1fb9105e05c917d096d072e21781cb1a960dac1b3836d082e426a987c0b9014e3efc8e8c5c707c9105e20b8fbd094a3ed284dcd4b03960d9c1b6927323a2426a939c7cb1a8147461b683670172029c99d93631f7d426e1b6836706d6009400b833d1f69352e21781cb00aa01440118d4b1bc2426c1ba8e5f23a205249a18ef4a137015401280171f960dc419e8fa69fa7098484d4d4b8396014402a8fd31cc210bc6a584ad1d7a051406680531e6a008c93990e123a23bda939c05100aa39842568ebd030e0514066915c9fa70dcc02a8fd326763eaa8cbc217232d3f4e1b9842f0396352c2528fcd00aa3f4c69d914e9fa71f2c8a74fcd8172029c1f24d4b8172029c02a8fd31a960dcc1ba8fa91fae3f3420b93629d77005c8818eb38abe18ea70dc60f0c59383e0a387d7830e06ba3e9c58f0c911f2e01280170bee0cfa20bc025002e105c19d47c9816e029c14e46458042005c322477f8042005c8d6811c8c8b17dc08e45b182c64bf2218c617261d072e21b842f00aa014c02881cb06e20d9c99085f708a612042d88fcd1e66397c2558ebb019a05140c387d50f8e17fc30e87910f1e1b3c7f7872d269210c41f687c9092e1f5c32282670d76085c15b45b180aa12a49b28fd6885702e405381cd8b820f920e5c42f0efe12a42558e1b0946383c21b93210bee114c20a87c70c761f542ff87af019a015402980510f963e9472b8f2b06920d1c2158fb90c3a1e5c3c7866103960734134825b1f7616c42da87d28f9717fc1b5861d0f221e3c3aa872d24e6137c3e54e1b80aa386c72dceb106d63aca3bfc77f1cb60dac70d8f9f9f6e12d475b4e5b80aa386c7d4477f80aa008400b8e5b0efe3ea272dc0cd1c1e10dc02980512642114c20a87c70f5e1f5472d8f2f06920d1c2ff842b0c3a1e3c0e581cd04ce3e6a70dc4152699383e01080170efe01540288e0f06d63ea472a84ab268d383e7078fb71cae12ac0a28eb29c1f12a425a8e5b028a3ada6fecf6f09523dca6fdc2bb1f3d378602a80531e6a37061ba8f328f833f3c1ba8fd4885f10bc02a87c11c164cec99647c180aa10bc6638e0f0172029c3e084a526c51f0602a8e10885f0dac1b6842f1c32385c2548e1a885f0d9c1b6836b00a24d843e08def1c2a18ac2558dc1019a4c5c0298de100a236c43e387af0faa0d24215842f068e18743c781cb039a))) (q (q (ReplayFast.packedGroup 6 0x21042b386410c0a20da430c07700ea47bc91088868fbb205429d807700e21db43b587130f560e941d183d507ae1f742b3885a8fbb121c31c885b0c824d14303860510e6211482984bf037a1f72401c7930c3d14ee40a807700e201d429d853d0ed21db43c987570e261d141d283a307aa0f5c40188609ea706f495f4e3d82c638f2430c639097612dc21b8845106a06f431187f2900701cc03b848708c2218479f8497100514ee039807700ea175c26584c502ba1854324864b0ac614ec3b6874508c621827a3c1cf04192116229884d0666211240ac81510b9218624b8876902b20542ae886123de13143b487571e7e1ff27a2c10d25193cfe0f384e09e6f18543244f338ac64b92797c26f04253b16016801b03e13aee00d802f06793ade16082109d6b073c1084eb1819e3a62757d07500cd0d4618683509d3b03740494e9b879609d42a685a09d334cdc97f4c678392319a74ac04b023d3a4e199924e97fb120420d432b86d60caa3e0c5690ace2ff2217c42f0f8139961998331148d398e0e2826703f9396e11c90ce9c8311ec71ec3ef08e91ace06583b10d65388e26b80329c230c3c1ca837e9bfb14049764dbd8a9a0e326d7c1d720611f5602781ef048244ba3e7c16b1fd51f2e76282191b791ece4ac81e713051ebe14a855f05391bfe06f81c1052a0a742cfc4831d6516762ce80bf0b3d1916117824e882f130c903856924090d1e2f385e10bda41740e6c26f041d072e27892f481db07340e580ed00a20db41b3933b1cb107360e580ed068e0d9c20b84af00a202e4053863b2676073472e441780a21f2c66b434781da072c99d805106ce0dac72b41cb81da015420b933b06ce0dac37f81cb1cb612ac3ea8f9e8397105c3d980ed06ce0dac99d86ff1f7218ac32280531e56072c0a183470faa3d547db9357094618ea37fc417096a072c0a187af01da0d9c99d84170f66014c25487cf019a1f5437f8f2e8fab072c0a187d501d91f3e0298eb71d263ae40ca83b9085a1f3c6d78e9a9bf718ac2984de1830205a26dfc46f02d136160c380d3211d341e10f86c324e1219e06391648f9f18ac3e3c5c70a611bfe0c380e9217e1bfa3dac6ad03551bfe3e191b71f350d1e0c380cd01d242b410c825b0cce19ac34890810f0e0d241a391dc8c8b1f2c69f441781da0dac1b68367082e3ed437f842f24e6072c3d980b7097e1ed43228f608f6b014c79c81432611105e0e581430f8e072c0a180ed0f6a1ebc1b3836d00a60d1c99d8f2d261e3ad48dd80cd030e105a3dad33b095a072c0a180ed06ce0db40298f2d1f7a4c3c3da91ba8c8b191431d47bf8bd217c416b47b383961ecc0a187bf01da01441b68e4c8f7f072c08287b310ce03b4028836b096a4c7a3d9c7b300c21efa3d9c0ed06d6014c3d987cf1e3e43849828edc99d3091c89747cf839600e43d980650f9e33a4982930a99d302e405391d08f9f1ecc07681cb0172029c02a80531e4a42b47a783e50b7e14743e747b3a6761eca3eac42d0f8d1f0e0ca842d025d1ece333869101da0dac1b3836d039601447b88f6f1c8e03a425a8dfd1d4210b43c340ed80aa03b43d987c326764cac25a8f788f87072c02880550f6639240a180ed26423dec25693491ef91ece99d80ed00aa1ecc7ea84b506551ece02a81cb01da1ecc11084b10c5604143e181bd08aa02d4010841f0be20fbc0b482ea8f8703b40e587b30faa050c3e147d580aa01449978e5e8f6702e405381cd0966015431d84b5262d0cae7d583711f9d0886110837506e63e92110cfa706e23f2a076c1cb00aa03b41108e9d06561ecc12480a7002e023c02a8ce90f73120c31d47b3814e005c04847738c76170c14c432b80aa00e46c280c50656199633b8082865701540288e2301d2014c74a81051b7e1a4c8db8eae8443072c076805500a2388c07481051b7e014c74a90ad0cce19a48388675019e00e408883fb269a3ac4196832b010a36646c28e9921a63a243d9926c81db072c01c805500a601440a582210f721dcc04e81870312392471e8e5f1c820dc41ba90ad043239547308e650cce19a4315908120e24d341fd8111001e03b40fe86650fa91dce0e580cd0072015402980511a0e3ccc72f8f5b04321dca683c1cb0296033401c805500a601441b881ab0d5a19ac3478de1215a38f46838f289bc301540288f531c82341e9a680e907f604423dcc0cd039600e402a8105014e014c02887b91a0e34a478d8e49030e1dcc24191c122924c1a683c2210f7237ec1b88d0703960dd475d80e91c21341e02a8053004a005c6f08d071e52398c79b4ebb80aa0144012801719b239547308e651cc718ac98a93589c23052c066803900aa061c86181a905761ab47ca868f02220fec9a64dfb8442072c02a805300a23ccc72f80e91bf6430a3dcc1cb02961ee220bd0ad04b64192110c221030e014402a818b1cc633640e5814b020a129420b81810f7136f610b8ed08443072c6de86ad1c2219ac0a580cd007201540298051044238f468380e921ee3cfc79a42218296033405c80a721c23aec3dc848304413cfe25784169d77015400b802303e233d2708c1cb029604148e087b89bbf005c89e4dbd8396052c6d6c0cd0355366603a81c90ca9331606380848eff00fc08846ff804a005c240833a8c8b170c80744178172029c110cebb07c9) (ReplayFast.packedGroup 6 0x451c23482eca2a74dc49b183ff22a626829b8c3ff26c24dc49b183ff22a626aa9b8d36307fe454c4d889af133e269c262833326e210ec4d15153851e27cc1278251071a011c8a953798bb6101a9bbc0dd011d4dd6199937189be3fd4828536f8e521022899c5ff172d43c623d863a93e70efc878468587ee059c23a453f83ce481a1ffd36307fe14fc4ed821d26c60de426291e30ed2271c3ab92bb13690ffe1ff847b228d0ffe29f936f22fa0a3c10e936306f21a144e783331402280c2fd89f30c421e443918409056a0ffa4f9c43b13cd0ffe31087910eaa1c8c1ff84028d0b478c3b4876d0eae1c4c9b8879313a627542fd86210892228a29fd36313ea4d8c4eb936f22fa0a3c1158227043a4d8c1bc9133228e11a497e868513f6265c4f982a30a7e0fa44f14685a6ce1a12899d17d043a4d8c1bc89cb13f227ec2fd93750c421e44899832d13754dd622289baa2fb45f4325846924db17ac17546858a4a1844342926ca6e70efc1c6537186663a4c1d281e301020952342c5cf079615241068684a6df4d8c4d0821d26c60de44d5936d934e267c8f187690eae3a4c0f3895ca40b1494902536b866640b29b4c2a524594d9e18e83c707194d962f882ea8a7b14f44d3536388fe467e0b1919ea6c3214c32553578c22148a9a8c07f1fce106420d8317022600ca9a6c48908b9216e03f8033022e216a821d04308c54d263b493418eae4b02997c0f3022d215e0768856906703b4419531d85460ada012c02526394cb6086905aa6430b9467747798eca1de298fc02f003e047298ec0b907254c5e070817c8a7f132c301853ea62b1ca43ad530fa5a6118a985c6150a45332e66587a8a6130b4c983c19f01f205a2980c5db08094bfe0a992fca5f70f2c2d152f58f22187a401c8030ed14bc63c98622a5db1e4431152e182a60baa946c77b0b594a0630185690c8149b6994926ca4e7131479f526d841a147292cc0e3053948163088518916b043445a453d898a14f43b48ccb135d47d6307919aa3db0fac8f09045080547763868790a377043444f51b981ae43d28d3c4c5223d469600f81f0a31f066418350f18796173229fd18f0a7d1e8e3d1862089e70d24279453f899615bc29f4685a1e21a128d1c331205d467e23a85e30c75332e3c990229987332c661863f199d463e3b787688c8715a4321517d8f6e192a8b2c8f9069223fa8a4c5fb1fed44f6136829ca2671c8c3b384030bae14f287bd1ed2441436e0768842a1ab193432586151d35433e1708304a187183c32550bf84ea168a3f0c0ed0fc142ce06892f08e0f0edc38350ad809e0cf283fc18f20fd41d60c791a69b7b0f2c6de50578c6a4a02437c60310dd40d60689300819301c4064428581ae0a12818c0cd226540860ca90209fab098c17e4fd184ce4692285c3cf0a15197e068865e86570f5419546458aba19123bfc0eb0efd3f2e8be8fd49f8f06449704fb781c649627d2c48323713e8e07190da9f3f00fc0414f9b8196463a10fc263043d1e8606a87a0870b0ecc1c24f9584ca42ca3cac0370f29205623f88149c7b11f471e4eb783b23ada72dc04f1cb538461d58e109b7f06846df4f61807e33127afc27121a93d6e0cd81389b0303e497d4d7f81ba467a439c0d92345021e0628086868f13f41a3446d834211b2430c54b206920862a3824308c902562af855b08ca025405680930122204400f8390812b157c2ad8465071e0e34408801f012911963e7884501210e8e1d184650ab61574410485b862e107a42ac38f071a0c8c8fa4845803a007c420c237017e0e3240cc4f11d31205e039807700ea1cf43b291ef0a7a21dc2eb8462902b058c23b48118c721f6e0b184750be20bba3e7c0ab015a08dc018838c88cb0e8c23247cd87a214ee13a80c088cb119440a807700e214ec40d91ef0eda1c4c1d2832f102114ee40a807700e2157c44091ef0eda1c4c1d2832f10a91196448855f103d0e8e03980770a761f34243885b08ca0e8c230887b0fb6207c0b18639037a05f4387c24920c50e8e29d88150c7201dc03887430e220e8c1ea870f108a12fa232c7cd0aba216c243853b0c7201cc03b87db0f9e1c2c39e84611032058c232881707de11e43eec54705d9119629d87dd08ca18e40de84bf02fa037495a47cf8a761f742ae881500ee01c41d287cf0666205a3e7c07700e220541d183d5074a0ca42ae863900e601d442084bf084222340ce905707de1f3c6c085471afd1f363e6885a8e1f14ec40a88410e1e21aa42dc85b0aba203242dc53b1079214e2f582e8909b09ec18347cd8a7618e43e684b9108b06f43edc7f10aba1f6a3e6c53b102a210442284650f991c3e38788528fa33d143318fec8e1f10dc03b807107ae0cb41d1870f0e4a102408687d08f9b10dc03b8071109a0f5c19683a30e1e1c94204810d0f991f763ee881a88cb10dc40a807700e20ccc1d2870f0eae1c94232484590d6157440b4841886e14ec40a807700e2114c42288410aba20441eb832f07461c3c3c9875709be174430e8824908301dc038884d110621b41eb85ff0746210430e484580ee01c4429889307ae0e8c31188418f261c3a3eec55d10fd14ee40a807700e214ec43087690eda1e4c38983a507460f543ee83d7106a18e442d84bb096e06f421b884520a21fca3eec53b10c21dac3d584870fba)) (q (ReplayFast.packedGroup 6 0x3fca9d6c5670b594eae15582e89f5302bc7d453a981da1f129d3d37505d14e9603d82eaa74739347908f4d1d4e1e6c7b353a1a4523ea409f539f82720b3a9cec3c924a14e6e26585650a7107ce1eb81f299070df4641539985d20c1c9cbc26d01b60a629cac2eb05da01f49ba539380f601f4176539182be0baa579d2fd02be4bf4579815b02714dd615582ad00654dbe30085ff16394b4617682eb00fa17ac968536d817e02b414c526da4da192a9a6c93706fa246a97ac26d046d4b4681d82ed253709d43244af3854a185c57982d690c30ba443085f2a4a30c5c1c6524b8ace4d12912c4cb0ade4892908c1b9060d481615292d0a3f7054c7f951f5a496408a8f4c5690b5943561e783589f5302ec81d4c8387da12243d6845c98b71224320498787da4d32437c613054a216e17482eb1b5e056c0af92d08f9f0d2443747318e621d02012d0d526c1005603f80150bee009400a87cf0bee11f431d855f1c7a261a3e7c0150f9e120422984b7077e122c1c683ef062e22323e7c0150bee01fc3e78025804a120424584bb071e0e4405f8031005e007c191831710b6107c0b5863b0abe40ea26bc61909ae17ca62ac1e7143d2bce6d782e895e317b42f4820b0a45262e2f782e88f9f1f3c00a847d0bee18ec2af8e3d13111f3e00a85f708fa18ec2af8e3d0f9e17ec4c184c5223e25623e7c3ef08fa11d40b285f70c761f3c2af8e3d131514f67fa861c83bf0c5c1a1410f809e012c20f4015802a043c57981df002a043c1c783cb077e157c8fd8b84821f043c00a81df18aa409c1c7839107960c9490283bf130a47d41bc8af715e24a6c3b487570a793156087801518472ad42fa855f0c76120c4d048038bea0a9430985f28a7b2bbc9398a10821f14f4087801503be409c1c78391017e0efc1e58031064a261411b8803130a2bd2401c3bf079648344c28aa30c020efc1e58985241a02fc1bc880308ca17ac177815325ea1cfc5768463160b0fb45754803930a2bdc4018af0930b157c8fd453d821e005429e8b8b171217ec262911f1469200e2fd88032535205e92892c08a7b2e0400ac10f002913461f5815587d23152087c1df0c9a0f2c1c7409583ce282a00ac1df204e00542af838f07220f2c017801f064a0c5c40b9205023a0254589810f13022c1c46f8aff021a1224703410f98e2308c62d8c8317ea0cb424483491f5102561bc81df204e005431c855f012a0e3c05f80bd077e0e44017801f00620c941e58817240a055425b8437046e043c268853d06663d4c96087530eca4a6c4c244d189a22c1240bc1df002a18e41c783bf08aa12da29ec3ff023a05fc0a98ab923da0ccc5594465841a148a00ac1df0916005440b81df091614f42fa80150c76120c232838e93030ccc1988bc48a7b00540ef853d13012c3608684049303122c40bd2111ea6261a29ec1df002a122c29e881703be122c4c08a011ea62ed24c0c1df0bf64cb4245838f079647ec480481793de3d4c5cd453d94063d4c5db401583be01fc00a848b24223d4c1c78391017e02f401781692075043e56f810f15c51346586810f87d6132c301929b0ed24dd43b74015802a17d40ef83790c760e3c1c880bd077e0f2c01791fb09060ffc10e936c802b077c245810f0029122e1df838e802b0de41c78391017e02b405e89f3006200bc185823702aa00545618f53131100562458015086e12dc24183fe89170a547a9898082ab262c95f81bd1589043e0ef939106f20e3c1c880bd077e0f2c017830b23f6043c5cf83eb17522de44d7937b0906488a087d36f002a10dc25b848307fe087429e401587d617ec82891e90f221e3c3a08723102e11748f084050916043c08482b102aa1e1435184d100294dbe9b78437096e120c4d2539183be0e3c1df83cb23f62eec5d083eb16f62eac5b5844526f54e2e2b786030c814d76151935ca6fb0ccc386537b86664dc69b8872708054dd615082e8a6df2e64262937516e148469bd838e88cb0f2c8fd89aa87ff05a417641df87fe157c23281df0abe25f24bfcd71085a35e20efc3ff03be18e490887ce90ab18e442a83cb0c991f3e99f855f00fe19349b083cb0b1a1f3c0604845843a478a0efc3ff0abe11940ef89869023087490641df87fe157c2328811108a4e2c0ef898a8d0b4dbc3ad41df87fe157c31a933f0c721a140ef89750c0e0a8c262937d0ea6196c1f4897ea6fb0ffc2af937ca7170ffc2af846512f521161ff855f08ca260a408c55f06f221149c589851022262a9c7c2a5241a184c16c8daf05a14e360f38a20a717157c4bd48458abe260a408d29b0ed21d5c9be41df8c3201fc97e920d08e221140ef93690065119631c8465102148460b2921108e94e2626185fd1fed4e1e151860b0cb54e160f38a10a70702ec0e05381821a22829bfc27505d145f6307864687ff45f41ff53718eb24b023edc5fd0c3d0ffe9bf87db07fe25f49bf87db07fe261c1ff937f0fb64e049b88988a7031f6c4bd8983131617ec9c087910c4210ec4bf53818eaa4df23edc47f0fb54b6619192d8a6f702fc056937aa537132c2b7853690831d5c26f446590822114232929aa6ff0ffc9bf936312f94a6e0b1929aa6ff0ffc10e837926c6261c9b1898323c61da43ab897b26fb1ecc749537b852a27ca420c02d005e21028a9c047011d0ffe1ff915326e3) (q (ReplayFast.packedGroup 6 0x120c37780230be217ac15582a50836045492182df10462b9c9a88f8310de2c441be8b0890df058c23c40239586008c377904708be47b45fe85e910de490a8f6d41123da3ea624184b9097e3ea41f084a0a08f411c56151ed82d60baa1eec5ab07b9411e2418561228d40ce9ed8ff29113222423c429f82c60a7a392c1630fd238f4255848302fa1c9481d402388be17dc241863b0dde411c01185f10bd60aac20d942f0c9208dc2db903305d9008e24185f70c764b2c9d2939105d60ba457993a11b5e008c2f4841b02d60b7c25f91832745008e17493a5090650bc3258649046e126c2db80232859411e241941f08bd40ce0b584be977f12dc25f849b24250c9e1939374960b0c541ae4af5898a14da377c45f08a62b0a22fc6ef15ea117c1528b0495eb1bbc57a845f88be1bbc57cc61b219d2116244884490ab06f424188550bca17ac57c863a95eb0a9457a4b05a72206f4241920d060e0a2c1498237003a0474048818090ab4a3c0de885505d20c1c2ef828b2806008c11b4af5a72206f4906830704da08dc9cc8aed803a04748e0492b87d229d242ad28f037a120ca1c82e9060e0a2c8c182371ea6008c82346ef956a1bbc152845f177e503a377c85508be2ad4a088ac5157217ec377485588be24ac5798855281d24ae5c2885508be13144958aec95e7185c42d4aa3a4324fba495cb0526ba2bcc551484587da40ca22fc483108a0a842f285eb055a0a9422f892b0c762b0c0de8af915ea47b458884c516120fac91b929d162e181c5565237866650da8f6c1bd090644960b193d295f30c1c2dc8648925721142f2848328391c9605580908b6b449491b445f8906451c2b08339054a0ab42f285b523da06f49e981ed02a6058c57c8307230624ac7a983eb090e117c3a08725218a10141998331021a24228f6cabf177e2ae455a83eb26f64dc41988ac698d30b6c31745b58906451c2b0943b0906451c2b082a50b6a4122617c4ab21852efe15685f10906058c8ff8479092a4ec257bc49723fd2bae08692c6954b1d549464845954a2bac57b9411108a31a46178c9d18f60fa4199848908061c8439e92e0908b2efc175815323da211458451ed9842307494d848908be1d043928f4512412efe640884518692bde5528af515d74f9c9c782eb02a6058c0f6833915f224ac1f58aeb13022c4c86287210e7a117c2448afe95d721145748add07d61224a19492b92562bac57b848907da117ca1a874095f32bb45df8af9150a079c76c8eef0c563bc257ccaf9177e47b29f3c2eb02a6058c9f38b07170a2c4c5c883eb0912117c3a08725218a0ccc572492b9256312a9f3c2eb02c62ae49f38b7d108a2dba9f3c2eb02a60fb49f384892812211422f87410e4a43141988b58a81321bc1f69408a7cf2e2c4228b7a9f53056c7d447338c0a1ccc3204c398c0a181c5a34b3d8e0a1c5a495cc39167a24ac24483ed27cd4f169e28b908f4f181424483ed0f4e1902a1ec0ad094150ee0de83070b724122a1cc15b05d550de1988bc8a86b13149fa8aa2a8132db45c28b1b16fa3fcc2629408a867117c3a08725218a0cc459393e712112efe1998bbea863391c3158e5ca85f16343244aa5a722120c55281bd060e0ba41368237003a499408e8180a53f126c3264aa5954a2afc55a884515652a96561885510de2c1c5528aed15f22b7c26282a30c1a0fa494f542da42612fa5dfc331177d433e0de90ce960b0fac582529b87d60fb461d519fa5360ba242ac483092e205442a919ea857121420d52d3a5a63fcaa01d2d10c92056ca014aaf96060fb455754298a6e4b4c2304e2389aa388aa10c48928411cce3998432a84f332c9255425898a508c5798ac4a8472adc1f6935d153950863c8873f25c34b8422f541f8bee50762b0863a8f4717ec3d1465d8cba1382a0dc25d01ae419aa0cc3e926b9505e1f69412955f4d745575415a6ce148aa09c2a30c0e1dbaa08c16305d5500e2c59402a81f2afc55c8a9d098a0fac9ae540d8dda19ca32ec7590cb94d269a493ee9feb3fd43114d0784b2341a9aec60126b9502e10e85630a7150269fa8740a80f0ad430e8ff59fea4a429f3c60d27cd501630885250c5d4f6e9ed924e9d2741bc74953e782564f9a2eec60d05461772a01c58d206e500690880c0a7ff0ccc1988bc6a7fb0d1428c53e7a7ce117a891d1230ea54fee1f693f98912117a9fbc37d130d43ce03f90f2a66b0cc494e45b58b6a0b6c99a53f5854618343b753f3a45204ec15682eaa7e3159c32090ab25214fbe2628538a7db1df42d953eb83f613d29f4d04907a2430a9f3c73108654f969698536a7c700c41fc53e1880e4c549605287890a058c94353df86fa0e728f6c3e926e121161be8333218a47b439381530ed6211417753dd8c1e490a9edc73d0ea54f668d48360a7af0ccc86293d5a62a139a3f7c3d707391d0e3f78742a7a705ec0be93d1808a04729e7c27725c54f361f4929ca5530fa495453cb8ac6121c8be53c981fa04ea9e3c56723e941c683886f4a78b122439e845ea7870074016811ca7630e3400f811d27614f062b386070c814efe1e4838ca77b0cb481753bb81564ad23b1c7970ec613d29dcc1d125e91bbe99688ce8ca319443778336a76f17ac32453b58316219a9d9c7110e4d4166222832d20b243129d8c17b02fe036404853af87d6) (ReplayFast.packedGroup 6 0x4be077812ea35b12048d654b7834652d60788138a6bf0f249af54b387924b9aa58c14f030a514270cc36d1c3152be24084a90346106c1f98138a95b115c0b454ab86360cf2364c6c9050152a630d8530a94f42c403252e9a5d218eaa52c21b00c9528e07183e4a943109c226549f806e019aa4ec0a9017a0f92a4dc3bf24a152668849497a41a0b82a4ac1a30279421e6b48d63210e359a833c07504b2419aa49c55d199552460eb82730419523e0cd817aa91b003400990e4a91709c487e9006a9130ef42be54878abe093aa42c0f10275520e13b82129cd31c8c7a246638cc639a23a4c3ab07b5124624881570d3e1d22a40c567154a4a42a3fc3d7065e16b43be84dea87f50fc8fa547d8ace205c57a83950b5951ee0cb83af238d51e67f38418a8ef27cc2c18550a8370ebc0cb941a8f331e6430e547585da0c1c0cc9408a8e7035c1d79066a88713143ac876b28861382a38c567060e09ec8fa546f809e3892758c25b1d6151b63aa872309ce0ad42035093833201ec0709092a8d714247ff538f807203ac0668157271e019a9ecceb706c24f6401882c704214be61dc92f8a8d30eb421392f8a8cf01f413980c0a8cb0ecc188834ca8c703ac0c28156a31b0dcc1cc918ca063062c818546181f236fa346c0390d19450e0ca9142a8bf153485f545d8b02154aa2dc0cf00d1516626992009d53058c9b24e4f9d52393aa2bc3790aa151560768846a8a71b9417c5451819a513e0d490b100cd51361b38fb8a897185c17054498b5e4926924861ea88f01446da5445854a47f2a21d3ef03c6087412754418abe0a3c2e5543f84f60c0aa1ed201045e262a900c55d240150ee28a8f82882f180c20b428584be0a127eac18f1fa946f60a091bca6a3156c9a8486f88fe21ba7cfc0c71f3d058623f816090fb11f443e543781e23d6a83bc26b20ed47260c491c8a13313c484c81caa37b061c965503586e200f40334787828a40d41b5901f0f0e004400191bca86b0a3414380c0a86701348158118a85f0c1c14692d089ab13541ac542d88aa34baa12d02b1c79508e3aa84e6945b120c08d48ed91da2ccc0318a2ca83f18542cd8648a83b013419d540f893a12eaa04c0e10d71500e11382eca7cf192413a919f05da03fc0b452178b16485a9edc27124c54eee324827120c54ec60df8306a74737c40a18e4ca743483411c83068b4702ac05685a2a73302ec05e85a2a72317a42f58102a71f1a7c33445138a2617ca9c5c1bd23814dee1f58406a6e306040be80f324714d76019815f27294d462bf8552960f2c1c7cc4fbd9ec63dcc31f8f769c4b01fc7124b079f7a18fc7e0416182c22c1a99fc0bf267d4d1613682710aa54cfe0568294a3af00b48eb4e25862e00ca6e1ce251b8605146d952e18af21bac37452cb81d204ba963c28f04a938960a1814b1c494a6e29a8224a51b0c8c1c543278be217bc1934c3f9e9a08647904b7d815250f20acc15902f6066c081488988fe0fdc0b0888908fe2df423a838d02c240620aad29b02aa30fa912c0ed1caa1fe281dc619207617ca766c03900cd1c1e29a87069cab39547668ec0a40b03f42f9503b854e40ea8f6c0492205411e05580ad0b4d395610d8e54a0770aa40194fa981da1fe27c1c277041d314e1348c528807174c20148558dde21527a7cf4f1caf08647924e559d9a3c3a71ec04d0239332e241914698db03d407b85f2987715748a34c398bf630e25bec47f08e52c4e079817c961702240be4b0787ee11d2579c27105392ba61f6846295bf332c9a24aaf82b60bb2554c55d0f712496044828d04a120564928815088e10e447c492596fa2d6c22088f690ab21545c446ef8dde10ec377844911f12056479843d16b90b7e8ff881507ea0e3214fc2df053e111c21e8be690ab2e5421e89048fd3111422589248e631cc4565844b11ad1cc621f844311a11bbe5ad843f16f9117e0ad84a085bf30ec496844117b10a7e48a84391275008e241845f0bee008c0de863b053e158442a82df054a483497e93911b5e056c1839205230617e430c8f53090e1c9431087910f1e1d547f786ef14362b4c03188de8ddf13149c586ee8e4b288456c806311c90b7e39288550e6217ec310878f0e5a0b7c5838aa90bf61fa216fc5fb0c421e443aa8adf153e2b1c4688acd05be2b2a398cb13098a1cc2392c4830bee18ec0de83ef02c65044437817b05564cfc08a872526a11fa657f884511bd1cc65578b0a853f008c14f938f11c62b5c0318a1e853f008c241845f0bee18ec2b08855037a0a7c25f83e3256a058c7d4429f90aa114c3f485f10e62114c9f984830bee18ec71e829f10de12a420a936716022b9c4718ad7065e2ba40958aac95d3395c1b58e548fd35044398cb1116122c5c5808ae7155a238c16fc60d07da0df424488450e621172011c45f0906008c16f85f1054a1fa420d8419022a0cf418b886f15e51fa616f82a50046117c2fb84830c762bcc0b187e91c7a12ac9dd903a90b72c84480812b17210b7e0118ae928222bcc55f86230f221d9c3aa84c505be4894377861910b52bce6368acd16ca1314a114ae980462bcca088ae918db188c3c88755157e2b7e26292bb15be2b7455083ed26b92ba631e941100462b34a128abe95c7131495d48238bf617fc63646ef95a24aec57142df95d24aec56c402388be))))) (q (q (q (ReplayFast.packedGroup 6 0x49f4383815905220a2414785a91a120f6c1cd85f51a1d0f6e06885f50bee49ec043867d05ca48e4660871f02860f6c66a83a922390d066518cb50472157caa083409967031493d434199ae32d411c8ca30bea157c2d4953d0a5a171c2de84e926a232b46598d191aae0d9c13283411a8d335e6518cd71966171c65b4cd7851e05643838cb519c6031466b927a99c717d42fb82e524723304696814d096a34ba66bcca3051e335c655c5f505ca32aa66bcca3196a08e482b85f5051e335c6718ce70732343e1728d2699cf17d41728d2a99c717d49b98ce185ca34b266bc2390bc2157c2a985bd0b7e3552652c045023d1e8e1ca87490a6a1c5c38283808e0f0a241478707019a031467190b919491c1e2fa855f19ae1c1c3d1953d0b7a14b4670824519e633dc87f951299c317dc656833919e532b62f082392a6a154c69f8d171a8a0dac1328d3b2a6614249b386731a0a34f485a81c925351e8e3838159051e328c3d18d0f19ce33846564d0f8472415c684c5f722d533be15c8f94996b0a3c3d147078e0e328e14782450f4717d49904707851e335c383803d02b218dc2fb855f0b5233bc6598ca706e208e43d1905700ce19c438f87a1196a34241e8874919620e2c22b846f194605f40c2938f1d2a32823a4c3950e9134262f08cb90aa60ec49df83db072a32c2677c1590bea0a3c2d48cef2a7a0dc41b3852d0b7a33dc6ab8d4709d208e468c935104ca0d069b383411aa133be2fa932119c31e543d1c5f7029648e466047078bea0b946724341861e0e6438341598bea0a3c1728ec519de00ec0ac80f119aa00b42ef85e50bee0a241a08145023633940b982d31a4a32ac10680c50106340c33b821705761adc731434182b203c40798ce11d8a33bc016828919aa177c2f282d31a4a08346818217038a3f420acc021004e00b431b85df0bca17d42f1829105120a3c1728d0f1a1233541a080c102b20b4c692820d113a0aec68143419a12343c14785f505ca3b14677834119ae34b406880e7005e006c01685f705120cfc3d18d329a13343c2fa828f05ca3b146778cc101f2344c0cd8d089a2717dca6892cf03ce2262684c021004e441c1d4828f0bea0b946708cd71a5a0344073863705223422687c28f0bea0b946608cd71a5a034407380270c6e0a4414481430296335467280f9223a066c67083a91a1307040bf823b1a2a41fc6924cd7851e17d4a9d4cd38b8e34ca668d43b0a1217223d1c3a90bea09ec2de852d19a21e8c33394c521c240d41b58d050a1234ea3d1c5f50a5a13a41d485df0d221bb43818cd319ae1e8c1e383cd0a1234248cd8d0f1a0a0e547088371177a12245e547a389d217842ef85a908ca0ae4096809d032a064c2bd87a319be0dac6a54cdf8bea2fe40f38a5499af13a46a28d131e2214246a74cd3a1021a4410b91b725ee34e2668c4e919be335c66990350a12199c6689081042e4bda660c5f505ca33021a0c5f5051e0d04a9dc5c72a750d06073802f00360d02aa1c0d106ea0f7c8748066868317d42fb82e51a5a3304068814d0d1a0d0469355418bee094c82b916aaa7f49e493a8252aa7b17d4147953b85ca34caa9cc2dd1a65415e018801f20ad54de87f84551a8143fe02490feaa6b17dc19c5533995a34ec9b38087072e34f2a98d08f26b654be008834caa5b3b8410b8f24aa5722b408689d8aa53078c3225527841e0b5aa92c4a3228d119e23394b2a533157c94c552387d210ec202517780f201f48bb53e586fa4f9422e552184c6422a8b9c55d22e5547e2f585ef0a313a7e74f81451c89547603e917980f645e2887c79d221e3f1aa8dc55f228d54661f6837d27ea1da429b453d8bfe14f49605517845e1914a53c25301b6023a0d8d4a70361545619992c0aa1b54346aa54fb86d60dc4a7d551386d633d2a88c5f50a61543e2fa85f708a953eea7d8d4caa1b0dac6a64cd986d63522669ccd319b2335c0688f1099b703440678d1e99a7336c2e38cd28403071410b8200aa1727ec0f38972a5670e9c95984e6aa131bcc39a511ba23607c2a00d435280124661978918aa0f4444a32550581ba540e1df83e4aa030ad49c454ff837a12e2a7ed06f09bd53ee6a1804f21fd53e60e281ff84b607faa7bc0d1206943fe2fb90fea9eb04344ef54f381ba12faa78c4c30bfa447a987c61905ad3fe6a14837d1ff2175c987542986fa50a2a77c55d09a6154a9f5c60b27d53da67928e5105763da2a76c19d033249b2a75c2e708da2182a74c0f31b7d539e0448254a88709eca2151ab8bee46aa191c32308d60e4a115c22b05dd3bd61b68ef4a29b00748a653ed8b1e4b929edc3d127b53c569f684e69dab06841754ecb9d96086410b8ed49d973b2c10d8f14a9cb033c12c80a2a9c7529410d86c8a67b17dc99e54e188f6120c0b45479890a51e2a6fc0472205448e1f584c50666137c1be9122a9bb4b0c222853ca9b7013420c54d98aba08bc17682e90bde03fc6df8556a6a3134c9a854d7890a107aa6ac57f2395534e03e82752811534631b817a90330eec40c54cf818a01a2a66c59d0b420f4432554cb87820d7aa64c4b701c212e2a63c4530c59492692485b2954f079c55352a3a5460302a52c03b2949531601d8066a987086471f54c1829e051472654bf8426083c163905ca97b00b408b54bb80560cf2a5cc0370105) (ReplayFast.packedGroup 6 0xae410d8d4b1afa01d41328d691aba552487181db1aea358484c80d1033248cc84540af9af6060c05d84e90a0614242838d7d1ae20eecaa28d5d033e066c6b68d5f1ac209ac03980cd1e221a046b790a3015e0834a4881c3043e359a057c0b5015e32841058d4b059604d469e8d62aa8b35ec2818d7d0a1235c41dd954b2a8a35e40ce9546aa9735ec05480bb041a073c6b1821b1ad235acaa4829d0a4a0b72aa4cd6b043635a417f954783b63582aa2cd71085a35f42748183057204c434c86fd27b20d54030800d0022422caa0c26b1ad94d6e05d8fe9041d0d461a88d6ea68f358c10d916d9af645b46b4405d80ba3f566bb9247029e066c6b0405d9faa01746b04fd5817605146ae8d6b1faa337c6b24fd5817a048c6bd81451aba35ac31580cd030635b4135819f1abe01cc051874d0d0e1d3c0d18d790c7e3f54a4485331af2357c0c180bd08aa3904249845b071e35ca991c481083d3f5627484f106be35c202ec1231af602ec0cd8199033a35746af8d791ada01746b58d6526b63f5406780d11ad24d1c6ba4fd584d618fc0398183017a1a243cf86eb085a15ec6b884e906bd337e162932282470eec1db8cdf1ae101760a28d611ada06746bc863f1ad6048c92385631faa017c326805d14ad4f6621683529fab35b4135819d1af218fc1de81991abe01cc0c180bb01461a2437286eb26b615ec274821324f20ae47ea8d66a6b702ec2d4900f1ad216ac25a8d74a04b0ae4a488d6704ca01d405d820d039e358c10990251af60eec2848d7083b735ec0668d6d030602ec650935b05723d1c10694910426358c00e803103b607646b384e90a12141c28185f31ae235f41dd8e131e2219ac6b794c506da35dc205833aa6b735ec0668d6d017a3284a9d8d63043635a46b5916d1afa4d6c6b8850927b145b605e80a9017616f428191850b4249e48b6535b830609ac1dd935b085a35e40d08d5f246601cc845535ba6b6424403a953d801a359c1aa84e924f154ee6bd80cd0176073c975926f1ae213a42818d7d07763c449188d6eaa6752946b15521a92201d46b3551384720a62a68c2b9041952ce0688682a85b09741358d691afa038c1e29104a6e70f246bc5323841a00b409d532184de49d41098d4b1ac54b7606f911ca4f70eac1878380a4c70024096414789d2498c6ba82731ace01d41378d6904ee35f412b80bf015649c43a8874f0d52051c2bd85a907c9051e31f8d79095a12a46b08d77028e06ba931c2731ace01d41378d6904ee35f412b80bf0176035c1d885ab0d121a04375869f0aee15ec29a863d0c7e35cc6bc84a108ae11bc6af923302ad48ee0c982bb245e1bdc85786b7001e0812917c00900164c8a902c25704de35946b681c9057646e6102869525b9466e2d591b898a70edc629516b849a086c506510ba0ae06ba877c6870dce0ae48e650e1831235b285cc0fb240942661d583ad1ae620746b85057828a349a805c42d1a4d3fa62818d7a9fa30ebc8054ea786d60db46ba84a91aed38860c4825d0ea1384e03a82630ded36961d683ab076235c46b98d7d1b33338c40e4d5784b609846b4910b1acd35468d48ffa9a9f0c747fd4d4b842e35ac1628d649a7b439c9174d3980a63284a5280651ac600d40e7803d0066439c6b74d35832634c66b58d2f858a3572696c0f902710a166b4821b050934ae920836b043600ec68c4d2983b2075c1744d27827e3572692c2ff1ad534660688068846f09d41e5854d1d360e341c7803108d23acc11b470381ae1c0c38a83bb06d60f7a68bc265044a48ec2bb432384da0a7414a822f002a0f241914d158316344e2548d789a1f035c13482191a130dac40c4cf39af616ec1f246c784b61b1a673c197031e35e42378d5e99cb40546b84ce38a0235ea66fd0151ae51aee6ae92470d753366650863a8ee30eb466f8771213e0d3c1868cd91add337e12f85ab01ae0eb42bb853319be0d3c670d09f0e320f7a66fc30b277d3366a59846f1abe063c6b64cd7a4f2359a02bc3bb09e2072403a826921320d3c37a86fb213e41b47ca82b900ae335437b4057819a015c6b08d9901ce04da66ac1830279091612291ec99a702240c04cd186ce0dac7da4cc19d4e05247104cb59fd22d3a656c149029a053c6d24ca799ee33cc1cd8ca692fb226c086897c9947493470147498e92384c1cc8d748e930e6c1ca8d728e0f0344877874887b70f3ca1d851500620d820acc5f5051e0b940ac434180ea5482148c49b233505661a0823b00f20a440ac85f705120a3c3838ca3198234547ad8cd50b5232b46698143007618dc69680d107b634bc25b954324c60eb402a8d28995b050c01d85a907520f8469680d12a860f6c6974cab99b2354a1edc4ab1a620ebc655866707b532ae698819500ea1d441318d24994705cc652470786820a440ac86370bee0a2414793d119ca33040a58d132a1e12fc25c93a922410f6e2fb90350672349a1a0c28f19560d043ca83db01a20f541a0855f0522078c129803b0bea17dc14782e51956020c33b909f0cd601a410b8d331a0616f4a9f81d719a234d42748d290762337c1a9844328590f6e2fa828f05ca334c69643418bea0a3ca9e85c719c217d42fb828f06ea0b94a1642918bea157c6518cb506820f54148953d06e216f4656852c8523328c1478cab0682328c65a823920ae)) (q (ReplayFast.packedGroup 6 0xaec0e480af1ad2064c03a8513005e1a9436086e30dee089417e85330c7a15cc6be827119c6169a057c5171aba064c289802f015e359415d835b0d4a1b8c17b435b87520f341e792711af2314c6be40af815e357c08080ff0a2e35740c9802d1942143c1ad80bf07520f341e7821524e235e46be82b918a71b9c96f435b994202bc6af80ff0202143c1ad46a58d6e44ec63340af8a2e35740c980e7005e1a940ab845724ea498c6b281c918a635cc813853320ea02bc8dc4c5381ce145c6ae81930d4a055c93a92631aca00bc1b084e918a6338c6be5275879a0f1c6bc845b1ae5498e1ad85091af5493685782b9042146e66be83b7200a35ca352c5171aba064c03a85130d46028c1d49166843f1a9436181c9043d46de10c8d68a2db0f246b94fe98042009c02e80c301a203041e28d748a2f03e407d82ea8a1f143c28b85f28a2755046be8e631fd2398c12b802d041d143628685129aaf09a46be805d078a355a87ac05d0271431e09c8d5c95e300c41ae44d783163f42153c2a715e2135a850c269085a13c48dc509987620eec1db8d751ae235cc03f878899af18f46b081870572030c0528d6904ee01740a280e51ada50b417d8d7b0dc6140c335926f2a6500460c980d1028a426484e86670cd61bcc348812d0012004483b8d7d07b635c41d687771c2613a466b509d81a2328481a8d6f21ce019c1b58d711af614241ae5099832603440008007000600ec0968d630d321a4c93a86fd09d21ddc6b885151afa41de1d8826b0ded40966b380750cce1d447eacd6b1f4735b40c98d5d19aa0b0c17446bb84da1aea7afc21928b51ae613886b89d5f03340a7806699df33bc6a5c1971ad933be1b580d10776099403a80a30ea21a2480f86670dfa352c67784f11aca49d47978d63057200ec03493211aba10b4a97914299df01d413283bb1a960344343906d0d121bf41b5805d0cb24f646ae93211aca33bc09e4d4b81a21a2437e836b00ba13a432c93d91aba04e409e8d4b1d8a358a33fc3632141088e1378299079219fc6b990f90dea428c7578d6704ca14d41114eaf879235cc87c86fd0ce20dac06882392922358c01d80691ada352c1358d5d0326197a674cd6703861af6132929a8cff13a433f8d6504de3cbc14e852905b235aa33fc4e9075a034402e84f11afa0f4413885a1200e14cc31e8d6d05e244240608d6700f6072483a8d5e85e3099c0288d5d03260aec6b58f5f1ac2051417d86e30dca1a4c93180a2859749e46b24131a0da319a02ec05d026235d435e8d71017a0dc417840af9bfa35ea02ec1311aea01741d58d730d7a339202ecce91ac204c46ba80d1015e359402e8073000200246af819f1aba35b40a28eaf236d01766bd80af1aca1e7c02e41838e3e0f6202ec0bd0d7a35c402e8d7d0a023ffc6b781311aea034416580af1aca060c37b867f0cd6086481a8d691ad63f542de909c80bb04c46ba80d10d7a35c40578d650306017413486f70cd640d40338d6f006a445a674c1311aea034416580af1aca060c0cd81991aba357c9198d6d00e6099c15d867f211608646b5805d1ad235ec7af8d7c859713a435e8d71026235d40c180bd1f460d8440e83151ae635bc03b924d059643d42d48ce89f4702bc731cd650f3f099c6b642cb9faa04c46ba80af1aca060c01e90350596199c0fd86910ea201cc0048d5f025a067c6ae46bd815e359435e8d5d1ada099c0c1819f1abe01cc0988d750336358406a81a31af20dac7e885a90f3e33a66b58dfb1af5337e1b191708f3f04c435e8d5d0336068c25e46bd826235d41d680af1aca060c35e8d6101aa1e7c2168d79034235b46af923304ce0aec039814521151e7e0988d750d7a35841d680d50f0d1af60988d75075a02bc6b28199033a357c6bc8d6d01a210b43cf41db8772076c6b84131826235b20edc3bd076a35f42ba8d72826335ec0578d650306099c0988d5d033e068c0cd8d5f1af2358403980cd03b641ec0c1926b0ea235cc1de83b91afa35c42bac31d1bf9076e6bd805d1afa16eca4e413182623f540a284b51ac104c60578d650576099c6bd8183017632842ba90c703b604c46af8d61034203343cd8d79232e35a42128d631f4633a46bb4575815e359415d82671af6060c05e80bb0d2e407c373906d0d7a085c10c8d631ad235ac7d185c7201e08e46b08d6705f6033403a81c918ce18f42ba84e9200e35f235ec0af1aca0aec6bd8183017614847319069019e358c6b38d690d7708e47d142f1a3aa35ba165cfd5015e35940c1908500e6357c0cf86bb1ad9082e06794a483b7066c0cc8d5d2106357a057c0af0176337c6b541358a12083a057c1351afa357402e80af03b504d69ad8135015e35720edcd611ada06746bc81991abe02ec09a820d26b60ae46be90830d2e1b9c83b41359ac206640ec81d705e102be05780cd028a04d46be935b039e358c01d80650cde1b2c6b686bd22d904d60a28123026a00eca9d8d62826b05140579025019a060c09a8065001249da09ac05d015e060c0669541210902be05781351aba02ec02e8d7d1ad64d1c1628f46826b02ec09a82b9015e01740a280631afa35849a38199033a073c93792331af250ec2748d71228610b41dc86990dfa0d4a09ac0bb041a073c057805d268e35f2057c183017635ec057926f24f2084c6b193471ace) (q (ReplayFast.packedGroup 6 0x39c04b80d1019e35d46b48c5304e209b40998d7d1ace1a5c2788130828f004c0808d650a2e357428980e704ea35b46b381930576444a02cc4f1247635b2009c00d1af202bc6b885171aba109c6bb913b015e35c428b8d5d084e35dc0068d790026061c2558d60802735b40578d710a2e35740808d650a26039c15d80131afa059c37b8681211619ac35b814706920d2c1ad81011aca039c0fc80590ca9051e28b8d5d0a26039c84586f70d6e427c0808d65015e08046b84013828e04046b2800d1af2040c6af80af1ae2144c01084f103ea1bdc846909f0d6e08641028d69002644841a7836b1ae907d60578d71020235942788563001a35e40818d5f005e0084013805d00ea01dc0ae8d671ae60f24237839301822df42a7930a828f04046b2800d1af2040c6af80af1ae200bc02e80bf028e01d403b8d671ae609d423783931afa12842a784f1261605720a3c1471ad204046b285130dee1adc0fa8d7d04ea359c10c906883eb02bc6b8851309e208641014147820235940578d710a2609c41368d7d1ace13c403a81f518cd040617d85171aba04041378d69019e35b40c9814685f700346bc810104e6359c13b8d7d00ea144c1378d69019e145c6ae8d6d03261a2438483850ea21aa434386e7017e039c016805d0ae635849268193094218f40d7812b05f50e160818d5f015e35c422b846f070a35ca2b9c5171aba00346bc80af1ae215cc21384ab1aed15ce080826f1ad2033c28b8d5d1ada064c1398d6700ea144c073802d249904060818d5f020200bc00d8021004e00b4650820d041e40ec27e8d7a87ef0f2417ec46f07150736010802700ba030c06880c1078635d2006c2fd1aca00b46b683f7001a033c6b4826f039a13a4107400d9ada15cc0578d7101ce145c6ae83f722861a6437e869305fa35940ca842d0206357c07f8513005a42bc709800d1ace0d5413984e902ce08546be82d30c2e18fc43a4573815e35c407385171aba0fdc8a186990dfa1a4c17e8d65032a10b42898573215e384ca9e45738206357c0808ca1019e35a413794bf09d207321fbc2fd1aca15cc6b480cf0572145c6ae8195005a08440a3820c85fb145c6ae90270d3e35a40578d7107ee35f427882fd0a2e35740ca842d0a26039c0e6922f215d0bf60578d710a2e3574073826d1ace35b415d82fd22850fde34f8d690a2e35740ca80af1ae210b428980e704e23fa41fb81678206357c0178166843f13c410c821e8d3f033c28b8d5d032a02bc6b8842d0206357c289802f0432087c2788d7d0d3e059e03a80771ace35cc1e5854d02ce0e4a34fc5171aba144c0ca80af1ae210b407383f7a04e42ba10fd1df291a0d52081cd6d07ee35a40818d650a2e357415d821e87ef0fdc6be81031aca145c6ae818d00e602bc6b8851301ce0084013805d04e23fa434f80c101be038c6b08d75028a0eb4813908a8d3f0fdc6be85171aba063403980af1ae2144c1d483cb07a20f143448d731af235d437e8311085a0dac1a6421f843e033c0818d651f8e02bc6b885171aba0084013805d07520eb406092410f36358210fc0cf07ee35f40818d650a2e35740c680af1ae2039c017805d017e09d46b68d67043e1a7c0ab83b90766115c6bc8d730726165c25043f78206359428b8d5d07ee35a4067907487ef443c0578d710206359427885171aba09b46b38d6d0392481415d90a1084e0fdc6bc8d77227703442548d74a21f02bc6b881031aca13c428b8d5d01ce0084013805d2276030c06880c11aea0f0c1df8d79221e35ca89dc5171aba040c6b29075a04e0fda810d0f91ae50fde0578d710776145c6ae818d0a2601cc34486fd0d0e41b40818d6509e2039c8458201a11a08140098063069d07360578d710a2e35740738021004e017406180d1018235d41e183bf1af240846b94103805a080408180cf039a35a2081c1530402040c34f8d6c820702bc6b885171aba0084013802d00ba0ea41dd83b9075a35f46bc8d7504ee502488a821501820aa408183f719ae2df2100c51702a64e440168d7b040203440678d751ad241f413790e305520b4c17f80cd1ac108062748d6d1af6140c6be84fd040202bc6b883bb1f8f145c6ae8073031a144c8e3469f8a2e3574039818d01ce144c340869f22f508060578d711afa0eec28b8d5d031a01cc28980e7005e00b402e82b90ae635a4067820d29221a0434380bf1ace1a7c3a7815708ae49141c98d730a6a3f1c2be91b11af102be28b8d5d040202bc6b29027857635b2057c201057200b483e94911ad2359c06780af1ad9314e28b8d5d004e01740718d6d220a0aec6b24201805e0d748b383cd1af2145c6ae83a9032a0f046ba80d101ce144c1e38d7300ee42bc2128d7721161a1c83684e9028a35ac6b08d7b0a1218ac6b2845518ce080c10084b107e6359c10c8d63083e396c6b446a5a8d635ea1adc35b00d11a5610c8f5f06b700140fe42fd8d2a319a057c0750a2e357428980e7004e00b402e8193015e35a417e8d6504de0d6c88280df1ac205142b9908b213235f428a820e8ae709bc01694d086b702bc6b482fd1aca09bc28b8d5d032601d4289802d07520f341e383cf01461a1c6bc8d731afa1b943a7853525be18fc15c857d09d2085217ec5171aba064c03a851305760bf41d483cd079e028c6bc8d7d0dca4b7a17ec5171aba) (ReplayFast.packedGroup 6 0xb346b28d251ac203341c28d75040235f41e883cb068235e46b9909f00ee49a46b6420184d20d4410b8d631ad608e46b38fa319de197c10043859a4a358406683a9017e02e4059800d00ba44541df8d571af235cc0c580770dee427c3ce90c686a30344684434182060f2c8108d74859b004431c82cd05fb52448308252859b003402e94e125f9088e0a38d608023073405f8d7b230a0a646be85c71aea0dac06885a9267e0ea4006805d044635940f68d631ad60bfc6b08d6d00220624a4890571ace53143358e1284470dac1d482691ad60bfc6b08d6d0312197c6b983c91af21e8431f871d0e9e15ea080c0bf1af632840808773017e35ec66c85c3047a091c6b38d63042e35946b5900f1ac235b40148d2920f9072e68b8d790a6a45b2080c1cd1ae235ec65081011aea072c8c283cb1ae643e437e8671052a00ec8c08d6283970ea46b881cd020235d4068836b0ca64cdc6508d7d039635941118d73079235e467792e91acd088e1d48d71039a04046ba836b01a24cdc3298d7d039635946bd8ca106f20f4c9928222820307341d480bf017202cc6bd805d0206171c88a83bf1afa0a646bc8d730b8e04046b282fd1ac61aec6b385350ee9040618882cd06aa1bd437c90a30dca040483e949119d104066a5954102010b36006805d05990bf697b81c50d6a428c29886bd228e08f46b3429586d634620e6c2fd1aca35ec1a0834b1afa13c46b883511af60d041a58d7d05fa35942788d7109d220746b983b700ee0154134800d00ba328406881cd04da44243d78295053a0f3411c85a91af2358c31d8217038a00ec1b08d77070a1bdc84286b703fa1bfc15c8393a0ae35821c2c18b096235821b0c375231234620e6c0d11af60d041a58d7d05fa35942788d7109d220746b98d67039a0d6e1db8371061e455c3d1434b8b7a2bca1a0c2fd1aca13a46bd834b0b7a171c1458d7d1aea09a42788d7101a2017484c8341103a0f346b98d7900ee35b431f819728a6028a1a8cfb71ae90d2e274852b1af50d0602a80c100560d8217ec4e91e5e0bee93c920c859b35ac2168d2f20150b2e82e820e840734c48054201a6e635ca0fcc3ad06c644d20facd711aca096c06883a9001a01746878d7d07960f446b98d7900ee0c441b58d4b0d0e1d4437b906d0cce427c1a6900b05720d6a0ebcd7d07a235e40e180d10752075c6b38d4b1a0d076e09a8d7a839b2c146b7413595e204d2014cd6b039a35a4137826300ea06bc87080cd0572014c02e82c5002235746ba802921220d04919807b22421e244bf402981c609bc02e83a9213244140148d7c839b098c10e8075035e438406682b900a6003413d81cd043635ec6b190ef039e0ea40fa820100ce076c6b7804f03f108061d48053001a00d401e8d6f03f33894a358d73076635c20fac6670dbe47320edc36703b635c46bc850922c107366b48d6d22f206bc87082b9019e003415291cd0dc61b9c33590971a720b346ae41af828a34c20b3cf2f01be35840718d75028f35ac008c2b9058a0b1c1608d5d002235b2098c3bb1aee097c067836d0262359c03a81371aca086440c41379aee0db475a8d6d058a35749238427032654c2098c25f019e04c493c82191ac904c61b688190595040e6bd85bb1ad6040c6fd8d76820735ec09b81031ad20f142dd8d6b0262059c6b2821904b63584067814f028e1b2403641678156140c10985a5058a335c6ae4137878a33ca099c189035d04c61e2805d01c204c410c8d6504ee140c9664131896a35dc07080cf0b760f1409981671ace199c85a81371aca09dc0984167878a003402e8437028e01b409c9246828f0dcc1b68d6f1ae214047ff4137801a420483482b9026e409c6ae413381c216ec1e2805d00fa09d4a69911d00aa03b46ae8d71096a35dc923842700da4444a328d731d361534274949b06a104c602e80530a06519c93785a11ace358c299922a824f0c546fe41039af616ec1e294a282030ae486e8d6c8137003487a4059831649aa013c0e30d71004e6b081450026009c6b485bf1ada026c05080531aca02dc0538ca10576465c6b18299048e4002009c02900ba004c1389114805300340148019005601fc6b98d7b076635c428092ee804f051404d809f001a01740298d650f02086407682b900da19b4357910a802735846b48027028a026c04f83a900ba03040098d6500b20ae466b84a923ce43040d78d770b4a000c35685150a0619ac6b88e191d5d02be1608d6a80b3009c0a2809b01423d1ca718d62804f09dc6b280138f3635b2006c02f015e35c40818d5f001a0ea41dc83b303ea35e2006c1031abe145c6ae851301ce0084013805d001a35e4009813100b235f40b383d1018204046ba9241224235846b481451b09040608081331ac104060a3813100b235f40b3800d1af2073400981011aca02bc6b885171aba144c010802727b60dac6b4914b03f21bec37e906d0ce21a54093806c83f302bc6b8836b00b235f40068d7900260f440818d5f005e51940fac2fd1ae5051e02c8d7d020235940068d790042009c0998d6127b646da099c131001a35e40e68013015e35c428b87871ab90166098800d1af2004c28b8d5d020235940e68513015e01646b84131802604046b280af1ae2145c6ae85130262051c02c8d7c826302fc00981011aca02bc6b885171aba)))) (q (q (ReplayFast.packedGroup 6 0x3462081c123020635cc03b8135026235b209ac0571ae213a4a654131820200440148d6504b60864067800d00ba0bf484641239ada065c0c48d79095a3582081c05719c904060918d7d00ae35c4671925a80af003402e8057013e040202bc0291aca015c6ba81030022086412d8131019e3a641b68d77001a017468a8d61027235740ca84ad1af104c6006805d020304e4080410389e2040a080c0571aea0404081c1031af9040600880291aca357402b8d7504b6086406788190776087c1b6842d1a2635da02bc345002200a46b2825b0432033c02e8d0f03ea0dac1d68d7d00ae359c03e8275018201446ae82010f6200163a886f70d06452c33386b7000a01b409581fc80af35b40148d65039201d41d6801104b60864067800d00ba015c37b86b705fa07f202bc00d00ba064c86340298022033c02b825704ee09cc6be8d671ada01d40148d75076216ac0988d7106d604046b181cf0e0604d4274857b0aee18fc29a8d791ae648c43b8867f1add04d600880cf00ae095c13b8d7d04e6359c0148d75026235c41b581011ac635ec1d880751ad604dc315852c826300a46ba805704e6359c13b8d7d017e00440678d7b28d614246b7881d06b635ca080c03b0436071c87d8068805335ec014910d1ae100a602b82731ace01d46b682771afa095c00880cf077600a40808d7329360c5c7fe8533067a339c02786871ac61b0c915410180ae09cc6b382771afa14d40148011019e09ec08080af210d040610d8d63015f073c91840299ade0d9c057805704e6004413d80291d6a45ac6b140299ade0d9c01e80af00ae09dc6be83bb04e6359c03a8d6d04ae00440148d610202086c6b18d6b096a04c2080c0cf1a6a1a0a057c05704ee35f41dd82731ace01d46b68257017e004406784e909fa08240808d73026a35bc01e830d06ce02bc8e7413587ca4d44a4d41019afa359c03a827b06f214d41888559015e29441b38d6f2462093450d40af89d20eec067800d00ba086c6b192311ade0d9c1a7909f02721bdc0c98d5c80af014c00880cf00ba015c6ba90951ae601dc0808d71015e0ecc188821b0206358c6b58d7d24de3d1c162825f09d235b46ae81930dee427c1a7879d1d4e35e2080c0571aea014c02e83c1018200ac6bd8509234102be02b8d7500a601740578d790786030475387fa815f015c6ba8011015e0db40818d771afa352c12f8311076601dc067800d00ba1bdc84f81010f3a080c1aa410184be033c8ed8667001a0174274926f1ac6529425a8d61035e415a057c3b300ee015c6ba8011019e040c6be825f1a96196434184e9007649bc6b140579af6004402e8ca100ae35c41d680af09d2140c28384fd1afa097c2d58101026a086c6b18d6b0e063d1c162857b0aee35b41608d5d0a6618fc2f981931af2197c6b983c908d643ca09ac0cf052a001c3bb86fb0d960a0a080c5ab075a0dac0679188815f015c6b8801104f601749378d630076086c14a866f0d960a1410781d72599015e2848134802335a46bd801100ae3594137850903b5015e02b8d751ad2004402a805d020202bc1d883ab1afa35cc138807f018102be6b481cd015e359c13080571aea03440e280750dee1adc63382b9001a01740e5c2f11ad907160578fd4820302bc6b381c904c2015c6ba80d11ad200441d483cd078e0f3c6bc8d731afa352c03a86870d861af2057c1c51ad6085c6b180571aea03446b4801100aa01748848101015e396c1e683c7079e16a417f8d6f1af235cc6be8d611ada0dc403b826903123f420e2c0571aea03446b4801100aa073402e82cd2212072c1d483cd078e0f3c6b18d791ae635f40e2807704d2352c87242cd9ad6015c6ba80d11ad2004402a81cd1af601746b3807504c23f4c35b906d06460b3406083a9079a1a1c6a58d78859b359c03f8805059a35ca191cd6700ea03441388d7d1ada3e8c83b42cd89f614042ac8d7d0a6a201a0e5c0571aea35a4008805500ba44240808e5b078e16a46b78d73007a0dc438340579ad235ec7db80119af600448e880111ae2073402e8d7500ae35cc0e58d6700fa44248828d6500a23574100879f0cbd08060c98d6c839735c40e68d7500ae35cc87c86fb20da072c6b2826118ce080432f82b919aa35720e5c21d00220174029826f241a4a8a02bcd711aea0eb406880111af6003402e807f220a359402b81cb059a359c1a58d6b1afa35b47d18e130d6e3e5417ec2b905e30aec69342cd80ba1f2488441cb8022017403f91051aca35c41d680d1039a35ec0e58d7d04e203040288d5d0402359ca2f863d05e235b2100c3ad01a208746b58d6d1f460aec70986b718cd072e1d6836b01a20734006805d04d20d4410b8d631ad60bfc6b08d6d031204046b390251c26427c35b834f1f2a001c15c905700cd0406136951280af004402e807f220a35946ba8d711af616f46be826906a2085c6b18057051e377c81b40579af616f46be8d750b86328431d826906a2085c6b180af1ace33bc6bc83ad06d603440e684671ade0c3478880570946491a057c26d262500466b881cd1af6328405f83a9020218e400882010696438c14e8d7d1aea16a40e58d65068e54fc17e8507059a35cc1e48d7919de359c19180af0be50b361b580d119c243e20e5c3a904d20d4410b8d630472359c67781c90395080600883a9039a) (ReplayFast.packedGroup 6 0x1ec606e91d28f5f07443ea47ad803622223d1c60510890a7e32c829e8f3f0c5418f841e8a7715442ab83cf0a751e6e0f681f103a24a523c4c0d91f991e1e06381aa8f03045c08d804d10f904be0c6812e8ee7012418b833c8ee3065c31f9292844308841b68cd08e3b4cac7bc47098902114c25b425b8bce17bc12d4707822a044c7114703a3ba188a37dc55f235519463068349098607ec27b44cf8986133c32846f58b0e4b92373d2bd05c11b8e2af828f0a424b1a36fc2d924351b36229841a8d8f114c09c80f101fa2ff235fc13d0d77360497e46b9890640fa35bc04d0d6b071419e46a7890653fa352c445214d1a8e26193ea8d3f1a7c64b856f19351a7e2b3856919291a5e64c8c9f0aca327234acead028a394a346cc3d089224f2344c567154a4b0233fc5570aa209d42d246598cb210fc3f446598cb2110c2248bcc8cb3242c21d890c8ca701d435f41e183c228322e8c12b057d07860f086590daa1ca43698759020a2b3c0f38f3f240e175c56886110c5a10dc20294c71591078632c86cd0db21b4c3ac8653153e0a8c409880f159e079c79f929109ce13042e88ad3065225e456383331592045424288d1159652140958e2d057e18ac0fb841928f217c411a81e08cb3194c54f82a3020a0adc0f38ace867f013420a833e8ca72ac4098c2d9054a04c497e457b9d22051471d457388a618ca2acc37d25a614da1adc35b0c9514860f681f10abe435a28bc51122bd144e9ff8bd7065e304226fd31f071511c62dc863a88d7052c9c744618a06520a1e9c61509361664323435b860a0c0c9ed864886ab0d541ad8a5c867f4c7c19f4393a3520d621c2c0ab27050d6e52c8355065a293a1aace6514b1024e06c809286a34f0485592c08697159c9f743478b024b921a0c3b908460d34a84844c8647185432542fd877e0e2a178c373206242c475742d381d61a32166c3b524790b1e0be804502f50aee0798168853701149bb428581e60a0e0cc816884b746a41ae422382c64c64933817c843f087c10d82171d1d087e74182191d0108362af92b4841315741178252840b1d5436792c509c1080e79d82171e1508062c0864883fb4bf490680f924f20b5a0fac2a505a5076e2bf945883b3157c14785ce83af16148b741cd8666137a0e5cdaf261d0716017801f022d06be08689dc82cf01fc1e49260828f392c0a18dee826f4e8c0a4814d1b5504d614783028263184c096cd8105a5040e2af83e482030df43d684608143156ca55855081375304660405d87da508202bc43b26d500a62ae94ef049e158c95740138aba08bc2ab4011875e065c3a8400f823636ea003c3af01960e5c22d81570d4e1a8c384867906fe001c042400d84e216fc14d400b81aa464a004c0491c4900162ce85a50796155a001c0031cc600146b0800301420044052805d1ada0974a168d691aea051c00540058006004406f8d6904ba35b2001c011000600146d29240800b000c006801101ca00146b9800919c9001604d8d5d076e0ed4002400d800600246b880110156017407190991aea35f41d58d991ae5002604d8d5d00220eb41dd83b91aea4904002cd7d002635e2001c09b1aba004406180ad1ada064c0048d6901c6037c6ba8d61028a00146b282bb232e000c6b14005801235a40028d6d001741846b1803b0022059c04d8d5d01be35840a280e31aea064c061907d292235ec0ec8d670a0e384c335909c80130014004821b0432040c6b181cf1ac9002600880c3013635746b6819300121bdc35b87510cce0014056800b1ade00346b282bb0a42423434a810109d2016c14a8028801b0014006803b1ac6073c00880ab04190036002809b1aba35b40c98011018600243a88667001635bc055800d00ba421482b8d611e8e003c6b1400b807a015a004c0051ada026c6ae80110156029c006807500ee00040058d671ae600246b181d128de35bc08180570cce42040968f471ac904b615d81fc820700440558219041a359202bc0110186003402e812300ca49041c94009800a026c6ae8d6d043600246b282bb0fed0026a9080059ada00140048d64801f00440568056801300240398d5f00ee35cc03a8d67002202b46508d7b24f235ac27e8619058217cc238928c80130ae404d8d5d0326004406180ab0ea21bdc333909f020200240078d691ade048c10d8d7b1ac64bac9378d7109d207e2080c011018635d492080e31ac247246b4400f813635740c9801101861d4433380ad014e02940068ca107aa00246b480e51ad60b04163800f1ac6015e69586a51ae1003e0e78d3c8013004406f8222800b0ae404d8d5d1ada064c00880c3015a001429091970432358c6b480e31aea000e00487510dee422c33386b70006003c81a8067040a35bc1b584e900533ffc6b840098022038c6ba809b1aba030c03a80091ace04b472d901f1ade19b481a40058572026c6ae8d6d0326004406180ad028a358492080df1ad208640148d6f23aa35c41b580050002002c8398f5e805300f409183710d06199c005908103f90046008809b04023572008c1031aea040400880291aca096c10c80cf001a017402b8d6f007a0dc409186830cce002c84081fd0572072a02bc0571ae20c5402b8d7106b2040c6ba810100ae35c400880291aca086406783cf078e35f46b985ab00ee1b1a091c03d06e2)) (q (ReplayFast.packedGroup 6 0x125e16f84971d021b747298e7305c13a069c98303060a0a4c14581b71bae4a7c0604e73816e185c97e92bd03fa12740b44e53a72606f4183828b1ca539966b98dd7253d125e14f84969cc7120c3538e43097e126c05583e490c311b40b482ad10c1396e22a8d58892f125c16f85311cb60ce422a8d5f1f7d396e9c981bd2436396c18340ed9032036c17482990bd603b272dc483037a115417086a7097e4b9424e80269ca71154721c6a7177e12746bb4497816e2fe45ef8beb0bfe4cb448840b7892e02da5dfc483177d0b7e16f8b5a9a5304ac72c4017802e34a23e6c0170f990d6e00b835a99ab005c66a453b802e14ea383c0170e0d145e00b851682cf005c0b34e23802e388a71fc0172071075e00b81d69c73005c84a4009802e0022013c017004d389e00b94009c4b005c81d4e1f802e526270cc01729a537ee00b93a69be7005ca1a4de3802e50226efc0172125375e00b92169b93005c9ed4dc7802e51d26e2c01726b90c9e00b83269b53005c9ba4da5802e4e526ccc0172211361600b91069afb005c8ec4d7b802e484a6bcc017224135de00b91149ae7005c81b40c1802e0302019c017006535c600b8fe68cc7120c2cf885100450b7e5b08663133a23cc5ac833316ba3d14393875926662d8c1e982df29262ac216fcb5916ca20c45af849705bd359e90685452091358e1998908977f005c5df466396ba2d8414f8b5916d2198c9b54d5f866626ca291d0150a45318e00b80bd293a318a0e6c5d703991e16157878490c74df490a485783ce46fa423c661288616ba421d2f10e8120ce1be91e490630ccc1be912327964792415c02d27c51ffe9be92ec8fa718543e947f981ba0f923facfc31f661f9622d8e728fc308bc4c580128fbb17dc0b192870fba4c423e2cea910dd14462f8886e886341242a282ec88572f6491b8bf8846f183c90541f3802e144208bc58f28b103b62cb8648816f192c2ef85e9064619349b0926d08f608dc23940a78a56386a02ac19902d60702029c0df227901460f9861c804342e409c4017a75220cc00b8021014e014408b8ccb00a61f142408431037a10ac25f405181da211c218805501da20cc05382d900a202dc3fc8d67105501466d480ed260a01446b987f88f8b03b43e28847087a210a3e2c0171066029c02a8021023a10c416c930500a2370c05b81bd0fca36cc43187f480a710c441980a700aa0b6401080170c5a18443e2811d0ffe014c418810d1af11f1605384310c5a17a499d888c80a710c441980a700aa0b64982805300a2008400b83fb087a04746e180b7037a3b2c3f287f51b6510c602a80ed1066029c16c8021002e114c31587c510865154415811d021a04aca234335a5124c7202ac0551066029c010801708a618c419a85e9037a045c5fe405581da01543e2433580a2026c9d440b9861a0cd205bc83300a204dc17f8dc2816b51cc2d640a79f52215c05a80a71066008400b82e1023a358c0de87e0816b12042fb80a700a60b849828d5f26b254b2053c431275235c405c80b5014e12842d887e0814f12042fb87e1106602e405b80a7037a4afc31d830702064a826b8d0db089220cc22a87e1037a01440108017023a370a6b3c12b1ae1218e0298863042e086c6eb486380a6371c10c8dc8905f09ec9244055a1b603b4423805500a2008400b811d1ac604dc08684ab1acd1ffe3ff88631aee20ba6bcc0531b52378a6bbc83300a601440108017025638fc6d48e1f037a045a6bac47b10a121e623e88789ae705340a482171b4d087e0a7821e9ae3014c02894c31c8535be10b8e389adb0eb41a64d6b88ae0e2a6b4c09700cd359e6d58ded085a37ca6b2c4151c79358e0288dbb2751358630886309abf014c9124d5d8c0251223b1c4c30ec5133e24084b6899b13342674b0b83722c2a6abc23505dd352e2ae921d244d0d6e9c9835a86570caca268fce8a3f17bc2f585f10a3e4f3ca8f45378a6e16b269ec397010d34e60f38ee09a6b18dc25b4d318aba472a3c5cd9d1d721e2c72e435387760d4a622cc8918e631149d78c249a5f0eac1cb83d921760212695c481084134a67f3841e9a4f19242504d25876216ac1ef4d19897e067425b4d17881e404a68ad20d28161922689c01307964802687c04703e1342613d952899e7480464e801299df0cbc3f74ce987c61732673c415023533960e482610449338e11791288f9b01f43e64ce180e6432a66fc425025d01661d580d500b244b266cc36b1d61138e26181e709c514de1ca8536835f06bc4584cd78762466a66ac64927b6192a032c039019a052c032469f80ea096437b46978d3e1a5a668c3330d0a0732660c4c32575328600c94ba993b0f2c1c54c9b84320d52629c079049930f6107927904de0932608c8b513c12f36017801f023d2d5e3568693025d2bce062928295e353240e084b895a703640e04ad1a9ea22ca552cdc50286389a52ccebb083d098e13382631e1925fe61c860d16ad1e1e0c2878683fb0aa40fe446b830a11aa178c03d05e124361dc93d8911301d4a7248758ab651da3d6c02d0f591b361ca927a8bc31204366425b8bc2096a422c3ad19bd206611d9396801b038c0064813818a527a407c28f290d201e01b94ce900b0f2ca2f47fb88464be23fbc55b28b91fa62af92c68fab11f48f9428582d60a123e4c55b29a9) (q (ReplayFast.packedGroup 6 0x6b26fdd3931bf53f4e0118aba880b10144c948f9889623e249bc44b087e24da7d0c32f181d3e767d083671f393f467da8f570b563f0248cc331123123e621f88f8962706f42418b1327153f362b193fc912322448f7888097fb04eca4283f317f93f1e09e819b060928a63008a289f6703cc3c04b438bfe18045a14e45829239122dcd3ab1631147e2f2851e841b02a40d9820d060e06842dc864c9f533124224894c8ee30ef43b84fa3a7660e92600cc01049d3e5606c82509f270b841ad4f5196fa12ea7a3c4811d653ac606e91529d5b36049864ea99be64ec2753c04700960602740c58d25c9389e31087910e461b3c98082b69abb29bc21d8a7c9a7303dc71e4d09854a0172683c0bb01520a6260dc0f305d500569df80149803454c1284bf38c2e48346d7859a97a7185c52641cb854a4bf4906930703952f0e2fb8d711c492dae135825f1ea12d8e31a85ce96630c5486a4707890a17b4383841a8a3b3604175451b828a392a096c2a50259135628e851b079a135258cc24f1a1e0942529c3e10181260631c84af0b9124bea6d841a909f112c5f4468d8d1a10ec221892e9047306c411482fa57a0f4497247ff83a24832321c2a526124bf2096c12d05d5166e15292fd1b020b5a2ccc3d11c4d091e2cd85990181004612e8010816b091c4278643016a2b543ff8979004610dc41647ff81da190c740878f0e5a091c42780b50ffe25e454f882d086e234456587a30fba2b323ffc979105a10dc56487ff158d20b60de84830bf612fc1ea882f20c5091e12389c11302190c42780ed1d021e5c330882d048e1e3c7f787910ece1d544df85fb0ace509c948834b111616bc2d683af038e0bd406b8d06930303b474087970cc202d45298643109e03b47408247130226f2529c22f28b200a42b185af04f6338c1768307008e1e224c0c7970cc21e443aa8569240e34242d742478c86213c2fd8981048e12142fb863b0aba249660184c5223e294a3e0c08b0679091e05a87c1124a091a574c10529ad091e4c084850bee02d4321884f037a18eca38853114a20b8469c824721111f064c084850bee190c0768527111e1f042ce82e11f2526060768e810f22213c4c08bd71d522f5c289870c930303b43218e810f2e19843c8884f130202d2492d173124926062fd928f090606f4a38906304f616bc924856907aa12fc21b8ae9124a2f544c0870c95d32f4c3ff8bc2905b2cd44168b31155f16bc7f88adf0b5a097406b947a924b15741179459124a2aba427c643016a03b47408bf70f2e19844dd8acf109e2fd42b385af04f6418a427c84f0aba08bc4928ae917e65164557c5910b262abc0604ae98f1e3fbc3cb8661250247a424383d51ea5190e0768bfb16723a043c8875515d2300439f8601138a2c645ed84851d4e2b6482a9253252204141948c07083e17c41f7864317e12c66753925306662f2a574c4c31e7e295a321d4590aba08bc91385910b2645d40a9837915d22fa205ac99d16c62d845998b190c022d9c41a8ab10c860bd417980b516d62d9205ad0230f2e19843c887550ace509c93980b51ab92dae2ae91aa96c72d845998b6316d53aa621d8be496c7058c81187910ece2ac43e282ed06f2087411791e316c9190e811878f1fde3fc4321888b0ac62d8ca2c8b6496d7408c3c88b5f16b60faca36833316b12cce0768b6a9663158c2b48567166251645994ea783ce295a423c567108d3a0630f90230c022ce2731c5910b260302291c523239535de1f6919c85bf094480b8d0e802f3aec00b42378c2e4af497294eb241903b611b80ed05be35dc9c985f7090202dc42892d11cc6394c8318a599fd605a415d8a589cc71274a76864d08e20c1a6bbc2df01da214e2af91ac846f267416f80ed0df62ac2076c2df1cc63a04240845301da08dc05383d32726430c24e860f27ce03040df84bf060e038c6bb8d9910a64f9a741d4cd0c913a060768e811386398c4bc8e83137a185408b835b0c9226fc2b184c505c2257c9068f3f043a3a3e3a9876527dd3a0e26185fd223e257a740c0ed137539966b8841a9cc703b44ce4d15833604f2430c0ad017a0702076c8611cc60b7c22980ec881b056c6f943278c2e3452076c86127260b7c24285f70c7639942b080ed037a0c140c08113022a105420681f328964e4c32586490be6163c2a19161064d03b60de80ed060d399643082df090a17dc31d8e65060a0c1c11e94969ccb06f44304dd79bae364e6c98397072a363a6c9cf6d0736364a6ebcd951f020e647b74d67893a16843264a4d893a192a523ca4f148e29444198a4c98c712746f9486190c20b7c22991ab16c2318c2b08d6727b9318e11b8b5f16b2430c2438b5d07da46ac2ae8b65098a4f942b1904890c321845584bd197f224442218bde90c30b7c5b08b6911e612142fb863b10c22d742ae8b5f0bfe110c7f683ed16ca1e4426287851fe92bde2218bbc90c30fbc57b449780920cf2218c0bb18c50b7e16f849708624e4c82490c3093a394c9d88dd688630b7c24b90c320924fa430785f5272602dc24e8bd127ce03040df83071be62184a17858f086254940534bd185be125c861849d27264fa430793bb20c6389c06081ed01b607849c54497892e2f445ec8e650dba2f4ca788a489ccb115424b82df136a398e9c981bd1cc60c1a729c2931cc9) (ReplayFast.packedGroup 6 0x1e443aa861b039a27744b1802924e6276a014c645045e51147ea82e1003a41f401485292a5907363aa81cc88934b3c81187910e4622ac4eb844908122f444dd49f393b625b4199878983ce508a2f1c051101e1fa4147855f0c36089c09a82e125fa480c3c48199037e35f400d8fa513e605a475984950bc611ca566d1ab14373a3c9064a11881a1912507c5f70e49103611787e105da50f41e5840c8f330a3c83145378ace14da392c55d23e10146028872488070ccc201886280a342ec85a8a110bee408c3c887550902429c0288a0f03ce4a44102920d0c762b9408290630ab620649c54051890217dc81187910eaa17ec3cc88b70c362834660832f25762b8c2258a190982286c30c885100a228723ccd0230f221d540f3820509ce0414194832f10f24c8c5668acb0be20172028c53107ae01447e68798942342ec81187911b46284285dcacf142e018c46d50b5a16a186c170921b12b128468118791142e1d545078a11039b0ccc0e650b986ce3b6a85ac61b219e226c0318978a1630ccc2734da38eaa368c8588ac7088a4ada6d1cac903ce368c27350b18666079c27350a7a0461e44853897b065e25e21eec25f07b942be1708302a1574e4c18281b71ae5429e3aa87b309cd4296222934aa14350dc86c84b89a5f032c6975025a04a12fa70fd2a70fde158ca2b493da5ca4dfc741484f909e110c21f8916909f213c49e42cfa41a4bf493c82ce86b720bc30b92fd02b6387c1ad509da5ea4832167d307059d426622a86a695ef12047a8426784ce112c57b50978bd64eea84ac2e1287d424e170952ca12312d47554f4d9dbe086c7a6508d878a0f4425b508b893a0302843cfd50092082282fc3d520bd421693c82e8a0eb4bd4174507381124c5a836c32b01d941a67e585bb0441418667480c099cb4294672505d92860df4490505b878a0f0c3264e8f847a418a291c4d30a45165e74792908b2b165c2ca80c0857b157c15e4a298bfe28a2495c3eb12553a3609e819b2405359e74681451c6d304e05d80bd1acd1346268840692ab0cb448e454b8a9625524abc48112ae133a215cc1308550a6e16a829b097d40ee7ea804504110a5601d8294a06f40ec1754bd1865a0cc44e54b7d8c361cb45e8495796fa255a27ac4c309e94066240888d125e445a74fc94d18ee416c6244215817e0852722d25b299617226afc9b51abe26ea6b1c90b1ac624424abcd19038212fa058c4db016116962208f7a83e7391425a8e9e816307cc058807d206d152e4a7856912ad15068fc84e089b302ac05685a4816316740f9854b0a8202c426c4f67a94e093a609cc13188e0cb41988c2698270cbc1988c129c8b39147b344d989b240dc80c85a4a0af3aac0a28e509b470cbc1988ada9b4336846d14fdd897e12e4071918307860f92137c26f25c52a96552814b028a36d2651c1fb11591d263a48ca31c013efe7df837306ea3ee272eceb9028a39727dfcfbf06e23f7281fc485067140ee6c082ce9b430dd41b58da09b2b24ec4a1848912ad227e79081491c752006400889e8d0752cc34180c51b2940e678d836b1e3d001681b9007000a136480c50378aa6155403f81f29e2741f41834ec79d8e085c10c8ed29d8f3c4c10d8ec69e033c041b58ef69e730ce41104dc186da370279acf3506d63ce281ac567129914162828392847308e49dc5031a5624a42813c039006e000a7aec43706e60db47ae821b1dd540961e184b89c47038c8d94779a4421de415a4b219f160dc47ba4a2798be31d42448c928e3b1c74995934e94473e2c1b58f7e9267458492d917c913f227c7b84909944e04ac533468586621a1496148f9898a4cd244fc3671ef5216e19893d523451cb6225843f12651bbe9168e231c490d861d783608dc3175c20341cd839a51b232ec43b10c510ce265856f27d50be62b38832857b45dc6c294e701810ad62b392a682171314a7e4107820e042c4674107820e112c221810b1595099e48d843f1211042e133810b113d099e083844b133a042e08386ef020e17dc2428eb311f202d2083c2b516420ad44808107056a26aa083c2b5174a0ad441e8a3f0c0218743c7872d0db21e4439186cf0eaa0a8c79f81e72846175c26384c9263a0ca458681050216041c5c2865529ae21e437085f11736216c5c882bf057a10cc02e8267032e0be215ac2b5163e288c26281e70cb940862988e50a02f1eb489242b5856a180430e87910eaa405c81080630169408693988fca02f180430e87910eaa408451d47d1a376268215ac2b50c0218743c88755202e269a15ac6010c3a1e443aa82b50fa140863009017898a447c5198ae314611f4655d809525210ad62af8601056a23f48d587d0856b157c30e87910e461d5494891ad03ce0ad451a9523146d1f463e88b8ca027506c2d6500ba09a31c25bfcb6d06fa2dfa7fac3851af93fb609e9229290a523a3e8c7d117013f9e18f84189a7303147f340b58c3602d2692c0d71a4925fe2ff897e9a2f0314a5c41ad81aa06b25fdc40f1a7121c623f887086330c6468b47ad805e1eb2209c0ed17f505d60ba84130235371e9c98dc6844711fc111436181a20d8266bc25f19ad06c606681b09fd302ec9f34fe780824632248c19109210b4e0a682d29c43034c710400b8316002a003c191000d3f562ae95168a7b10fc29e41ad8316)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x86c10c8e2895bf02ec56f4b43995a370a57cc7cb084e35bc7154adf81520a7210fc21f1d8d2a5e2208ab6950f05341ba81491b6128a614b925901c628a2539c0bf21f929b62df904888c33cbc23085cc94cb2364469837d11bd297e651889c945302fc0814a11895a192a501c6130c6127fe6c883671b1d27ce3cf835c93d7458492d864693c342e476c49dd878a45f2168c5e905a1276e78d83b91e4527560d78c110ad254aa4e8cf832091267e7ca8c00905740f482642cb841e20ac1654005a68a0012321c48902010b3e16786190c8526662ad91ac932b159c2cb499183ce22da3cfc1c50f3d262e2b792190b2d0b462f882d092f710e44bd498387ae3c5249ec2a5288a24f24bdc3e90c124a724bac56f26910f8607180c107c20a62096c617025925ce2fd91328ddf0a94377496d86923bea03ec07d00f20942494c07b00fa01e49428252923f0cc41978b6c8b4f02ec05e85a6916b01f4629484d86b23fec1e68f52908f17942ccd439233e192c2cc8648881b10346714223844635221add063050e0d6a421caf900ad20b601891a48fc744e49b84431834210c232ac1ed0051132642685ae898f089c0604109805e05a202bc057133e015c423884300ae20b44c886010892078c2698ff70c3e131c26487910f2e1f8c4bd89d1040a508c3308a0f2402045c02189c70ac627540848ff115be47d42d68655032e0bcc1d780d70d01210e4218057108f2644300844903c63fdc26289ce908711242ad882d26a21f242bf81ed051e26141148ce91c7206dc901482d80ae11240f193891399015e42180570892078c45a8601105a211c30f482d905a112245ac1e3132a17fc45a9255133122d6507897480af11240f188b500ae180430f8ff70f2213144f948b58892078c02b8601271222d430f8791039a1f4c4ec48b593c20ccc929405793260ccc273875b0e52015c4ca48438bf611240f188432046211e7fb8791098a1d544ee48438892078c9c490230f221d54273832f12f226f40ed80b4905b283c0f6465d803e33ca224c029134e00a44cf8029134611244ce453d8bfe1972224c02912ee0cbc29e90a5135611244d047fd8666101a3e7c0ed17951e662698e248ee3130c3e746f5923a24a419689108d6b24646b1464d883624bc35a8418851b086414645e3814a3aa22eac26b0ee1135e06a84d68b670ab460d4237846e4bf2201c6170b350d6e9478e42851b0eb466c422386ce3502014c029080616cc11185d50bc60a3430d835a8bc74b942c78bf28bab00a420186170ba70a9497e90851d5916ce014840304464af49728307242206cc3e6920c88072be4111423b8a1a166a111c02904764af4972882f04462f4ca8e920d1d521f3211dc23b044600a42d984030c3642bc9c980b70b16174c13d8a290ac651245438a2f14c229f454a84c52a3116ce2ea823b044600a430d90af03ce16cc29482e11dc116ce9c985b28bab00a4111823b0805174e326849b093a37cc85744038c3642bc9c980b704f6100c2b1858b168651246128b4b18ba31cc6449519099632142d9c3d318c60c8a2c5c22f29b24d82201d393287a3cdc3268c13093637ca11dc0290446203c11d87e88723186c296423b844e480ca768d7d0b16416c4c242238052260c111823b257a4b9430b861b241a4bf410e94eb0f6617dc08d85630b2e33ec65d85290b1e42da11dc6f51ce5088e4ac861b005242bc111823b0fa63cbc2949092847702dc96890af1a0e05a4016801b005e4bd46fd42238dba4e4c73990af1ca602f417090aa80a30594176402980a216cc1c88223047600a42e98a6514e62a5ca8a875b0e52100c2228a568ba716cc111823b0052079c2e98c1520aa043449145d3837a120c2ea8c4b098a4a4482a8ff70ea604142e9873d263205ec8fd8c408bab0ccc0e6870309ce1e4421b875d0c3e1ae436b85d507aa0adc959810501024e2a2d9c223047600a44b981e7140613147fb85ff13d5088e014805113f60e440148051047627ec0de8c8d20c6088c9068799169e0924300938b250a04140b18e9e844730a46249063037a186c867822325fa31dc0a98fa910864eba11dc051141e08ec01487252a16278445a9054847700a4028872513f500a6014805104760e4630d8acd219d08ee2f1802920461e443aa80510e4a20b411d87fd03ce4a44102891f021a303a11dc61b0052418c13d8051090606f43929017105a178c81187970cc21e440e6823b047a0924906938b16260b84082931f1c7a08141c881e71b2616cc537423b8e4a1e6411d938b020a08140f38a6d108e29ba416c5e300a200a439281bd0906186c80b9063105a4834867482d837a408c3c8873f0e46186c867823b25fa4e2c0a98105188a20b4a3884372016310a3ccc4830c7617941744725a51e28422f1c0290f320142224c22f1faa421c81d801f10f2262c67940298bc6408c3c8875500a200a42fb8725089225b43fe81e72522273a3fed0230f1e3fbc3cb86610bf6298452f87fd11164f1ca138567202525b681187970cc21e443b385fb13b627fca3e896c93ff1d540f3927313bb139c19789be93b717ec4b791a713fd11264e585f70e4a408c3cb866113ee27d415a89ba8053178c81187970cc21e443aa80510c3611244ed896103ce4a4410281af005242da4edc0510bc6112481187970cc2) (ReplayFast.packedGroup 6 0x2121c0c5fd0ec61f6a167c01d297908de03a917e846b370479a41fd8ae20e020ebcb5310862d2a0dcc02707a212ea0a0d44503da00a40fe8235241a08cc97e855b03ae153416782a5068e0e240dc944503da16a4098877f028208dc8d6811b15a237520a0ccf11dae18ec234930705fe3a1c773838b038a05046ca42cf8b9a377c18342378a660ae4167823687134e9476a8d7320c10b3e13583bd25be18fc970423784d614cc15c8cf90c7611a49838e3503260bdc37486eb046e0eec8028ef8846f09ac1528577046e13a440e4235837248340eb854f288a07f42ad92fd026221d41c482cf260e0bfc11a41b9a41a075c0fe8233054a4e9497e815b03720f241df8f52846f09ac2bc85770c7e13a477c908509e23b220dcce3f037203020ebc1fd054a4e9497e864102b608dc2c181d71ae6484211bc1fd0f92156c2a885e70ba508d60f691ad023600a44718ad10efe369c0a28db883fb07f4a22865483fb08d4a22813103fa14a40f6877f19f507f60fe863b046a483415290850ba6185c2f492fd1b0207f411993a5288a04c42a285470cfe07b429485190ef211cc24a80c1037e08dc3bf8d668ef307b429482bb0efe3c2c6e98a5913a919fe2d887788c330a9481b4235a88a195411a44df822a35c211ad2fd288a146426f867f09a618649068235054a4e940988799260e05a415d8feb05ae006c01785f3178618d456891cb0a0633323ccd4450cfe4fb40fe920d04661de683181bd0532038c7a844df8cfe4fb40fe920d0466511497e81310a8e201426f82990c760c1c142816703da00a483187788eff315458744dfa41a151c33f81fd015a02a490692fd0c7617dc26f8169005e0e2a26fc0ad242206e440c84df03011de60f685f715a232ec661938d161d19fe2d88641a88a19020fed44503fa16c4320c1310a9707b4224898883fb07f431c86370f7108de2a58203119107f697e94450a3218dc31c82a5274a08dc0b48feb003600bc3cc81fd0bce19049b6838b0cfd190697e94450a3205a431b82a5274a3fac00d802f0f3242148eb81310a523b2c4ac45199a0e463a289c5131812146405a451393822d9c2418131166a144c61d8ad48a272fdc60184c501da302c30382a317ee0be42bf843708a62f5c28993cc8aff06f424185f51fba0c1a28cc519288a2b5228cc0ed181617ec4928bf68867078c01442f997be14640768be917c2130c17c8be31496079c27087530ebe10cc5958517854a262a17ccb5d14960be45f38843288a2b2a17cc1e705f22f942ad884b228e2b2c0eac55b045e0a3c4078ce316323b14416804703aa40a428b8d1326050be60768be90a322f842d482f9082e14ac0fd93291655146656587790bea2d744db851917c6134c2ae8725262220b4679451997be03b45f4857f17ca292c4db8bbd03ce19042b1851920625204595837906fa0e5430382a317ba042c1f3886e8ef315fc17c8be48aff03b45f48bdf0c82158c2bf8be30ef22f9c2fd8c4b0c3e1e443b3881127dd1de65ae85251596076482084b52405190632094591595190e2ec8f3e8a471574a7794910a4519065258be30c822f7c07684c503ce2fa48a48be70a4a2f7c5f184c503ce03b45f4914917ce190c9948b5c8c8719045ef8c4b17ce14945ae9441159519065f28be30c862cac1518bdf01da13140f3927317d21d4c3ac85670c0e26dc7f787830c8240c41f38459090e47fc5ee4643a5ca2fa42b38bdf0a33079c408859685f303b45f48be70b5202d429882b920461e5c33082f90ac615a42b38be117c6134c30c8519202a472c2ae8aca85f32124557417f9e020dd477a4053991a149417c805310c2449c22985e90c620fcc1f783fb12ae1c2407690d908da0b6c15c817f150e190c0a18e6106d6399a321d3431c1905fe321877902fe36841b68d9e8ef339d41b68e7a82ff1de41b68e5f02fe382a3bcce6702fe3852321c37506d6368473b8e611c1a05fe3bf91452105014e242805308a61082029cc8d0a4a17c40bf805305d105fe17c83f102fe0cf217cc3f10be217a42fb8d5106b20f34384417f991a102c0278329090a14941f883ef0bda17a41f38a1119e609340bf821d02a6360431882db0f7e140c8248841049a087417c88c1171a2e9c321806315222a0c3bc8a8c8c872fd4209864317d523065e0806314b90be6126821d05f223045e3806314c123065ba93490ace2dea17cc2f917364b043a98765173a0d2c5d042f99182079c5228a3f05f22902460c4e720661d4c9e28bb69083244442081e7120223ec81988f49083230445e884111892446488894d128e247449f89490ef30df43bc4a119946284462e8ab11e0232b454b88b6995b018c4674ca395762b140bf809502a6139c3a9873d156e4fe455c4c8d8bd2531a644c3d317a6507c0604c8585b6184c172406d819a01b25ffc0d922a514365ff8c0d0ade301213bc277297e143428182c10a3d318e03b83b30ded317604a8aba828337340a08e2e98a7079c51f46efaa3a1bba625c843020d28360f38a0c881b10342c54841898a3fcc42087408efb0cbc953877d09cd3126199868889ef130c27b4b3d982a2cf47084c45a9be092c8004c43a29a48c2612c39b201a07e260dc50124b530561d583950f49304e34886f3085a0ee4a9787c2979700f403394f7019a3a5a57ccaf90f96)) (q (ReplayFast.packedGroup 6 0x1d4467081950b7904fe0528f1b1e4618640648f1f01b603647878e91027e3c7403b83951e4e097c2d584d6872b3c7418880d91d22036c78780c91e3e3c8c30c8563072a136478c4395875e00f460a839521661c6438b805904361bc43828259066e165c36644d99e3a01dc06c8e910316036c78780c91e3e186427f8f0d04b2197c26b84e90b5203b426c44ff80923c7406c8e9101b63c3c0648f1f09fe434414ace55052a3b0227fc07701923c7c1d786671c423c5a09fc0d91d22062c06d8f0f01923c7c1d786190186340c2ba83df1a4a16a47928f2709fe3c3434f8549213e04fa27fcdbd1d3613fc96c4549861a1dcc78c413f8c32032478f80db1e1e349479383af018615241ef85a901b23a440c580ad0152340c1a68777085a13a471d8e9b09b23c3431e88890e9a124c22b928d071617cc0178617027d15d606c8e9101923c7c1d7861901861c543cc80db10823c3a052cf23014a15d478e831d0cfe362c06d87488cff3c8c33f80a48e931d24787467f8aea3c7404e86190186212478780df1d2219fc6ec814b22ba204a424c31d0e93097c12c8f271b7a3c3233fc0c91e3e0ebc30c80c3015a19fc338871f0e9119fe30c80a91092204a2bac0c91e3e0ebc30c80a90aea1c6438b866b0cea210478780db01be362c74883971ec219fc4094849a96a15ea420c25d1e2d203e72b88068aeb18640648f1f01860f641cb83951b163c6406d8f0f04be2102052c0c91e3e3c8c30c80a51b16036c06c8f0f101e34942ba8f271e4a3c740938c151e31203e74880c91e3e0ebc30c80c30e2a1e663cc8ce1109215ea3ccc7190e2a19ac005800100cd15d630c80c91e3e349479385751e4902960648f1f1e460ebc30c80c3015a01c40528e3b032a1d4438a874987b20e6c3a440a581923c7c79183af018602b405580a50f323a4496e8f0f101e212e67088499b0239aa420cf27024e3c92408c14d1bb1203e01b861901923c7c06186670e2a01a41ec8d251cae0e6c79381271e311ebe01b80c91e3e1864697479980e2032478f8f23075e002c30c80c91e3e030c38a83d9072e1b8e80a8f1c8c33186405686e30e93475478c46e381920dc478f4619a07203260618d0301c603740708f0f1b163a44038803701923c9c3a486e30416019c5798ec10f321f8c72b8c3f0b76203c78d92ad0c321ebc33a85311e1a0e2412c8f1d07661a02407c0c91e4e038c78780dd1b161d243718af31836395a402c415062a50723f4cc1b1e491f8e1b9836d1e323c940938f1a8f33062c3cc8f231e420dcc1b68f190fc346d478d47dba26239aa3dfcdbf1cd51e660c583bc8e930384374ce9101521d222efc57b029652dc6ec40c98dd23c8406483bd89523c8a064c0e11d22062c06e8d8b077a038c787825f0bbe3c64064866b01521de4956901523863c723bcce910ec7204c3a4c57b0c83052c32046e9818603746c580e11d22177c78c803706e648d475746e38cd219d406e8d171b151b8696a8f1c8bbf038c787825f01ba362c01b807101c23a4406191911e360eec2ef8f2106da3abc33385d30ea1177e8c88f1b0776038c787825f01ba362c03880e11d22030c2ef86810cea186233fc57b0c8352d46ec46199f3e181619f8dd88bbf038474885d3830a061c2dece6b1b0238ea2d3c6a9019f033c0d54585999a18ea2c1c1631a9515e631f8f088ae3184422a45478f9a349a080cbb1020227f2012c55d045e50f43f094d9004a0f2c26c90071801040608090ce89e30fb49fa42c989ca1ca4370410193fa050497e85d30bbe185c2a382c909e2325c6328c9902a632542d88c790912040461544f1929e2a4c4fe859f0f72418c0de84f103da170c6b3416f82de3aca2a3d20d24f21862278c1e7190d133e0de84830fd23a9c37144618c0a159c62d43899ffa540c8a683391d764b5c42f4275819a45020f4c7e303d901f603e86330c6213fc001852a80fb01f460d862d0c22496a03ec4b70e120ce40f484830c7212f4110807d133a25e417f899f0236524416583391bf2376c64d8de680fb000c25b870906720884241847b218607a44e28639097a26744bc81b7037e0bfc03e899f04ea2014a4880c1075226d44dc811b06724e046af8de91bba380c7038e011bfe097406b82190912065c03b914a83d312dc241870920a6184c3168c1b03d10d8679c80ec83d30ce4110899c800712dc24184bd03d211245ff836107121184267800309e2381470a839b1365133e25b8483099e046a278c1e90c36133c14f4461899e0ce21b0c4cf06c10e2626784b7090626d4241938083d312dc24184cf06c207a4165d381136907a60f482cb097a133c25b863906c2120c4ce89b30712173c17f863286c30ce41b043898b7a0ce4762882d03da267c74a90d31b7a1d221b0cfbf183641a2165c4cf059610ac0f481e3096e11ec2418ad127aa277c9bd89f0859712dc24189f883d312dc24182cb13f2133c165842b067212dc24184cf0b52046c5688dcf1c0e380c70281e703d20d82165c4b70c7212f416585cf0c5a18cc309911885970e2417c85bd1a6a12f425b8c1b07124104267847b090618e427885470b0a0b2c2a7895e8597118430982ca8a8f03b42b185a7208e151c0e090532906153e57c8ec68a8f0d5452344f1833604f4829899c8713306c2678f38859b0c3c1cc82cd281a) (ReplayFast.packedGroup 6 0x326212915b1e4502e6003839529ed02761b482f90127108c2138f23296e38ea043d34d1261015686c8f2280130db4a838812800f002474880b900123a4400384b51e3d001e02a8087000e0024748800109623c848d7881080ab021c00380091d22024c0648097013a340c00380551e3618ec89c82491e1e395436482948193021c00380091d22024c681800701a2015478d83ad227218ec12182491e1e39548338f0c810f001c0048e9102e637640a68f2101a205b4735817700aa3c6c1d680011a0612ac791863b0322021c78c804921be483c04882951e1e090c335869f1e19021e00380091d2205b473581731bb2053479084ab1e4603240438f1c81930024748800702ee340c31d80d102e637640b68e6b01d6015478d83ad10423c3483f8f1680ab001c0048e9100aa0b546ec405580aa3c640048e91028638ec0cd8d811cd640548b48f1d079a3c8c043c45b1679015600380091d22340c16a8dd9028638ec0cd80868023406c79240078192227c0088f19019238ec6c580091d2200040a18dd9009a036402a84ab1cd63c8c07780071e3a0c5c6d240d980223c640648e3b0286376420a804d24360482064c00901873a440cd86be81733c8444f814d286e3762043cf25062a01b41ae813d05a2406a025c0f11ac900461b88d8b00964e4c0048e9100220e6c8aa867d0e3e1e92025cd8b010e1bc46c5804b010f0e6c33b808680973c3c1cd804100e20024748909f0cd6201c4078e550436030c6ec804b019202e478d94371c76036466b8c1b1e4d036609482f8817337640048e91061a0eb41a780b9108a0cdc30483fb09860464a1b91f702d638ec3b08e6b031a335c27a40c99bb200bc07380f101e638ec735818d19ae3c9c6fe8f1b061a0eb41a78845066e1824266854109e9030e0048e91028638ec7628f5a814b3d6c71d401187620ebc7938dc91e45002600482eb034e36042bd400b81e2359478c8037255a40546c08f1d059a39aa004c1a7029637642bd82a529090006000800b1b1500060048f2300023a440648f1f075e1864061801107b21c6c35781ac8023032478f839b1e3200440648f1f015a0e5c0524001800219dc05480ab015a35f46c5801101923c7c8aa8d3d1e3202969738f1c800302946ec80a9015602b46be8d8b000218643358813028601b471d40a5802200247918001050a39ac0c880a503a602a405580ad1afa362c038803701be3c3c0648f1f00123c8c1d786190186395440386830cd2097c12c86751e4e3c3469e808506223c72052c0df015202ac0568d7d1b1618640648f1f0096013472a8f19100e016686491548023115c0648f1f00123c8c061800b1b1601c402c8e9101be3c3c01b80831e2e0044339406d81f63d6a02ccf1700123c8c0648f1f0016362c0d680091e46062c0648f1f00e20ebc30c80c30d521ac43a3871f09261e841ec863d0c7e16a41cb8f270b463c742a682630ea1002e0648f1f00123c8c1d780c301b603647878e9100163c5c12e81ad10961aa2005c0c91e3e002479180d91d22036c7878619018602b471d857b0fae1ab435486b10cd6304c38f8bcb00163c6c6928f191ffe140479340098c3201b474885d300123c64052803d28a100260368e9103fa38ec0c3800101923c7c06191b51e360eb402c80db00923c3c1ef866b0d3e3c340ee830100ee01cc78e8e6b01fe0022180c3011e2d0f7e00080c91e3e0a540e9c1d303e10c060368e91236a3c6c02c80db1e1e032478f83ad03fa38ec0c380a507bd07f600080fb21b10296374806d800217bc2f580a91a0601b405680ab015235f46c586190f2901b601084ab113d002e30c881300da362c06d8f4e8003032478f80a51e360eb40fe8d8b00163c8406c8e9101b63c3c30c83011d5e000478b814f03120f7e71085a6860307f41808d8a82671abc0998f16872b19c438f8c150dc507f630c879500163c8444f814d1bb202a4a5a413f8fd23c9a005c1fd014a3c6c005805909563a4202ccd8b01923c7c1d686190186069c02c813f0d5a1c647cd8f1907b21e1c1cb8e6b26be3c720fec0a50016186406180d9027e07f478c830100ce00e430243018cce029406c8e9101b63c3c0648f1f1e360eb430c8f171c420c0441a41fd81b23a4406d8f0f01923c7c78d83ad0c32030c05680ab007a3c4403384e90cce19c433586ed0e3e07f42d485ab1e4e168478b85330312384c3668f0d0a9a3c720fec0c91e3e0eb430c80c307bd04fe2ef8e90814b002c0568d031e4a14148b0400b9e46029478d813f1b1607f4748800b0f5e3c72005c00b01923c7c1d7861901860e541ec87170cea021a1cac0df1e1e01c40648f1f075e030c05680a907360c4478c8f0d062e09641c68533072a428c361868125b6064471d8d2d1cd50e5618b922b215a3b02188c39b1b7a0c5c78c41fd818600dc3328059834e186405484fe8017032478f83af0c32030c79383951e1e037c748800b1e3a0c441cb83d900b21c6438b84d70e0a07f2005cf27072a3c3c06f8e910c32032478f80a9001613643d0871909ff19ac3b144d9872a3c3c06f8e910316032478f83af0c32030c056856b0ada309478c84d70e96124c22b92e689af1864054909f0cd6243440986411c75002e748807101923c7c30c80a90016199c3bc439580e2032478f83af0c32030c12f8d250e2a))) (q (q (ReplayFast.packedGroup 6 0x23c74e87b122a6007c78c8449071a100461d89de8223340c00080851b160444791837902da3a4406680548233340c00080851b16044479183bf1e4200246ec800725ce40141c58f191e360c2c20083650681044623783f70916007c048855d200102167908007202a021207bcd03200a0c741e380b9aa0a4ce487840559e423c740048dd90072001c02a8f1f06ea0ebc03395430cce19b43798739022203dc78c87fb01723c6a088c7470de60ebc78e8007078e0f2c78d8f2708460d4c27785691ada11442b5861f091e0c4c670904281ef002407b92e680ab002402a8ffd01ef0e8419c40559e4200246ec8039000e3c641b980670cce1bcc3fd805481e7120419c40cb8012376407980ca81eb405478d40cb81ea3c7c06580091bb200fc00380f71e3a48fc33b868f02220fec19c40f7800e405481c879481eb3c7c0038f9b1e3103ce07480eb0b79027625a809d1d2103be03284b51d2103660048dd91cd603140038f191f360b4c78f80c9896a3c82032c0cd00ca19b4357809d800e12a40d5818b1e45019606680091bb200e41df80070002019403392ad07ca0c5c79290ad0b8e3952049c0091bb21a8489840559a9e3c6a022c0091bb203ac1dc80070846124422b8ffd1e321fec838913e806f0ce401b4041872e0cec0248d8a807b001c0d1819d1c761f5c74840379e3202e478f400ba9ee43a460a4009801600dc0048f19007a38ec07880411e3e03bc0228121013901162409437097d010602a8f1b0782010402a83591e35010602a8f1b001200dc005831f111a2f3201ec0551e36002478c80371e42002c0038d03012600bc07a80f701e639ac06c803d00823c7c022806b0cce1a44064812e8083024c02a8f1b00123c6468180410762142c79340d981ee03d401780551e36002478c80371e42340c1b781188127002478c80371e420dcc0498e6b01b23a440048f19006e3c840058007011a19b435787872256362a06cc0091e32002c000811f1e4612b478f80ef0242036208fc0931cd600dc7908007084a337c34c901f0e7619b422683fb0016001c409809d994a362a049c009006e002c049828510fa046a049c0931e4600dc790842500123c6400580071d2202343368739089a0fec08d4093801200dc005846d111a046a046c03d1d5d01560048f19006e3c84005800706ca02341fd8481083203dc02a8e3b084e528439a86f30d22304ca32812f1e461efc78e4055811a12040048037083203dc1fd8f19061a3c841b2800706820152046c0371e42002478c800b000e00048d78d8b011a34e478e408d8002002c8d78d8b013a3c7c1a280371e42001c0468e3b084e024c4ed84ad1d22047ca748e6a823f2d5c3c3408d806e3c840048f1906ca002c00388130cce1bcc3fd8f2328c20232049c00b006e3c840048f1906ca001c21391710df2407c39c812f08a239ac22480f31d29002601b8f210016001c0948f1b02663c7c3d88d8b023e3c740498008823f04a478d80371e420db401b81331e3e002c3d88d8b02523c6c0268f21000e204c333866d0d221abc39c817107f6047c07880f31c7639ac213812e82e300dc790800b000e52842268e3b084603c4a1b8f231b7e05c2099c129026505c673587871d2104ce78d809d806e02747904129809a445a090c007006e3c841ba8cb282333c7c79280458782407201bc045006e201478c40378232362c00381291e3e12d42548e911e46062c0908f1d1b5a00dc1cc86ab0cea3312094c04500820eac3714121a02a011208cc001001646ba022cf1b008a3c7c81c83ad00823c6420a80411e32034400580070002474ca0e8d8b062e204c78e8671072e060a022c0451e32002c6734045896a3a442548f230316033478d800706ce00f4a2740418016001c07794f721d21e92005c0070016362c0b981711d2239ac0c280411e32011478f80d50356027e356866b29ed01160208f190016362c0b98e9102e239ac0c28483000e0004681803d019a06ac356866b00ce3c94956914f24ad01060058d8b02e63a440b88e6b030a011402091171e36001c68180cd03561ab4357866b013e3b04a62820b06da3c3c7908d7f225d027e8f68d03048a08fc6228f0f1e1a276c44440418016362c0b98e9102e239ac0c280071e3e03540d586ad0cd600046818041298a3b0486f87b88083002c6c581730081002e0058f19009a027c19f8f20813f001c88b80859e360db43ca4041a57e46d481c400b818a0214790800b1c7601040038f9b1e3e12d4748818710cd002e0428f21000e03c486c8f231f363c7c25a8e91031606ac356866b0016204a042c09f1c760214046ce6b000e0dcc409866d0d5e1e1ca1b8e90810b027c71d8001033e05ac74880851e360d94046839b07323c7c78e8e3905e23c8c237848b0466483483c408d8082001c046408582d63a440208007023202140998678813f0104003809f084e109478d8f23024205ac74887d70d5619d404283990dc104867358041023216d4042411987321b8a04fc04102321be433c809f22aa021478d8f1f07323c749b39005078200046818d7507c90466003901f0d5e04bc3eb8e6b02d63a4204fc30d06ca010400394690ff60d3478f8f23013e12b44338e90811b204c062918a80d7001c03588131e9e54b40468d8a81ff0f4406040ef80020e6c06cd1af1b15) (ReplayFast.packedGroup 6 0x18cc2e191468083022c128403d88fe160a01bcc5d03da14c41728ee08023120c224400b9c5a051474240099b96086c6f24007840616741388e82800300dc748800b1e3e001c0008064800f002c78f80111e3200dc7488373019100060058f1f007a01041ac801f0012376401c80371d22001c0008d030086204c6c58873007e43ac8a8806a80870be40228f1d076a010c0088f19061e001c33386ed06fe1224023c0ed122d010e0058f1f007a01041ac801f00223c640228f1d0002340c1cc80431b15002e0228f1d0022002c78c404180223c6401e80451e3a001c1e08046802300f418a804106b2435458280371d22340c033806d1a2a0b440084067807a0f3479191911e3e034479383a909d2011478e80771c7602140338f0f0b56175478b4085832a034479380451e3a01dc0048dd9000e3c34955823704ca19ac96d86811d9a1d3c38294890aee12241eb838280cf00f41e68f231c7606540688f27008a3c7403b80670cd641dc78b4067807a0f347918e3b032a034427480091bb200e40228f1d00ee001c7668f1704d617542d483d710321acc6c54041811a019c78f80451e3a00f47928127000e024c04283cd062a0e5c0208d8b0faa012405080868127019c78f800705f202341eb8938811b001c48d4085a3aa00f2033d191007b00f401b80c2807b38ec78d80451e3a00246ec80070072019c042803d28c9021678d80371d2240e41b680c880cf38ec78d80371d2210b42138f2309563c82032c4ad1e4500f637c86fd203e19c46b492ca806f00dc01e8f1f01aa011478e83b5031601dc003914100ca3c64042808d16623c9c12f80671e1d023601e90390cd600f478f80d5001237640038ecc810b00f401b8f1f01aa062c00387b480cf00f40658d8b00ca3c6402482650109019601e8f1f008a3c74005c0070015010e1e0803f0f72023a01fc103220500f6049803d00864ab479283c106be140401f4043807a019404c80091bb23c64021800700ce19b4357809c80cb3c640048dd9000e3c8420083731a56242a01ec037031600246ec8007007a38ec03291bd0d261ab404680990351023601b803d1c7601940048dd901d2011478e83b5031601dc00380cd211d01962168064807b00f4735808d0127011478e8037076a062c03b800704e902360cf807b0002095c06083c5007f3c9c1358f16807b03340048dd9008a3c7401b818b000e116ca31869d20f500de0228f1d006e0ecc78d83b7027d00de01b8f21007e3c9c3f1803f1e4e3c5c0c480371e423c8c0228f1d00ee00246ec80010072033475780930cda098c357803d0f9900fe78b8189006e3c840228f1d00ee00246ec826b012e362c01f80c70126023478c80371e423c8c1b687e0812f023478c80371e42025c024836d222e3c6a04bcf1704d6062401b8f21008a3c7403b80091bb200e40668093a0ca3aba046cf1704d6062401b8f21008a3c7403b8373019a41940464065a3223c6a01bcf23006e01941de903880cb3c8c2548007001237647918039019a019c333869d0cd6019401b8f1b0196362c02480971c76061c04981a10fb5025e79180650196362c02480371e36001c0048dd90072033403386670cd6068c2e9809380f2011478e83b300ee00043a882571082030478783d11e4e08dc042d2651e19019678c80451e3a001c254804780163c7a01bc009095246d41e68359063e4c8c01b4045a02a011c6c580851d22032c0328044808f0214748800701263c7c06a80470792025a023c0f5000e024c78f80471e3253dc33686af075a027c0428e9101aa01fc000803d0182095c0528e6b08de0fdc250838f003e0c942ca920101210296039818504e9027e0428e9101263c7c06a8007012f3c8c0c581ab000e011c04f8f188127021474880451a060efc032831d01724012042c045096a3c7c07a8007008e3c64a7b866b01a202146c58045012638ec7ad80550336006c7358073014a064404b40a5875a01fc00086f704ae03041e58f27046e097c78692651e1d024e0228093000e011c78c94f70cce1a443e1809789563c8a049c0091bb2039c07480a4810b011c06c8071008a00246ec800700aa38ec07484ab1e4606540428ddf04ae405478d89db085a03148474085808a015471d84ab1e4600246ec80e9008e3c640038f1f01ea0d8c1d687c3085a1a6437e9170808f1dcc6c580470195015607c8f5a808f011480a80ee808b011c79181111cd602146c58f2106f2015478f80f7008a3c6a023c3c9001237640888e6b01d602146c58f21000e000408c8f19008e024400f913f05a60e2c345809708ae4562023c0091bb2046478c80430792044473580eb00e602146c58f21000e0004049801f008e0e2c9df8ec108ae14cc1b9846b1d22059c12b82291e1a071c11286c10cd6195ca7b830d1e3e03dc78d409382323c641e480091bb2044473580eb010a362c79080070002023c89f868b0d3a024c7488177023e0e3c22b8157031e3c5a049c0091bb23c840888e6b01d6001c89f868f0125047e681888e823302146c580011a0629ac233888f273904460888f1f1e42046479183c908de4b9c78c80091bb2001c08f8e3b01d244fc34586f328d2401478d411f82323c8c0d080f9273e461a08cc1111e3e0de402ac0d100a9044608c846900120e8400080851b160efc7908dd90222)) (q (ReplayFast.packedGroup 6 0x414c0e3921b131d071e0e3921b132d071e21c83311ee106b63cf835883573214a6341a98ace3dda0d3d1390051068e5be81ab034e06a40d18c4b0cb206b422185ff12a6342430f41ad9722312c57f8acd13cd06ae0d384370356110c57f89e706b62e420d5c8df115e0d6c48041a78cb21cc42fb84810c76312c0d38449048248320d3c731034e186c625812d8c2e5474152812d0b320b920d3c1a7102e17ec42741a7834e0cbc13341a98cb206a421b887d0652069c05b884f0bf6205c39641a9926e069e023844305f1068e62884431281049e09391b522f9067e138904882db3b2c552818e825f05ac08d41298e461c3481689e2810b058c04240e981d205b443040c38eaa4a440f18448814b0cbc4c140679322011c46b806709ce0cbc4694067814a23744c880470eb61ca406188d3277a235446780671135030e05b90490fa6158c46f8a65206102960c78991008e029447084c3240e1d4c3af88d7025e19443b88563119a4b9447240a5814a030c2ad88df098a2644270875b0e5204a446b88d3008e4ef446a84532032410418f835c82530294061855b11be1314023818f132213843ad872903da234c46b93bd11aa114c82088dd025225b2061c0a50186451a094c349025218ac76d41298c120d240bf8ef70b8e0dcc3e584e303ee1d4c3af84f68187120c44d40038962000a052c5f51e8e17d42cf818f008e029419c89190abe17d40f380c302523bc47ba882d190a451c3168981225e4354195412983ce0ce402389190a4a171c094862b1db21c74416835c8253011c19c891902361f4470183751c09030e02381e7014a0ce448c811b0abe030c29281291bd6373c315882d1c0a0dd41b68e03234237fa094c0a50fa1030e2e78ef11eea3d647048eb1190a0b6c31682b9043212d43c582c51e6102960238129031e079c2fa855f21e20a3c48c8eb3114a22bc45188a92522448c061875b090e10dc389872900060292094c5f524fe07544474047808e24540948913000e0194479404791e6011c09888e6808f011c468860711e60a8c2fa812912261574450872523564c4400381e3105a242c35a890f19e6139c1f584c120dd04a6479819f0346144c0c785f501da001c48b84c524e6079c2b387530eba40c47f786d70262239c1518607263a4f0432d810508b22284094890e834723442af819f0bea1ee4450419f922a03b40038917098a45240cac1e7031d06160868962824b4b3c1978331138d017e72a818e80b7258403584530902063c02d90410c9a25a44b589f312ca0f9c1f8832f0c120d24261844129fa3e9c1a18c431c1a0acc77b405b832a259c3ec896100d6114c240818f019a0f5c326896912ca17a41f883f30882531c295805b229a0d0c19e804900be1c2470a90d90286399a02fc5ed0bd2114c2409191293a1b1c5a18053224e414c05f908d08c9016e220832f08a612042108fb5053606143c682fd00be016c6cd8e591dde3ec4041812503ca0dec876419588a6217c43e8ebb0f0106467409242831f226424188b7118601ac0c794932a3622f446280cd098a51fc2b190491195063e03588b7113222e446188c900ca312c56688bf06621114381418d83da3b6a0c5c7290bb903a60cc80e8819f062406741878b8a28a207dc5ff29b9028607d80a0830b03c485040b189a602c20c1c0a90bc505ce0a081ca82e3130c19994fc819b2904404896f02e20334537817305c205de0de85b1241a4bf40a08acd20c64bd4118815b17e60f8457b829882e7486c4b7417182e2114c0668a6e82e315fc4b740cd94fa25bc0b88a990906033454a83e9026228bc5308a8f0546183419984c5253a10f4463417187f629f44118d5d0c4225bc3c884830e460334a918a95280e2a3a066c0cd1532019454740cd98762872035c8bb01da0be40b88a250c1a04ac1518a5702e6292408683e91e8a10f4734806b0e421a6c36d872f091a196c0a8904b057e10d406682f309da3a620b9c16712be019c518417182ce04c451841679462001c52a802903c6210c0768a570bf63fdc0a084c514a1001e567800716c20a3c83189ba82af17948fe41459d8a05a2003c007165e055c0a28bf882af001c597813116c1001e4dd82b9016a2fe45b080ed000e019e22986a70d720f0c24181bd0bea18ec033816302b64402003c2b9159e2d8405a8bf90bea06f4241921b03d2293c31d90630a26104c5548249047a2fd47ee938b05d24eac2b386290c564c7c7898007109a147a0a2c4130a262d840a08bf528e206f44dd413f8cc21c443ac92bb065e130470f41338c1e24f2097c60909e504a698887c502c621c441082ec8243385c1b88e08823f29cc56f80e31b32483208cca73294504460f384e7252e0ada081cdef0c56385207cc10d066a4c9a07bc1fb000203d6797830281df217c2298fb281d735341b38d4281d305b47fa40e79d7e0d9c75c40d983ce2a2206ac7910eaa10cc94840cba3464c5466040c985ca04b2062c1ed0891030e0f393d68173345418340a5a7be43141ea843709790286161813a813f41744a8409d854625ea04ccd89042e3632001c4b3094e000c2e64097954e2822049c99111b502363bf8ee0810f058c2b3834b15ea08741bc80858a220bba036ce6328b101ae9548f4480cf05f4163803f81ba00fa032c141108501160fd80008087) (q (ReplayFast.packedGroup 6 0xccc03b808102fa054c0ae894326f641149d7415d920a06f424180770102058c0be407781624c7ca0e894b124224b41998105120a06f403b806f02ba1eb49e8811d1b06361c01a81e703610576490806f1286027c7d1937a8163252c4718905090606f40bd815327160204490806f12a24c644a1809f016224b438791aa81630ccc3a193ae80ef22cc03b87530e7a2484058810503da24140378951090606f49c5817b2632092c0a9894323564ebc49640b183da078c48280770eba1b5c45981bd27424c744784077929601bc4a881e3249e248403ac32f122901ce2068071845e4d84a1e808905da06842ca406f91c608d4459401580e201bc0ee806500de00540d1862280e301bc00a80710bfe21b2038c61f00dd00560ee87910ece057411b80150ece01c48f7806f108616c403287f080e31fb41d1921e802b1e4439f806f00e601dc11f8075002a210c0588876802b01dc0388141241a4bf4869823903da3b144168307002a0664658816f02d101d63c8873f0ece01bc1218075048a210a03ac07300ea21dc43f885d1fe6175c9454245847e1d9c8f792fd103e3b149d086fb0505090e2ad91ab028201bc42187ec847f00a4037423780de2204032889082bb077411b8791047e0574037884310fe08d43f6415d80de210c3b3807700ea48849cd920902ba158c79b8886847f01bc421881a846f1e443b381dd046e47bc39f807300ee08fc12181410b6221ec8f08acd10d5090e0ee8791046e1d9c8f781410fe108fe0378065103d08de3c88767028221fc11b92091e66221a0eec1dd101908de037807700ea43dc81141dd846e1e443b381dd288a20f48f7883a846f01bc30f85ff106d0776406883b00de20a4300810700e601dc02b861f0f221cfc01e883908c60fb441b406f83ba01bc3ef41dd80de08dc41f40b1a3c22192036c0b100250016044808b007a056c0af822f0c8a01b40ee80b1000901be037823700de08fc00484370bea0e8c87887bb021a413c3f5423f80de002422987e6846f0e8c665406f8fe606f403a806f112e209490188951016220c0f38235132a224a11ac157155101be241806f074620943db88470f7106160c2818e8467140c7c142318bda0fbc1f88cf2845b121c9368d948457332465f85ab199d089616f824e82ff05fc10b8234821337ec08482ec842b26bc109c057134d0776018855d09b608b40ee4033806636a4115410f821e07c2105c28f0a6107762a98c9d0aad03fe0ce80fe838f30e44bf8c6e835b073c68740ef88da24bc997841a8013071c240857f035a03bc0ee800908da0aec20d41dd8afe071c0d680ef090212e40db8a58835b15fc0e3848126ca1932004c57f038e12040ee905317fa00242fa80bb017a067468c949d035a480c8208fdd03da084c2a741c78afe414c08d820b245204ec09e8d15292a00b400d802f205602a405e84bd011e0d641f283071d1a42f42e38fcb0f660b2c0e3420b801207748298339042a082c1658135024a1104694420ba0a607740048215044a082c003422580c6002210ac3390236011c10a88a50872381448c8954842b4b3c0f3885b114908469e480a10be5016ea488f2f049d00262bf805b20a600240ee857f042a063c0c2811b12b604ac1088db2842b063c2bf81dd087a258a108d22901420baa0eec1dd14ee077452d818f042a299c086821114f61314668844700d508460ee821514ce063c08685f500d60ce45098211145a223a10ac1dd00d608548d58a7703ba089453d855d142508960ee8225019a296c19783d7042a14cc344856106b62a02112c215090a0774a8d8a12842b07744b24211888e0cc4702420b83ce357c27381110eb6176c1518729080e2ca20eec57f03a70be403188a6838f37446dc8db7204e52c209ac89d021a264a07bc39f03d9025e0f38333056e1b4c36a87590591024e6838306808b10bc5828fbe80873f9475b82e88013010c0e386310bd200246f8888d2436046a004c0930416033402181d3038e18c42f48d6120a6486c446811b001201145a288ef087a2cfa004ceb51e5e0022049c093012e079c02181c70c6217a490d888d03ba046c0f68dca812f010c31885e91ac201ac0c78097088e11044468a66812f2004a65925e8127001c02181d3038e18c42f48d61243622340ee811b0126532c92e4043812e010c0038d61160a074c0ee809395f607b41a485a501263b6a04bc0430416414c5a5820b03a6358482980f70199010e10590530086025c555820b0086414c04b901116aa074c31885eb019a079c8fe898b16a1025e0ee8d610c662c1482980430bea07b404b80f5026a3954184806b02fe17048014135a0a618cc0218d61160a07b404b85c702fe2a7a021c1c70652074c999875d0dae4c740f380428137026c0c74043841603341818135008640fc4ac420b8c6635848ab41fd86ba0d7c018821483cb0db476d41d38c6217a40e98481243619320eec5f51d66157c99881d5851e000a0e9d21b038e35844ec89e5137a10e44e6832d1be250cc7b841c783a6071c6b0921b2a55074e0e38631020a17a46b090532856107475d813b026e22b20e3cd6120a603d490d81d3038e18c408285e9000207ec2f0896283a7071c6b09053021a03dc0c741cba4f24eac10841c7820a18c42f485e120a6071c90d8992838f414c086833911d2) (ReplayFast.packedGroup 6 0x196c3bd83e708b216bc239827b20c626e2061c131016b06e406181570ab6157405a81411561055e0b380c3288a030c0b381b902ae05c20b3c1b901862ac40328006818707f40b389bf037207f40b380071896068c061879083fb06e40038c4b03461e443aa80ed180e07f49484167800e06e412d84c50bf6447c0b3425b8372001c62581a30b620a945f6805d05f108ee2b382008417405429d84d304b506e60dc8b6884031da455141b99386486c17081bd090602c4100851310b20a940a0920d25fa027c602906302be05dc60685671032060408e801d213a060c105823d0372356c3dc420184024bf46c0820116d2483410e8141180a01ac97e82a510b2027c1398007261e079c28685968403001c03581e7166e0a8c56b855f01da3034303820117de46b45ec83eb10ae04040ed8c05179213141f58e9284032b5c5b4855f04024d8c4e142018402179411d855f21e108ee17c8201054a2cdc30685e50be2121c28980b708f6223c6068007180a159c262906b06f221bc4e1420190b23b5424a818385d2060c26341fd83ce059a0b8c0070f72015a0b7c11b1db204946e5413f8556355a03cc2dd1e7a365c0008261039219ea038c07900e1032e06480cb027e05bc24182cb111e051408b861b0a4e54e20b7c26302de051455b853d156505be0a28aba827f032c04e816f027e3a045e9809d0522120c15e859f253205646bd80c11d4e0224290416f84020b2a09fc0cb028a0b0c1a38fd2801f375c00788a28197032c064c1450c360322065c057028a269a04ec09d028a04fc05b86170c2a17e431e80cb088a10ec0ee828907d605bc55d8b1d16de0a8c0b8416f847605ba065c16f047602740a2813f0c2e18542fc80cb028a2aec431870315ba2a8426e94188197389c55d95011579027630780b70c2a05bc0fe855b0bce16042a8881d0c2e1fdc7f282b302aa040409f80ed08560ce41a48f29205e3eb42758721270e02740658b3a83fb0acc3078615020204fc30b80ed20120d242158339205e3eac393925b03fa1d647e28f31266613ac04e42b38c1e02dc0aa86150202185c5a38c5f10ae29fa0b7c617059603b43078615020205bc05b8155027e17e4215809d059a53f415182b310b62d1a04ecb4d013a317a166c0b705960cc426893e10e424e1c47642cb828a041a131c145156904fe05b860f0c2e185409f810102aa2d04623885714e104fe30b8145027d03fe07f8306847717ac8fe423981fe0c120b7c4c30996322a07fd393016e06f40df816f0c9619247f480fe82df099c04f816e846f0a9411d416f82de42ba0ecc263065502360f6808c82e73f6c7f0845b1cfd05be17f816e828b186c0a2809f219d051605b81730caa07642c582cb0bd60bac1748449047208dc0a242cb9fd23a0a116c3c5224d076632a82cb03b20a3ca20855f045a371c18382371c3105ce05b82d302e60b32169c3d3283e0c8c9c9818321150b465268df2859b185430d8f9285970e4436e94a884e309c46f942c998361732156cce518cd0a265c78a7918b20a240f382ad182d0a266308289001210dc2298935186e0be4086868518b10ab61448009086e17d457e888f0aba27942429311186e4f5c627428998b20a240808c591086068c3c8875525220504630428983ce29e2112c0d7075e065c8e28288827f2e045ad813f17062c6c305861f0f221d5448f9332827f2ad41648b8717022d6c1128b89163618045b6861f0f2e041c2ae813e844b2ad41128b8b146a02dc5c08117170a0b245c38b5b24e61d6c3898b6d123e2dfc3f74225970218442fa82cb170a2ad42ae949321e2157416491fd045e17c4156822515be0ffa165c2c9170e2d6c262856728fe2db2164ca3518462e245c082c929e22e0a164c2c917122e0451a81e7156a1b745c590230f22076c3aa929117090b2682084370bea2e0433189a084bb2d6c51a806311ed033e0c4825d019e1abc05142c7890626720d1c2c70c46068c9f686230346187c2fe85ff288a2bf2163c62320461a34811861f0bfe2c0c3118a0f03450b0e1a381a284e709cc6d7920303320b1c1619278858f07646f19440858709cc6d785030abe0a3c901898519d206645294015802a0f7215fc0150ba90aee00a8cd681470054051429b802a1a0214ac0150ded0a2600a8686850b36ec03a42838936151a13ac33303ce025c2ec85db09ca4c543fe405b9d6a016a138d27d1251099e617800884cb068486142638c561c72128cbd305b5092e16d9404848b0024921424388a6002211fc00927b908dea768306845b163414485ca80e701cc08b802483bb03b40d8cbf103622a2c0ee8c810c461e443aa8c7703ce4a4463e8065174107765d08c77151625140d8800903ce2bac2298c40836325142208c5682df185430b80f506060c149c9860f037a06dc68a8e530a523da44cd8843132d05765e78063124d056e0a6818e8163056c183817b02fa499c176409f97a64b9495e882f241a05043e6818317e501de5028a010ace281a03ac8b300df24844a5807500de058c037890500ee4cf40588115037a120c0be920f20c501be0378905037a120c4908943013e05740be8081074a1c2c39e893b045a3f8a0aec06f129625440a9815d26821d020aec06f128624844a88ff307da24ea03bc0b1020a252c48281bd090624840378951125a))))) (q (q (q (ReplayFast.packedGroup 6 0x3564eb844517a204a2052c03910860514003855d141e43c402789fb0bf6275c82c89ca809f035401c80a5001210dc02780fb000e114c0ab88eb124e24c4151860d07d22364554894111f224fa0abc0a50012114c003815700c629a20abc039014a013c004843701f6001c0ab8aa902b228ac53a8a8512560a8c30688f915050566031800682af001c0318a1481ff1c7400340fb814a04c406a40d986ba2c147f340d59472001c03188fa816b0fa40c58f44814b029406a8ab8814b00e405a80a501aa036408381a30f221d5407d863d03ba2e645cd8ae316e103ee06a8b9d014a06c406a80d9020e068c3c98b991736159c152820081b3036401c855d0f72013a06cc03701ab03ec05280d901aa019454240fb814a03640a281b10bf6001c07d80d503ce494c1978c1e81ab210c06a81a281f7029403280d881db00e43dc40eb8cea0a6a06cc039014a05140d8804f090606f406c8aa918e251c47598c7281b31954052cc7501b22e7c6108c75000e0cbc58480eb18fe0f5c052877d256609ec0408ce318f6159c07f81b081d700e458480b58b3e013a057d063037a0a9490692fd20ea20640af817715d901ae198800680d315bc080405987ae001a027c04f13e2269445489670012001c4f681e7086e2bac229815c809f27b44d2814500ca06c44f785fb098a447c4b340438572084a01cc059009e010c05a803900d212a46904069809e01a401cc039016a18d41648b6280d3010c02784a900d5013e00380430bee0ce4034804f06e20d9c2548d46809f001c2fb833900d2010c254804e808717dc003950f00860ce4034c22306e60db469d404380d2543c021805900d717dc19c8d41000e01ac8868c9b1a1901ae0ab8d5880d3543c00380b50bee348419c80ec80b317d42fb829e8087010c01c80b50c6a17345b18c1b000e17d42fb84551955013e69d836b1a7d010e31b922280770dd40034039816a17d402c85f500d6013c02180af01d600ec01c85311aa900e605a8cdb0c6a07b458c81c3003a3b1406684e90c6e17dc07d815900d200e408e8cbd0b0a08ac1468501198d0566333866f21021b2c0ff828104b233fa07dc5f50a6253ea035c0af0bea01ac05a80fa80b314c4691404f81d602d40b381d103e2013c02c8d1f1a36048e1b8800680b3016405785f500d70864035405982ce434c07581d103e2013c02180af019a01642fb812306aa34fa091c4e90b56048c6a18d051a8a0a342808d3a824713a409186670cd21bcc33a81f922aa32dc65c8501195d016605a8d1f1952346c02c812281f75444691403b8bea02bc01d806b8a62344201dc0430bea02bc07d80cd035600ec27480eb29f242043338f5f02b214c46aa806b024643fc6a141ab89d202bc0758ceb19ee0a342d58cf519f6140467e40fb81f6086c10c8cea81f702d467682171a01010e05780eb016a17d42948d231aaa344410c80cd0b56010c6ad40af81d602d42fa863503ee02bc29492791a46355407d8cfb049e086c3bf8a1d1432285c2d5838081f702d431a81cf01f5056607585f50a625432057c5f5015e03ac29881b8815f06ac07585090a2a35546ad85ab019a086c6998cfb29f602bc0d681591a8632dc69b8cdd0736064c15d41b9aa1a001a0d5c0b51a46142405a80eb1a3e34740b8c36b000d01ae67d80b50bea18d412a806b006d03ae0758167816a17d42fb85311a4633ec10d953506aa350a076c0b506e6346a075c0ed01d5056605a8635039e0b14a4880fb963207b2075c0072a2203ac1e080f9905a0d62076c04f0bee446a061ca710666298a05ac0c3016a03e2061c0f901da40542fa85f70a6214b40ac87c903da030c19c80fb194e1dfc0148c5c81f7001c2fa85f715b62b9c5708ae501f62b72076c0070bee059c0768339213503b60b380070bea17dc1b580ec82cf02d400385f50bee35341b68e5a82af0dcc6a140f98bea17dc14f8e5a818717d429685f7018633dc07c850921fe342c69f821706a903e600385f50bee351c076c36d08aa354a061c0070bea17dc1b5837106ea030c22a8d48818717d42fb9536816b17d43e3406b8caa1dfa023d2bb000d010e6aa80072a1a44dc1b88d42800f02d40618009008e114c21b8043026201ac003898f136a357c07c4043816a010c665400783ce001a061c2c70086451c05a40678b3a3cea021c0070086019c5584085835615ca033c043166615740218b65016a18e4a8d85130ace019c021806b03ce165c818821d133a0de41be808516bd019e5ac8043816a002402180670aba2f14003806b08a62f54061804680cf01ac00380b500122b1c05a845300ce2b24061c10d04e9010e06180b50c72055c289951b000e03b40f68a0d00861494a02804702ce0bfc0b88dd3028602e471b417183c202d20b3c6392a3607b42fa83070c7205c2021c0b50012030c0ab851300d618e4a8d81ed000e28340b3862b01da17d40238043060e05c62388ee91ace3c2ca4a8578808702d4004862b00d60bfc0218eca82cf3b8407a85c31ca903b60768ad882af055c03580c3016a002421b80ed000e2ce40f392730eba1b5c4e2931d020a1f3c0b381dd27ae114c5ed4167837a4c620abc0070ace030c035815703ce165c818821d06f22c9c1be8b2d010a263a0abc06b0546181c26285670c72079c939903127e21d4c3aa8379090e) (ReplayFast.packedGroup 6 0xf3418f931f006200ac090807d001e1f4418380a500423c4c2af855d1be64e6426a407d80be0064195915b063e073c8b0405fa1b200bc12c40198c56114c00c81d922b62f346dd925d031e20b496781e71db20dc476e40198946114c00681d9202a456c1e6831f001f21bc98f845f02f500360068007003202840ec807d001a430c255849b093a114c007915b22d200c400f931f00be07ac0b683db2091017e00684532186456c98f801f0062127424d916922c201f4255800f0c5614246dd81ef00bd01f605090c30032003400381d900fa00ac8ad407d833e430c24e849b0182036c050800d095600640038453001e07648ad802f263e01f40bc8021001a114c86180a10032001c0ec915b263e003c315897d24b9028600684530671008608d897d02410066307825b001b08fc0108e1b024e40440108bd30c1e003436381390142006c0ee400d8156038c8618e1b17a60064241800d095a06ec07280f982fe001a072d04927d2140c072400d81c6412480880210032002400780b7097e0034467821f16860c6411540219c36183c010826f13d5008607c80e3001e002414b901105b62f4c00c8021000d03e6808800901c60b6c5e980191c36183c82082910322001c4f580a721c60f8c11b80e593a2081c9664021a022002416d8e1b046e0b04010852a81c7003c0048a0a81bf3bac1b68eee8157003c004897680fb02dc13294e11bc100660f6800fa092037c03e84a5093a121c05580191c3616ec00780b7009e20b476281390a56163c62180e302d24d94446824e81c7029475382411bf5037e00c8009257a4f72055c07d095a430a03ec0ab0032003c416915b00f902ae00780191886029a00cc60f04b6006201cd2cf024a42dc8f287e51f850066007801912660f4c07c401988a6099c003400f8156114c01c801901b6038c06f80ad0152183c072893323aa40540fc835922d24c7c007848319a5003e0038453026618ac0074133816e013c09093b7024a163c72e826281cb02ac00380390032114c0718266815700e400c80e301be02b4055893323aa09da055c4bf09020d8200cc039033e183c00c80092022386c871829d04a241041488d85194227ac053c221000d006601c860f0032128c3254019a7d2001c22980a7003200ac1ac833b03b212a41f285bf22f9029e0cf860f01823354168940f14da2b7a01cc0a70c1e093401c864b016e1274141403980720f8c0728e1b2022002405482db02660a94010c60f209213e42818021261d00e607280ab116a029c5df803881cb183c07284ab0c950396053860f04b60392131c8af1156229441888a2849f046c5a188af1156229489188a2814f098c05386390902093c14090110012183c93c859b05b50a0682083d306721fe413bc0071c360884137c5012091099e19c81d884c7029c25190c284c3001c00f8259a2b60762053c0a7000e114c307825906721b744f581d904b712a43254259916a029c12d84530c1e098452682630976126c19c800703b245a400381d90c1e07e49db811b0c1e096428083db02d9098e1338ad284c312a406e89dd07c9096e22980d501120ce412d84a92185096e3078a4d04b2091c8244259800e14ac4f5832a814f22d400490112186127424d82590156029c64482da814f096c06a80a684b722d405b860f2186127424d8fe904b335f4a7980c0846f3d7476341918012183c0c84039849a08fc5e980b70c1e01f424d854701ca129c0e892fd026641247f5803880fb01f48be41db83560d0a043c087156e157c07689a2810f268c5c68237172213145c98b6f146e076c939877b0ea61d9412c8b970ace021c29b8833009d096611b8b91171a2e4c939875b0e262dbc05b8007009e0df46774237956e524c11b8b9483b71d540ed853f051108de30d803d171a08dc12e885503461e449be8b6e846f2e3412c81071722068c3c88755046e4a4212cc9a3090a084c55b41db83b62e540f3875525222e4455b94931345076e0f3875525222e4455b81db045e045c2ae9459172625cc2b1944904f616e212ac0b7009d08de0f38a36807300e411b421180720842115c03904ed07a601c81e8844700e4377421580723542109c039111d080601c901a83ff00e41374021807200820fec0390cc507e601c839283ef00e442841f18072143a0f0c039054d077601c916283af00e463641d180723aca0e7c03926d1070e01c86fe837300e48d441b18072460a0d6c039229d06ae01c90e6834f00e4801418b807217ca0b3c60d0ba10576a5a813907e6107a0abd38515dd03ee0038b211ff64d4a052c0390c7500f601e8095800e029407d815715660cbc9b7861d0f221d5404a41578896233a07dc039007a015c0528aa9020d025604a84e6807b029455d8039007a029458f8043090a186c2cf8b8d1fda0b8c47e812b204100f605280070c36032c0838b81042a2aec222803d01f6013c3c887230d4a2dca094c03d009d03ee8288cb4814b195401c80a5090606f430d80fb20461e443678eb302ae04140ae94710252075a0aec039020a2aa442181291691055e01c8483037a069c8e0412988664c7207dc0a51086051400380d5192230a40a28843169e18041eb924904f6433484440d58072167a052c843028a27ec05280070072210c4fa90230f221e5c33080d50902272c15a8eb313ed)) (q (ReplayFast.packedGroup 6 0x8a49a2859304f10046008806d01890046008805700da00a44fd401180da004401489f4802301b4014801113ee408c3c78fef0f2e19842fd806d006a186c92593c7275a159c445827f04fa0ebc0cb803105ee0ae484a804280631b94051401180da00a40e88011007a269c0e88031274101b6036806f007a003c94780ae81075044027406f80ae00a45d585fb00da041c0d1878f1fde1e5c33082b9005200d45d28ba7278e4eb4445924b04fa0892036c48303a2017601486551575015e06482ca806b00d40148968806b00a451d800f0ca900a604a81a30f221d5402b808303c600a404a81a300da017401a82310f1e0f9c03784c518a501be15780870bfe196a02ec03d0132068c3c8875500da023c224806f0142045408980c325e60ca4960933300b9030e30d8099011e112403680a105ca044c08a803500ae359411180d50a4e001c1978f74814301bc050806d011e112404c81a30f221d54a6b83292582314a055ca23000d02860d187910eaa139c194806d252202641028ae913550266014808f80ae068c3c8875503c6020e2738065865e001a02ec2231759015e03680570106121404c808f00da0fbc02785f100ca015c42181a30f221d540a2802903c64a4460c805d1861026602b88430ffe00a2032c06500ad023e08780288107015c42181a30f221d5422481e3252201944e7407d90f2013a02bc05700fa041c0d182a50f221e4c3b38083098a08ec1938b7a81072dd403ec0350aba46b4036405780da00d403e80570892068c0f187910eaa4a444298b7700ca30b203ec06d006a01f45bb8acd108501f603686fb006901b604a806d00df511401a406d8106068c047806d00de1e4c1528b7516ee08ec03e408383461e443aa808303c601b404790b103461e443aa9291006a51145ba408f80da0972041c03501aa112203ec0cb04ba2dec037c1a3039a1e42036c0070052078c03281a30f22508c198875525223e84a114069a43e013a031c473009d00d632a8034806f390402740358c3625dc2418035006e312a01ac977006a032c56285fb156a068c3c8875500c6008c55f84c525824a441fe878480c725dc241861b006d00d601e800712ee2adc21f80230fba013c01a80ed241a100c6d7854525c900d65629023156e0174152803c804f0cb4003400fa0c6003c12480ec801f120c94781bd162605f42678431001e04e4013803d048614c4170905700dd009e267928f02ed003e0de938b1626047400e8063001e1b7c789400f80d20d54241938b263e21340de8007067207a400789e1042e0002007c06906aa120c9c5931f00c60024426928f099e06f40be84311626001c19c800f023a00d40f4862b01ce3b2c04c8271004e031c1d482031f3a020c135818901d501a694784cf090606f40be84311626018c004813927164c7c42680070672003c254811d006a01a431580e71f3a06246ce8e5d10cd01a675089ff1ee64d549da4063890606f40f480290672133c0be806f0a6210ac72e80632451017e0f18029005a079c061403783ee00da016c9f900be2ea200bc02d002d017e8678ba900c6120c05285b11752120c442804f00da323c0fb805f1916309c31e92fd241a0a945138d8102a608741398ff9261e01a2036c5a902821582031c4831436029202fc48303ee2ea44428c93037a03b42b0820d1ca60c1a020d319009d00e60af822f00da004c2aa804109a6522a018c55f03a900ae0388208803300ac0f38007065e139c3ac879700320db4311806300623bc419c845300e900c601581e7000e0cbc27387590f2e00641b6862300c600c476c862b00e900c619c802b08a600ac19c8411035a14c2017c4fd0a0e062a015c00700320db4030806303ce0cbc01780df1e0a00c47638ed3229a08cc7838b6b1dca0eec01584e9007214c42d482bf1e0612b40678e8a807313a419c800706da4104a4e83890d8e3bfc719819323b6318c354909f0f3a3c0c2568dad1d1500ae003852d0012459200cc00700c6079c19784e70eb61c0401783d51dd63bec1bb914d086e00c476887cb0072020400c852d187a00ac46e4039800e0cbc1ea92b28063171c08c80090a61006619c800700c2018c13d87cb0a063bf47718031003214c2018c25f06720fec21b861b208252741c486c71de638c41db8193052a028c39b86af089e109477c84ad1c1e3a22017d4cb23223bc47db85091d9e0864761402b89d2532c0f3802b03ca3b7a015c1e7065e037c19c84e90012321416d862d259200662e091ac801f076400c800e80433dcc7b6845b1cd9006631286291641003e80a800f097618e495f8453001a00641ae90d52396008431585250236497460890b7024a06a40d74021801e12ec31c92bf08a600342e4811b0242304485b8125035e159c7e24019837200bc00792bf08a62f3400f802b097611ec0278639001a006405680bd06ae082ca708109043a0084315925d2a563044967812512ea42da010ce450242275401c4019805e0c7c19088030276003c95f8453179a007c01584bb06be0064a70803102421f441838df3004100c631583051b7646640c7816f03ce23f200cc639005e0c7c190880302762f3400f80a9034a023c17380190c56142429283051b762b7c0c7879b1ca90066010882d04a5003e229800d0946017c00c8b21065618a48b0901522b6) (q (ReplayFast.packedGroup 6 0x244007801d012709d40374091801e0472046c52902020234008810102f2481c05087530ebe038c35180c9015e152a046c56301224b94170808c8123041c2b480e48017035c05c800b036e0c1c0cf8091012502e697e81630a95002e03a801d05c207b40bc8dcb20f238b405c81bd001502e603a808f02560252049c1b7012502460d884ba80cf0774013840880ab39340f58e4880631ad437a4025800e37b200ec01d00aa00944be8055003a05bc00484b1001a30440018c3b035e0ce496790b700ce159c96086890eaa01643bd85af04f604c409a80b90c0e0a8c1a89431021610a44e44025804a000c018406780d601944e34031803a01544be402580aa00744be801d00aa05bc0988135030a003400480312a5627540fd8307060a0094797862b00cd00c602a801d02de00346088131026a06bc0c287bd0c224b3c048914701ae036c85b852309a6004c0188591105a35aa06dc567098a3cfc3aa877b099102460b7800d182218e42ae90b70ace131479f87530eaa3fbc3bd93c120be16b200ec105026e036c00781bd090605ec28c938b0976037435383050122537c00e801b027a0b6431581391c463c4c0b6413d81b6015484c40db820a4e2c09e80db242104f60828137037a120c0bd800f27160c1c40c936d053206840b182e9212e073209bc105026e418c14581bd090605ec6bc86b9086e0a4c007938b14d602440fe8261002104de24181bd097606c48314055820a090c02a801100ea04dc0de8221086e07f209bc0550486000c2a540558902083402a84bb020a06fc1118243012a0454a4e8119026e0314105854a826f083402a8105037e090c95e813d031101561218075020a06fc1118115090206dc02a8d2b02ba076202ac1b70486083403a8105037e088c08a8055257a04f409b81d9896a080202ac20d036e090c03a8105037e088c04a81d9022a120410f841b096a015411480371b0208060a3805902310156121807526363e2409e813902e20aa402a8f7d040214ba10fc03d081608a47c6420d820a087c12181bf044602540628115041a152a111c243090206f40bd8d810311087e0df8243020a027c03a9495026e12ac6dd41bf8902088c0df81bd036e087c11584ab0f9a03bc176422b84861b9c0828223043e08c42b18243037a08cc1154231890200f4118841e8467025406292ff0f4d08ae03a809503b2158c119822b007908ce03a8105012a07642b18481083e08ac118c48104060f2c052854324a108ae04a80c504520fb4399812b011d08960908567019d088e082824300ea08941114229812a1224062422584861aec17042238a622a92110c481097e12e4a578b42843f088412181bd043e152a110c24325ca0b8210fc1bd048604540828095018a083608c820b8486283c02b84811906016401e841f00220ca434442079f12116c7374205827e003c08a42038266018a0a1c1e7002102ae01e813308350216121808480ab01540558f8f03d646447bf40ab8286424202acf8b007605c47c78f7f160a015425491b5015501560f78055028640547558f7f096a05c47c5405580aa3aac0f781438ae6105403a814b1be901567c88f85096207bc2b9840b082a01d40318df508b6050c73880551ca107be22a85710c5d001e1b3800683d70db4003406180c2001a0f2c373000d0776223800683b3110400341d58692001a0e6c4570941071e22b83f8809f11d402741b388ee013a0d4c479009d05960b2804e834b0e1c02741a3892a013a0cfc499009d065e24f804e82c7058c027419187ea013a0aac47f009d04ce23e804e81af11ec02740af828202ba00ac0d7002904260238e8280e7011c03940b1836602c200ac3b10029039e8128e3e8063157411786451a261c94018865d1ecd030e0f380c2816f3a8c3158ebc813b039c0034045808a001a02fc1fb011d011e00680470266003402f40478212064404e800d002202dc0278057098a0df40aa81970c8e121c22e87410eae011a0cbc00d016e013c02b837d0022158c2c38af5032e04020c8c0b7009e003400881910ac6161c2c0810100ae0df457a81978ed21d5c6608006832319248d6855b000e003430a81010bd602dc02780570022131466087530eca486494541098b02266404e86488197042406782750195017e2af80ed02c2000e147855f2406000c052402d8022165c02f934880230044016408d802202320c4c011050901de008807680eb004403a417f8022071a080c011020105e6008877e82ef00445c44155802205520b7c01115a105a6008869682c300444d74145802231aa09fc011177104ee0088b3a82670044573412780223072092c01116f104860088c32823b00444b841198022274a08ac0111409044e0088b228213004454d410780222c52075c011158503960088b1681c7004441340df80222eea069c011193d033e0088c348197004462640c980222ab2063c01116a503160088a068187004453140a380222c02050c011143d02660088a42812b00444f4408f8022266a037c01113bd01b6170823880af0044500848300da074402b406d80222c4202ed4030181015e00880ed176a003c2b0405182c2013a01ec3ef009d0046008803d288a0172021c0d3019d00d68b984d3105a33cc11780131a2615740188b19027e11a4052403180a237ca014c55d09a6) (ReplayFast.packedGroup 6 0x18ac0f68035002e00c477840358046055a005c01d0015005e0028009000618ac16c80231ba6046ca4281bd1acd002e00b800f000a002421b8035002e002c58687270eb2000c16c80570546256c009899680af00140048437006a005c0058b0d0e561b5c39086d9056e001400180230236002431582d90c52015c02e895b016a04ac26082111b690176002800305b2002421b92b9132e085c0b3400b8bb60fa40058057800a002421b89652572278a005c3eb07ce055400580690aba058c0589403161606a406481a5018100d600b818f0046003c02b88aa802f0014004800305b210dc00b818f119a0a8c95c88da802f00140048003001a0b64314802302b225645098a09144206f424180b500da13040b1817b03ae4f4a001c01d006a000c90d80230236005c02e8ded03aa25aa02ecb05299637ac0918dee8007000c90d81d2806b001490d801702b204c407a8a5f0001000e90d8035019a000c4ac4035a436008c0c2811b002e16a42958df4802f0014a02801700ba033200bc017003a00d490d80230236017c03583391bd5017e002818f2436008c08d8131003a3f1c4848daa806b005c90d8968802f00d4002813103ce486c01189d7132e278c00b88aa806b00d4002801d254a08e490d80230236372c0f68869004a14040ac94591bee40d44a34035800a0074098921b001210dc01180350eb61d7439486d7263a0adc2ed8404806b001400e921b001210dc01192730026139c032811b1b9607b401a8c0e80bb486c0ac88b080b700c47b74057914a09d4451402b80563ee40038fce80a31fd409180748057048c0b88faa8047090c0024017800a04ac0048437021a39a434d91eb02a1004e32192b88023001400684bf293a011a002c0050055002e03d8050800b018c03780110016000c00780170a62001403e81c505c203ea002cca10009002e005801180de01745078057001e000c0458023002e004426280c500b6048402f87410025016e2308c8300b61ea2045c0a3001e025202fc0d3028a505c06340399ee2001c7bd402380c6017405c810100ba00e40118017023a00440a1805f082d01be045802b003a00e4037808f023a0a8c08c80970021022e015801700b901de013902c8047022c011406d887a20ac3d140238056008c08a4013a7ee261c02b837909a6004a015c02b02c1018e03180eb013e01b2031c0af002e01b2016c12302e23daa012c0251bd5005e09880230282005c04f816f00ae483410e80030059005e0988023013e5474002920d25fa005c2d9807900c5005e97e81310046027ca8e8005241a01dca56801b0902005a03bc19900c70c1c11e91ac800b02bc031816505da000c117821d000a047402b8011028601dc2cb4063815e018c1438227241a42ba031c0af01ae018c109805700221314001801d000a0234906821d0306068c016803d04060de48f187690eae4b042708065018500b600880cb005a159c11280930199023603180cf012208f41744063815e000c06b808d042617c42f585ef054a037c6f981ff0346018c97d941481bf0a94067d0af015d03260d493bf009d02e600280c4815f00140b040999ec6001c7b2408b8006017203fc343083101e60cc94ac80eb39f47ef845b1fb101ce72581491f0d01c67b780071ef1017601c854a80a301fc0d44047897240940e64039800a03ac011c0050046038c05790ce8047120c05881bd000a038c0fb8011004610dc0734033a6ca013a015c0eb000b0014096800500da00cc015823d01d900ae0158005007201440238163276e0baa023c04700ba193c30a80b9020101760088487098a044c092808705460df43068d7680a3004401584c50066087429c87690eae49cc04c4039802200ac262856300a200e40b1405b827613c40934051802200ac0198563044e4e4c299800505d617c42f5864b021201440aa81a9032e02949ce9367048e0904839906d05c6140c02e4051898a00e608981252a32021a019c2e90bd60bb40b18153002200ac26280050c961924243856301c900ae002804700ae157408b802b288a08bc038805b0a5249f40398078800b003c01981630116003c01c803302c6054c24180d50022014417493ab0be20a84152817f00ea015c087800480eb13143b7874101bd0146019816302a60354008821d045e015c26280510eda1dac3a287ab1fe6049c0678461024100e60198163001e00e48fe805700ea0044262803302c6054c00780d5020e1564092407587d6097201cc03302c6003c064803302c6054c00780d500ea1d0408580570aba00e41bc91e104b9042e3a0800f01bf3fcc0924075854a003c008807500ae131406f40758da20a84019800f01aa00140f182b702ee043403a40058aba4e4c002820881bf037ca0981128067003c06a801100660bb497e82eb043a08bc1508057098a01443b4817f0ede022e1f6808680bb395404c40518a724a2c1124033a726120c019817d09060bb417582270be235ec0d1804e80674e4c241808b011200cc0d1819f00b900ce028804f032200ca083c2050ace037a072d4290249036e1038f8081930fac0bb40b98aca04fa050c16302aa06ca048c0d701490236046800f02320044046809102020284507805701720df40f390310aca081205cca0f001e14a400e825502d2167470e81430f1a3c2a050c011011a)))) (q (q (ReplayFast.packedGroup 6 0x142479682691f6a03441d884e904f6022c8078f4300523e640e493671f621af429a86c5055a194c37582f50af900ce0008021000e01fc8ad84b680430004003803300fe1204070808f095a495c893822d293a02cc005810f03c21c1c07a802f09be014c210802114d500ce003808f0672031411684ad07aa00cc0318001001a023c03f8035006e00e40ee805b013e08d40578689014500e60ac8b07013d00de006818f00620774583403580020034047807f217608d405e80351522063c54681dd0ace3f0201ac159016100ce003808f0226449a003c125096a000409280db095612c40199015010a0ce400380fd054a06e40fc811302be058c0e380650b3500ce0428339003500b6024805280570ce406683551fa10096280822d003500860838d2b07e21f04029401f8016000200dc001014e01fc01540018036360497e80008037000406f81f4802b3f247eb845b1cf1001e02881b280034fcc000400582aa0742000c0010096001c08d801b002a063c00f80051b95007e4168339004a37ac7fd8123006d0056000804b000e046c00d8dab003e264c00a8deb00d6023200fc12b00d1006e000804b0232001e00380158002012c19c4007801a03b400d80010096001c01b80ff005a405401984ab036a028401a801506b20d7c00f81ef0a1220b460d8e55241e375c0ac81231f7a248a00ac0ff202a02fc1e780f1000212ac01b81231c8e3d240108f77032603a46eb8014806b048c7b140338906003495f804102f60f340d081cc800f03b400d80010906012c25484b5024200cc003809880673fec1e0801f263e00fc0c040078002003401a8159000e3d2c7be804300d2123404f4007800e3d247b983b9008500b6000804b263e00cc016835d06b2036c09381ef0a1202fc05680b909f604b472a4033867e000200dc033003600da019c001031e003401884a9096a07cc72780690c7e03b424486950142017c1e285b70a8642fa00dc00d00620004025939300664f0c98f8dc50036013401c802d079a0f3c1aa8fbc806700040c7800d0062120c6dd84ab263601a4244803280730004025931f1c7a0d64016400180e204eca65811d0072039c0798001095a525404d8055026e013c2138068809f01c400084ad01ce0474a4a809b007203cc09d94cb1e96086c0c64001807204ec000806903aa0452000c06900e204eca658f7d1ef601f42f4811d0002109406b84891c9212cc914804e81e7171c0454071827604e201cc13b026a00dca65803900e203cc0e84071827614ac0734039826200e2000c13b020201c40808031000204740e54001800207ec08e80728277036c03e4139826a00da09bcc3f1d6a3d3206bc4870912035c25c4135826a05c4582803b1ef504d601d81231ee104c60f581e51ed503e607c8056825f0774777412581b60392017c2c1005d019616081f0802f0494032833f006e049403f804b025e005c7dc412f824a012c1aa8125006e01fc7dc412580ca04bc01b81250262008c0538135001504c6a1280a702364c7c2419195096d04be01b80db02620424005812f026b0a940ed412f8902029c09784188263509405381310c7212dc98f915a826303b408d412f879a17c40fc40c580c601ac01380c4825b075c91c400583ce02c2001c00304960012042c0850009049ea02800481d3000c074411f8006047a029c0050006014a092c003190904860018186823b280c002411980061f4208bc003153904560018abc8227000c430400d801a0012087c00315e1042e00191ba82131c2400241078bc20012081c00307090406808800481fb00140018c6881f7000c40a40f5a6ae0012078c003038503ae820800481cf18cc00240e58c5a0012071c6270009037e309800481b7184400240d980062632069c0031351033e00189b08197000c51d40c980062dd2063c00316ed03160018b728187000c4d340c1800626b205ec003174d02e6001829c816f000c0e040b5800623d2058c00311f902be00189028147000c480409f8006241a04ec003147d025e00189aa812b000c47f409380062e8a048c003175d023e2928004811b000c58f408b80060a5a043c003147901fe315800480fb18c4002407b80062b0203ac003156501ce0018b2480e3000c5d9406f800628ca036c00312b901a6001808680cb001470b810300ca07ac7054065800a385c03280370c5601a424091b5096d01a619c8065800a385c08181e51c05018e001825c80bf058c176403382c600ca02ec481007a01fc05540578006282a01bc0371f0e015c0f58f7880af015c01b8f8703ca2c147b74057800a358401bc04b006e015a025c453000900de025814700e600dc80a833f00e100de00280371d4a012c0a3807302ea114c255812f01b606ca025c005006e3a940cd8d81286e04e46f780fd029a3e1c22980371d4a12ac258804f01b640548158070806f053c0a5851b1f0e37bc02580f101fe436480a8d81296a036c05e8037263e0d6202dc003119d015e19c805a806b001421b809d0c5602dc0038ea08063000c52240238902036200ec00312ed003e0018861033a0732005c00305b5002612280048007001400180090c56008c00e83390016003c08d803106aa3822018c0050006008c005800f02360ce400e80090c56382400bc1590061002e00280230672007400580030012) (ReplayFast.packedGroup 5 0x434158898b2152028c1f581288027042c0114005806e03640068023004200dc26180130562045c29f8073000a1d6430183eb0f05008e01081e70a7e1d6c3ae87290dae0adc2ed806b080d00860c781dd021a130c668806e8017003c075800a803f12bc0e840158b52004e27480118a560022005c057003e00040068031031e033400581e300c601bc086806700b21c9c00b8661023e19149d6809c8017015c005800d0061002e004806d046a002c003818f0002120c00781e900220ce41aa812e8017007c04380cb0a2e0272004c0010012018c05880b5032a42c43ad872900d203ec03b40098002002408680628013002406680bd0002018c13a80c68013000400f80df01ca018c034843d00163d1439387210eb21c447f7873d002600240ac8056802701b400980c2801301a4000823500c6002406482a508c2020a004c48300b2009c00b83a7096a0204052928502a64fec00440118002018a005c00d02b200c2004c16302aa05f2000c085001e003400880010012038401280ab0376002a004c011000200240078011000202a40068481008e02aa008c01f054a003c00a8023042a001c0104001801e120400091ab005200ac016801b08321704008803c805b007c152801503b500ae00f82a5001e120400a8421030206ac24b4029800246ac00f800f0902001c17d80f70a5607440d680f88003007c152801500560b3c0008007016e040c0cd95268003007c152851d000200340078481021e011c077803d005206a2000c02b059e007c1528015001e02ec16b820f01d600045fd949d003500ae01592fd003d0026006800f090202a405694c9039a00f4446800900421adc06e91ab02c64a12015c00f0902106c1f980ab01de01e425c401189020042014c133007a003c20c831700b9009600380230012006a010c481009612fa000c02f000100560718000801f01fc000400b801e0422004c40f0902001c0ef864d02d606a400484ad034e002c2e0852a801705cc0f5801480130004003804501c6103c1a1831b03160a94004400780020084003834317f6073c00540078002001c010914d194201fc0128481083600b473240218002001c03f80250902008420c80a707e200ca012c0010042001c047807f09d20ce401280a70a1203140158039006a00fc045900f04da095c014936700763eec7cb8f411f5e072435e8535076e1b143ba82ad0dd601842be82f50ca500fe01d8f54807300ec795403780020ae400540358056008401d821902b6005a015c001018a001c03f80210672029c284808f004a3cb401a802b04323d5a01ac001000e023c19c8025018a01fc7e08021014e)) (q (ReplayFast.packedGroup 3 0x158c69880a5001e31249ef8155019d003e0768096800b0044001c0010026018c002800300120244063800f0016001c13a80c1020a120c25f902503020f94044807a80070004001801b003a00540758119003e005a00dc01303fa000403180050035000e0008063000a000c00dc43703ba03ac04a400380020f5419c801303fa00742af801501b6023c00185c9054a16240fc801a802b00140694013816200140498013001205640054013a17603540614005800a004c010801501aa02f2008c5a90021008600280c2802742ec002c00100c600340028023021a027a002c023021a016c0098005004600840f382a50c06) (q (ReplayFast.packedGroup 2 0x1c0069379022100360008063021a02d2003c0010026000c031800d00d616a400480050016079c273875b0e2601641ce83792566020413a81050f121dec00385ad0ac634c400786390302025c62480ce801f000400280130006018c006806b0b52002400581e709ce1d6c3898059073a0de43c4877b0b5a) (ReplayFast.packedGroup 1 0x801300c6000c2d4800900d60ce4002800b03ce001c0f6807500b2006477640078002004c00185a90012018c03580050016079c273875b0e52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32774 : (runProg 6 (evenMask 217) (s32774,get4 s32774 0) p32774).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h52 h64 h68 h76 h84 h90 h93 h95 h100 h102 h107 h112 h114 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32774 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4154 u84 84) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z941 u3 3),(R Z5052 u14 14),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z2151,(R Z5701 u100 100),Z2151,Z2151⟩,⟨(R u57 Z3022 57),Z7146,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z247,(R Z4683 u114 114),Z247,Z247⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5164 u84 84) u107 107),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z5837,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3384,Z7398,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4834 u32 32) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1653 u94 94) u95 95),(R (R Z5283 u22 22) u107 107),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨Z2645,Z6406,Z2645,Z2645⟩,⟨Z3658,Z7557,Z3658,Z3658⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4929 u14 14) u22 22),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1894,(R (R Z5611 u32 32) u114 114),Z1894,Z1894⟩,⟨Z2853,Z6926,Z2853,Z2853⟩,⟨Z3830,(R Z7754 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4243 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1046 u22 22),(R (R Z5072 u22 22) u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2188,(R Z5730 u102 102),Z2188,Z2188⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7192 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4739 u14 14) u76 76) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,(R (R Z5211 u22 22) u102 102),Z1235,Z1235⟩,⟨(R Z2453 u107 107),Z6030,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3445,(R Z7445 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4857 u76 76) u102 102),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1701 65),(R Z5439 u32 32),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2664,Z6518,Z2664,Z2664⟩,⟨Z3707,(R Z7593 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4981 u14 14) u32 32),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1947 u54 54),(R Z5631 u32 32),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2874,Z7018,Z2874,Z2874⟩,⟨Z3875,(R (R Z7780 u52 52) u95 95),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4467 u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1109,(R (R Z5124 u32 32) u84 84),Z1109,Z1109⟩,⟨Z2251,Z5767,Z2251,Z2251⟩,⟨(R (R Z3232 u61 61) u64 64),Z7241,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4760 u76 76) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1369,(R (R Z5244 u22 22) u32 32),Z1369,Z1369⟩,⟨Z2507,(R Z6130 u28 28),Z2507,Z2507⟩,⟨Z3521,(R Z7491 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z547,(R Z4879 u76 76),Z547,Z547⟩,⟨(R (R Z1763 u102 102) u114 114),Z5471,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2746,Z6614,Z2746,Z2746⟩,⟨Z3737,Z7662,Z3737,Z3737⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4999 u14 14) u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u71 Z2010 71),(R (R (R Z5657 u100 100) u102 102) u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2916,Z7077,Z2916,Z2916⟩,⟨(R Z3990 u76 76),Z7814,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),(R Z4539 u102 102),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u7 Z1141 7),(R (R Z5145 u84 84) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5807 u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3335,Z7274,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4781 u22 22) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5262 u22 22) u102 102) u114 114),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6254 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3608,(R (R Z7529 u28 28) u52 52),Z3608,Z3608⟩⟩,⟨⟨Z632,(R (R (R Z4910 u14 14) u84 84) u102 102),Z632,Z632⟩,⟨(R Z1817 u107 107),(R (R (R Z5592 u32 32) u100 100) u114 114),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2821 u102 102) u114 114),Z6886,(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩,⟨Z3786,Z7723,Z3786,Z3786⟩⟩,⟨⟨Z859,(R Z5020 u14 14),Z859,Z859⟩,⟨(R u112 Z2064 112),(R (R Z5675 u100 100) u107 107),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2951 121),Z7102,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4074 u14 14) u100 100),(R Z7849 u52 52),(R (R Z4074 u14 14) u100 100),(R (R Z4074 u14 14) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4180 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z956,(R (R Z5058 u22 22) u84 84),Z956,Z956⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5705 u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),(R Z7150 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z287,Z4695,Z287,Z287⟩,⟨Z1212,(R Z5170 u84 84),Z1212,Z1212⟩,⟨Z2413,(R Z5857 u114 114),Z2413,Z2413⟩,⟨Z3390,Z7404,Z3390,Z3390⟩⟩,⟨⟨(R u26 Z450 26),(R (R (R Z4838 u76 76) u100 100) u102 102),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5290 u22 22),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2649,Z6426,Z2649,Z2649⟩,⟨Z3670,(R Z7564 u52 52),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4935 u14 14) u22 22),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1911,(R Z5615 u32 32),Z1911,Z1911⟩,⟨Z2857,(R Z6957 u52 52),Z2857,Z2857⟩,⟨Z3839,(R Z7760 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4319 u32 32),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1053,(R (R Z5093 u84 84) u107 107),Z1053,Z1053⟩,⟨Z2202,(R (R Z5742 u102 102) u114 114),Z2202,Z2202⟩,⟨Z3107,Z7202,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4743 u14 14) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R Z5218 u22 22),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 Z2485 112),Z6058,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3469,(R Z7450 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z500,(R (R Z4862 u76 76) u114 114),Z500,Z500⟩,⟨Z1712,(R Z5444 u100 100),Z1712,Z1712⟩,⟨(R (R Z2714 u84 84) u114 114),(R Z6542 u28 28),(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,⟨Z3713,Z7605,Z3713,Z3713⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4986 u14 14) u32 32),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1977,(R (R Z5641 u32 32) u114 114),Z1977,Z1977⟩,⟨Z2878,Z7040,Z2878,Z2878⟩,⟨Z3883,Z7800,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4479 u100 100) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1118,(R (R Z5128 u84 84) u100 100),Z1118,Z1118⟩,⟨Z2258,(R Z5778 u114 114),Z2258,Z2258⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),(R Z7250 u28 28),(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4766 u76 76) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1377,(R (R Z5248 u22 22) u100 100),Z1377,Z1377⟩,⟨(R u57 Z2516 57),Z6150,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3547,Z7498,Z3547,Z3547⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4891 u76 76) u114 114),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1773,(R Z5495 u114 114),Z1773,Z1773⟩,⟨Z2757,Z6638,Z2757,Z2757⟩,⟨Z3752,(R Z7689 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5003 u14 14) u102 102) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2018 71),(R (R Z5661 u100 100) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2925 u128 128),Z7084,(R Z2925 u128 128),(R Z2925 u128 128)⟩,⟨(R Z4018 u76 76),(R Z7821 u52 52),(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4571,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u7 Z1148 7),(R Z5149 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2330,(R Z5812 u107 107),Z2330,Z2330⟩,⟨Z3352,(R Z7288 u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4804 u76 76) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R Z5267 u22 22) u102 102),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,⟨Z2613,Z6322,Z2613,Z2613⟩,⟨Z3612,(R (R Z7537 u52 52) u95 95),Z3612,Z3612⟩⟩,⟨⟨Z647,(R (R (R Z4915 u14 14) u84 84) u114 114),Z647,Z647⟩,⟨Z1823,(R (R Z5596 u32 32) u100 100),Z1823,Z1823⟩,⟨Z2830,Z6890,Z2830,Z2830⟩,⟨Z3805,(R (R (R Z7739 u28 28) u52 52) u95 95),Z3805,Z3805⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z5027 u14 14) u107 107),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u57 Z2086 57),(R (R Z5679 u100 100) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2956 121),Z7120,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4084 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4207 u22 22) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R (R Z5063 u22 22) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2173,(R Z5714 u102 102),Z2173,Z2173⟩,⟨(R u121 Z3046 121),(R Z7156 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z296 u102 102),Z4711,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1224,(R (R Z5182 u84 84) u114 114),Z1224,Z1224⟩,⟨(R Z2423 u48 48),(R Z5861 u114 114),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3422,(R Z7413 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4843 u76 76) u100 100) u114 114),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u1 Z1672 1),(R Z5308 u22 22),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2656,(R Z6442 u52 52),Z2656,Z2656⟩,⟨Z3675,Z7581,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4955 u14 14) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1922 u102 102),(R (R Z5621 u32 32) u107 107),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2863,(R Z6994 u28 28),Z2863,Z2863⟩,⟨Z3859,(R (R Z7766 u28 28) u52 52),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4334 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 Z1060 93),(R (R (R Z5115 u32 32) u84 84) u100 100),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2210,(R Z5749 u102 102),Z2210,Z2210⟩,⟨(R Z3120 u128 128),Z7208,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4748 u14 14) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R (R (R Z5235 u22 22) u32 32) u100 100),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R u112 Z2493 112),Z6078,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3475,Z7461,Z3475,Z3475⟩⟩,⟨⟨(R Z518 u3 3),(R (R Z4868 u76 76) u107 107),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨Z1726,(R Z5449 u100 100),Z1726,Z1726⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),(R Z6558 u28 28),(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩,⟨Z3719,(R Z7610 u52 52),Z3719,Z3719⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z4990 u14 14) u32 32),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u7 Z1987 7),(R Z5645 u32 32),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2901 u52 52) u54 54),Z7048,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩,⟨(R Z3903 u84 84),Z7804,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4495 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5134 u84 84) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2267 u48 48),(R Z5792 u107 107),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3317,(R (R Z7255 u28 28) u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R (R Z4772 u22 22) u76 76) u100 100),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R Z1389 u95 95),(R (R Z5253 u22 22) u100 100),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u57 Z2525 57),Z6182,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3566,Z7515,Z3566,Z3566⟩⟩,⟨⟨(R Z569 u28 28),(R Z4899 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1789 u3 3),Z5503,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R Z2766 u125 125),Z6654,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3763,(R Z7701 u95 95),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5009 u14 14) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2023 71),(R (R Z5666 u100 100) u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),Z7091,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4035 u76 76),Z7826,(R Z4035 u76 76),(R Z4035 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4603 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5155 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2339,(R Z5824 u114 114),Z2339,Z2339⟩,⟨Z3359,(R (R Z7360 u28 28) u52 52),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z415 65),(R Z4811 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),(R Z5272 u22 22),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨Z2632,(R Z6366 u95 95),Z2632,Z2632⟩,⟨Z3635,(R Z7544 u52 52),Z3635,Z3635⟩⟩,⟨⟨Z683,(R (R Z4919 u14 14) u84 84),Z683,Z683⟩,⟨(R u4 Z1831 4),(R (R Z5600 u32 32) u102 102),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2838,Z6894,Z2838,Z2838⟩,⟨Z3821,(R Z7744 u28 28),Z3821,Z3821⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5034 u14 14),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u121 Z2117 121),(R Z5686 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2963 121),(R Z7133 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4107 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4223 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),(R (R Z5068 u22 22) u84 84),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2183,(R (R Z5721 u102 102) u107 107),Z2183,Z2183⟩,⟨(R u121 Z3059 121),(R Z7168 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4733 u14 14) u76 76) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1231 u84 84),(R Z5190 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u112 Z2431 112),Z5868,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3430,Z7427,Z3430,Z3430⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4849 u76 76) u102 102),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1694 65),(R (R Z5431 u32 32) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2660,Z6474,Z2660,Z2660⟩,⟨Z3691,(R Z7589 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z733 71),(R Z4962 u14 14),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1931,(R (R Z5626 u32 32) u114 114),Z1931,Z1931⟩,⟨Z2868,Z7009,Z2868,Z2868⟩,⟨Z3863,(R Z7772 u95 95),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4439 u32 32),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1103,(R (R Z5119 u32 32) u84 84),Z1103,Z1103⟩,⟨Z2244,(R Z5757 u107 107),Z2244,Z2244⟩,⟨(R u126 Z3207 126),Z7216,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4755 u32 32) u76 76) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,(R (R Z5239 u22 22) u32 32),Z1341,Z1341⟩,⟨(R (R u112 Z2503 112) u128 128),Z6098,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,⟨Z3503,(R Z7466 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4873 u76 76) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z5453 u100 100),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6598 u95 95),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3729,Z7623,Z3729,Z3729⟩⟩,⟨⟨Z798,(R (R Z4994 u14 14) u100 100),Z798,Z798⟩,⟨(R u7 Z1995 7),(R Z5650 u32 32),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2908,Z7068,Z2908,Z2908⟩,⟨(R (R Z3974 u14 14) u76 76),(R Z7810 u52 52),(R (R Z3974 u14 14) u76 76),(R (R Z3974 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4508 u100 100),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u7 Z1132 7),(R (R Z5138 u84 84) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2306,(R (R Z5802 u107 107) u114 114),Z2306,Z2306⟩,⟨Z3322,Z7268,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4776 u22 22) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1427,(R (R Z5257 u22 22) u100 100),Z1427,Z1427⟩,⟨(R u121 Z2550 121),Z6206,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3572,(R Z7523 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z626,(R (R (R Z4904 u14 14) u22 22) u84 84),Z626,Z626⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R (R Z5587 u32 32) u100 100) u102 102),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2771 u125 125),(R Z6694 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3780,(R Z7710 u52 52),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z851 65),(R Z5016 u14 14),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2052 u48 48),(R Z5670 u100 100),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2946 57),(R Z7097 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4051 u14 14) u84 84),(R Z7835 u52 52),(R (R Z4051 u14 14) u84 84),(R (R Z4051 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4631,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1177 u95 95),(R (R Z5160 u84 84) u107 107),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2346 u125 125),Z5830,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3376,(R Z7381 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4829 u32 32) u76 76) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1577 u29 29) u32 32),(R (R Z5277 u22 22) u107 107),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2640,Z6390,Z2640,Z2640⟩,⟨Z3647,Z7549,Z3647,Z3647⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z4925 u14 14) u22 22) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1871,(R (R Z5606 u32 32) u102 102),Z1871,Z1871⟩,⟨Z2849,Z6898,Z2849,Z2849⟩,⟨Z3826,(R Z7749 u28 28),Z3826,Z3826⟩⟩,⟨⟨Z921,(R (R Z5045 u14 14) u114 114),Z921,Z921⟩,⟨(R Z2131 u107 107),(R (R Z5696 u100 100) u114 114),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3018,(R Z7137 u95 95),Z3018,Z3018⟩,(R (R Z4142 u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4159 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z942 u3 3),(R Z5053 u14 14),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5702 u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),Z7147,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4687 u114 114),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R Z1205 u22 22),(R (R Z5166 u84 84) u114 114),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z5853 u114 114),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3385,Z7400,Z3385,Z3385⟩⟩,⟨⟨Z436,(R (R Z4835 u32 32) u76 76),Z436,Z436⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z5284 u22 22) u107 107),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨Z2646,(R Z6410 u28 28),Z2646,Z2646⟩,⟨Z3661,Z7561,Z3661,Z3661⟩⟩,⟨⟨Z705,(R (R (R Z4931 u14 14) u22 22) u114 114),Z705,Z705⟩,⟨Z1895,(R Z5612 u32 32),Z1895,Z1895⟩,⟨Z2854,Z6938,Z2854,Z2854⟩,⟨Z3833,(R Z7755 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4246 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R Z5089 u32 32) u84 84),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2194,(R (R Z5739 u102 102) u114 114),Z2194,Z2194⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7195,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R (R Z4740 u14 14) u76 76) u102 102),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5212 u22 22),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u112 Z2481 112),Z6038,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3446,(R Z7446 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z493,(R (R Z4858 u76 76) u102 102),Z493,Z493⟩,⟨(R u65 Z1703 65),(R Z5441 u32 32),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,(R Z6526 u52 52),Z2665,Z2665⟩,⟨Z3708,(R Z7594 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4982 u14 14) u32 32) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5638 u32 32) u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2875,Z7027,Z2875,Z2875⟩,⟨Z3880,Z7797,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4474 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1112,(R (R Z5125 u32 32) u84 84),Z1112,Z1112⟩,⟨Z2252,(R Z5775 u114 114),Z2252,Z2252⟩,⟨(R (R Z3233 u61 61) u64 64),Z7244,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z334,(R (R (R Z4762 u76 76) u84 84) u114 114),Z334,Z334⟩,⟨Z1370,(R (R Z5245 u22 22) u32 32),Z1370,Z1370⟩,⟨(R u57 Z2509 57),(R Z6134 u95 95),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,Z7493,Z3524,Z3524⟩⟩,⟨⟨(R u4 Z548 4),(R Z4881 u76 76),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R Z5475 u107 107) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨Z2748,(R Z6622 u52 52),Z2748,Z2748⟩,⟨Z3738,Z7663,Z3738,Z3738⟩⟩,⟨⟨Z811,(R (R Z5000 u14 14) u100 100),Z811,Z811⟩,⟨(R u71 Z2012 71),(R (R Z5658 u100 100) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2917,Z7078,Z2917,Z2917⟩,⟨(R (R Z3998 u32 32) u76 76),(R Z7815 u52 52),(R (R Z3998 u32 32) u76 76),(R (R Z3998 u32 32) u76 76)⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z4554 u107 107),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u7 Z1143 7),(R (R Z5146 u84 84) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5808 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3337,Z7275,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4782 u22 22) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5263 u22 22) u102 102),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6294,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3609,(R Z7532 u95 95),Z3609,Z3609⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4911 u14 14) u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1819,(R (R Z5593 u32 32) u100 100),Z1819,Z1819⟩,⟨Z2825,Z6887,Z2825,Z2825⟩,⟨Z3789,(R (R Z7733 u28 28) u95 95),Z3789,Z3789⟩⟩,⟨⟨Z864,(R (R (R Z5023 u14 14) u107 107) u114 114),Z864,Z864⟩,⟨(R u112 Z2076 112),(R (R Z5676 u100 100) u107 107),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2952 121),Z7103,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4079 u14 14) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4183 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z958,(R (R (R Z5060 u22 22) u32 32) u84 84),Z958,Z958⟩,⟨Z2164,(R Z5706 u100 100),Z2164,Z2164⟩,⟨(R u57 Z3033 57),Z7153,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z290,Z4699,Z290,Z290⟩,⟨Z1217,(R Z5171 u84 84),Z1217,Z1217⟩,⟨Z2417,(R Z5858 u114 114),Z2417,Z2417⟩,⟨Z3412,Z7407,Z3412,Z3412⟩⟩,⟨⟨(R u26 Z454 26),(R (R Z4839 u76 76) u100 100),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨Z1659,(R Z5291 u22 22),Z1659,Z1659⟩,⟨Z2651,Z6430,Z2651,Z2651⟩,⟨Z3671,(R Z7566 u52 52),Z3671,Z3671⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4936 u14 14) u22 22),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1919 u102 102),(R Z5616 u32 32),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2859,(R Z6961 u28 28),Z2859,Z2859⟩,⟨Z3840,(R (R Z7761 u28 28) u52 52),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4322 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1054 93),(R Z5094 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2204,(R Z5745 u102 102),Z2204,Z2204⟩,⟨Z3117,Z7204,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4745 u14 14) u76 76) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5219 u22 22),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u112 Z2487 112),(R Z6062 u28 28),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3470,(R (R Z7451 u28 28) u52 52),Z3470,Z3470⟩⟩,⟨⟨Z503,(R Z4864 u76 76),Z503,Z503⟩,⟨Z1714,(R (R Z5445 u100 100) u107 107),Z1714,Z1714⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),(R Z6546 u28 28),(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩,⟨Z3715,Z7607,Z3715,Z3715⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z4987 u14 14) u32 32),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u7 Z1981 7),(R (R Z5642 u32 32) u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2888,(R Z7043 u28 28),Z2888,Z2888⟩,⟨Z3884,(R Z7801 u52 52),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4480 u100 100) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1121,(R (R (R Z5129 u84 84) u100 100) u107 107),Z1121,Z1121⟩,⟨Z2262,Z5785,Z2262,Z2262⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),(R Z7252 u28 28),(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4767 u76 76) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1381,(R (R (R Z5249 u22 22) u100 100) u107 107),Z1381,Z1381⟩,⟨(R u57 Z2518 57),Z6158,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,(R Z7499 u52 52),Z3550,Z3550⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4892 u76 76) u114 114),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1779,(R Z5496 u114 114),Z1779,Z1779⟩,⟨Z2758,Z6642,Z2758,Z2758⟩,⟨Z3753,(R Z7690 u28 28),Z3753,Z3753⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5006 u14 14) u102 102) u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2019 71),(R (R Z5662 u100 100) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2926 u128 128),(R Z7085 u28 28),(R Z2926 u128 128),(R Z2926 u128 128)⟩,⟨(R (R Z4026 u76 76) u114 114),Z7823,(R (R Z4026 u76 76) u114 114),(R (R Z4026 u76 76) u114 114)⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z4575,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨(R u7 Z1149 7),(R (R Z5151 u84 84) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2332,(R Z5814 u107 107),Z2332,Z2332⟩,⟨Z3353,(R Z7322 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z392 1),(R Z4805 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R Z5268 u22 22) u107 107),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,⟨Z2626,Z6350,Z2626,Z2626⟩,⟨Z3613,Z7539,Z3613,Z3613⟩⟩,⟨⟨Z679,(R (R Z4916 u14 14) u84 84),Z679,Z679⟩,⟨(R u4 Z1825 4),(R (R Z5597 u32 32) u100 100),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2832,(R Z6891 u28 28),Z2832,Z2832⟩,⟨Z3806,(R Z7741 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5028 u14 14) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),(R (R Z5681 u100 100) u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),(R Z7129 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4091 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4208 u22 22) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z968 u84 84),(R (R (R Z5064 u22 22) u84 84) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2175,(R Z5715 u102 102),Z2175,Z2175⟩,⟨(R u121 Z3048 121),Z7158,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z297 u102 102),Z4715,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1228,(R Z5185 u84 84),Z1228,Z1228⟩,⟨(R Z2425 u48 48),(R Z5862 u114 114),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3425,Z7415,Z3425,Z3425⟩⟩,⟨⟨Z473,(R (R Z4845 u76 76) u100 100),Z473,Z473⟩,⟨(R u1 Z1674 1),(R Z5309 u22 22),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2657,Z6446,Z2657,Z2657⟩,⟨Z3677,Z7584,Z3677,Z3677⟩⟩,⟨⟨(R u7 Z722 7),(R Z4956 u14 14),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1923,(R (R Z5622 u32 32) u107 107),Z1923,Z1923⟩,⟨Z2864,(R Z6995 u28 28),Z2864,Z2864⟩,⟨Z3860,(R (R Z7768 u28 28) u52 52),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4422 u32 32) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1064 93),(R (R (R Z5116 u32 32) u84 84) u102 102),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2212,(R Z5750 u102 102),Z2212,Z2212⟩,⟨(R Z3123 u128 128),Z7211,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4749 u14 14) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u26 Z1296 26),(R (R (R Z5236 u22 22) u32 32) u102 102),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u112 Z2495 112),Z6082,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3498,Z7463,Z3498,Z3498⟩⟩,⟨⟨(R Z519 u3 3),(R (R (R Z4870 u76 76) u107 107) u114 114),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1729,(R Z5450 u100 100),Z1729,Z1729⟩,⟨Z2719,(R (R Z6562 u28 28) u52 52),Z2719,Z2719⟩,⟨Z3722,Z7613,Z3722,Z3722⟩⟩,⟨⟨Z787,(R (R (R Z4991 u14 14) u100 100) u102 102),Z787,Z787⟩,⟨(R u7 Z1990 7),(R Z5646 u32 32),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7049,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R Z3931 u102 102),(R Z7806 u52 52),(R Z3931 u102 102),(R Z3931 u102 102)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4499 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5135 u84 84) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u112 Z2280 112),(R Z5793 u107 107),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3318,(R Z7256 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4773 u22 22) u76 76) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1390 u95 95),(R (R Z5254 u22 22) u100 100),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u121 Z2544 121),Z6190,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3568,Z7518,Z3568,Z3568⟩⟩,⟨⟨Z599,(R Z4900 u76 76),Z599,Z599⟩,⟨(R Z1790 u3 3),Z5506,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R Z2767 u125 125),Z6674,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3775,Z7705,Z3775,Z3775⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5010 u14 14) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2024,(R Z5667 u100 100),Z2024,Z2024⟩,⟨(R u57 Z2940 57),(R Z7093 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4038 u76 76),Z7827,(R Z4038 u76 76),(R Z4038 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4615 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5156 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2342 u125 125),(R Z5825 u114 114),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3372,(R Z7375 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4826 u32 32) u76 76) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1571,(R Z5273 u22 22),Z1571,Z1571⟩,⟨(R Z2634 u52 52),Z6370,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3642,Z7546,Z3642,Z3642⟩⟩,⟨⟨Z689,(R (R Z4920 u14 14) u84 84),Z689,Z689⟩,⟨(R u4 Z1833 4),(R (R (R Z5602 u32 32) u102 102) u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2839,Z6895,Z2839,Z2839⟩,⟨Z3823,(R Z7745 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z5042 u14 14) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u121 Z2119 121),(R (R Z5693 u100 100) u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7134 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4115 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4231 u22 22) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R (R Z5069 u22 22) u84 84),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2185,(R (R Z5722 u102 102) u107 107),Z2185,Z2185⟩,⟨Z3071,(R Z7170 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4734 u14 14) u22 22) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1232,(R Z5192 u84 84),Z1232,Z1232⟩,⟨(R u112 Z2435 112),Z5869,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3433,Z7436,Z3433,Z3433⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4850 u76 76) u102 102) u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1695 65),(R Z5433 u32 32),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2661,Z6502,Z2661,Z2661⟩,⟨Z3692,(R Z7590 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R u71 Z736 71),(R Z4964 u14 14),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1937,(R Z5628 u32 32),Z1937,Z1937⟩,⟨Z2869,Z7012,Z2869,Z2869⟩,⟨Z3864,(R Z7773 u95 95),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4447 u32 32) u114 114),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1105,(R (R (R Z5121 u32 32) u84 84) u114 114),Z1105,Z1105⟩,⟨Z2245,(R Z5759 u107 107),Z2245,Z2245⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7217 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,(R (R (R Z5241 u22 22) u32 32) u114 114),Z1358,Z1358⟩,⟨(R (R u112 Z2504 112) u128 128),Z6114,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,⟨Z3505,Z7469,Z3505,Z3505⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4874 u76 76) u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5462 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6602,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3732,(R Z7632 u52 52),Z3732,Z3732⟩⟩,⟨⟨(R u112 Z799 112),(R (R (R Z4996 u14 14) u100 100) u114 114),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u7 Z1996 7),(R Z5652 u32 32),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2910,(R Z7072 u28 28),Z2910,Z2910⟩,⟨(R (R Z3975 u14 14) u76 76),Z7811,(R (R Z3975 u14 14) u76 76),(R (R Z3975 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4511 u100 100),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u7 Z1135 7),(R (R (R Z5139 u84 84) u102 102) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2310,(R (R Z5803 u107 107) u114 114),Z2310,Z2310⟩,⟨Z3323,Z7269,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4778 u22 22) u76 76) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5258 u22 22) u102 102),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2551 121),Z6214,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3574,(R Z7524 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4906 u14 14) u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1814 u100 100),(R (R Z5588 u32 32) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2800 126),(R Z6710 u52 52),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3782,Z7713,Z3782,Z3782⟩⟩,⟨⟨(R u65 Z853 65),(R Z5017 u14 14),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2053,(R Z5671 u100 100),Z2053,Z2053⟩,⟨(R u57 Z2947 57),(R Z7098 u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4055 u14 14) u22 22),(R Z7838 u52 52),(R (R Z4055 u14 14) u22 22),(R (R Z4055 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4635,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R (R Z5161 u84 84) u107 107),Z1182,Z1182⟩,⟨(R u126 (R u112 Z2377 112) 126),Z5833,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3378,Z7388,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4830 u32 32) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1578 u32 32),(R (R (R Z5279 u22 22) u107 107) u114 114),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2642,(R Z6394 u52 52),Z2642,Z2642⟩,⟨Z3649,(R Z7550 u52 52),Z3649,Z3649⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z4926 u14 14) u22 22) u102 102),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1876,(R (R Z5607 u32 32) u102 102),Z1876,Z1876⟩,⟨Z2850,(R Z6899 u52 52),Z2850,Z2850⟩,⟨Z3827,(R Z7750 u28 28),Z3827,Z3827⟩⟩,⟨⟨Z926,(R (R Z5046 u14 14) u114 114),Z926,Z926⟩,⟨Z2136,(R (R Z5697 u100 100) u114 114),Z2136,Z2136⟩,⟨(R u57 Z3019 57),(R Z7140 u95 95),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4144 u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4172 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z943 u3 3),(R Z5054 u14 14),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5703 u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),Z7148,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4688 u114 114),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1207 u32 32),(R Z5168 u84 84),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u126 Z2393 126),(R Z5854 u114 114),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3386,(R Z7401 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z440,(R (R Z4836 u32 32) u76 76),Z440,Z440⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z5286 u22 22) u114 114),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨Z2647,Z6418,Z2647,Z2647⟩,⟨Z3663,(R Z7562 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4932 u14 14) u22 22),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1897,(R Z5613 u32 32),Z1897,Z1897⟩,⟨Z2855,Z6939,Z2855,Z2855⟩,⟨Z3835,(R (R Z7757 u28 28) u52 52),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4247 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1049 u29 29),(R (R Z5090 u84 84) u100 100),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2196,(R (R Z5740 u102 102) u114 114),Z2196,Z2196⟩,⟨Z3105,Z7198,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4741 u14 14) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5214 u22 22),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u112 Z2482 112),Z6042,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3447,(R Z7448 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z497,(R (R Z4859 u76 76) u107 107),Z497,Z497⟩,⟨(R u65 Z1704 65),(R Z5442 u32 32),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2697,(R (R Z6534 u28 28) u95 95),Z2697,Z2697⟩,⟨Z3710,(R (R Z7595 u28 28) u52 52),Z3710,Z3710⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z4983 u14 14) u32 32),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5639 u32 32) u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2876,Z7038,Z2876,Z2876⟩,⟨Z3881,Z7798,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4475 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,(R (R Z5126 u32 32) u84 84),Z1114,Z1114⟩,⟨Z2256,(R Z5776 u114 114),Z2256,Z2256⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7248 u28 28) u95 95),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z4764 u76 76) u84 84),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1375,(R (R Z5246 u22 22) u32 32),Z1375,Z1375⟩,⟨(R u57 Z2512 57),Z6138,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3525,Z7494,Z3525,Z3525⟩⟩,⟨⟨(R u4 Z551 4),(R Z4882 u76 76),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1765,(R Z5478 u107 107),Z1765,Z1765⟩,⟨Z2749,Z6626,Z2749,Z2749⟩,⟨Z3739,Z7668,Z3739,Z3739⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5001 u14 14) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2013 71),(R (R Z5659 u100 100) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2920,(R Z7080 u52 52),Z2920,Z2920⟩,⟨(R (R Z4002 u76 76) u100 100),(R Z7817 u52 52),(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R Z4567 u114 114),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u7 Z1145 7),(R (R Z5147 u84 84) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2321 u61 61),(R Z5809 u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3339,(R Z7276 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4783 u22 22) u76 76),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5264 u22 22) u102 102),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6310 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3610,(R Z7535 u95 95),Z3610,Z3610⟩⟩,⟨⟨(R u93 Z641 93),(R (R (R Z4912 u14 14) u84 84) u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1820,(R (R Z5594 u32 32) u100 100),Z1820,Z1820⟩,⟨Z2826,Z6888,Z2826,Z2826⟩,⟨Z3801,(R (R Z7734 u28 28) u95 95),Z3801,Z3801⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z5024 u14 14) u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5677 u100 100) u107 107),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u121 Z2953 121),(R Z7118 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4082 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4203 u22 22) u32 32),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5061 u22 22) u84 84) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2166,(R Z5707 u100 100),Z2166,Z2166⟩,⟨(R u57 Z3034 57),Z7154,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z294,Z4703,Z294,Z294⟩,⟨Z1222,(R (R Z5179 u84 84) u114 114),Z1222,Z1222⟩,⟨Z2418,(R Z5859 u114 114),Z2418,Z2418⟩,⟨Z3413,(R Z7409 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u26 Z456 26),(R (R (R Z4840 u76 76) u100 100) u107 107),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u1 Z1663 1),(R (R Z5298 u22 22) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2652,Z6434,Z2652,Z2652⟩,⟨Z3672,(R Z7568 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4953 u14 14) u32 32),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1920 u102 102),(R (R (R Z5619 u32 32) u107 107) u114 114),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2860,(R Z6969 u52 52),Z2860,Z2860⟩,⟨Z3854,(R Z7763 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4323 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1056,(R Z5098 u84 84),Z1056,Z1056⟩,⟨Z2207,(R Z5747 u102 102),Z2207,Z2207⟩,⟨(R Z3118 u128 128),(R Z7205 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4746 u14 14) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5220 u22 22),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u112 Z2489 112),Z6070,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3471,(R Z7452 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z514 u3 3),(R Z4866 u76 76),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1723,(R Z5446 u100 100),Z1723,Z1723⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),(R Z6550 u28 28),(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩,⟨Z3716,Z7608,Z3716,Z3716⟩⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),(R (R Z4988 u14 14) u32 32),(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨(R u7 Z1984 7),(R Z5643 u32 32),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7045,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z3885,Z7802,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4491 u100 100) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1123 u94 94),(R (R Z5130 u84 84) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2264 u48 48),Z5788,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),(R Z7253 u28 28),(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4769 u22 22) u76 76),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1387,(R (R Z5250 u22 22) u100 100),Z1387,Z1387⟩,⟨(R u57 Z2521 57),(R Z6162 u52 52),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3563,(R Z7512 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4893 u76 76) u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1787 u3 3),(R Z5497 u114 114),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2761,(R Z6646 u52 52),Z2761,Z2761⟩,⟨Z3754,(R Z7693 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5007 u14 14) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2021 71),(R (R Z5663 u100 100) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2928 u128 128),(R Z7086 u95 95),(R Z2928 u128 128),(R Z2928 u128 128)⟩,⟨(R (R Z4027 u76 76) u114 114),Z7824,(R (R Z4027 u76 76) u114 114),(R (R Z4027 u76 76) u114 114)⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R (R Z4599 u107 107) u114 114),(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨(R u71 Z1158 71),(R Z5153 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2334,(R Z5815 u107 107),Z2334,Z2334⟩,⟨Z3355,(R Z7354 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z395 1),(R Z4809 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R Z5269 u22 22),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,⟨Z2629,Z6358,Z2629,Z2629⟩,⟨Z3620,Z7541,Z3620,Z3620⟩⟩,⟨⟨Z680,(R (R Z4917 u14 14) u84 84),Z680,Z680⟩,⟨(R u4 Z1827 4),(R (R Z5598 u32 32) u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2834,(R Z6892 u95 95),Z2834,Z2834⟩,⟨Z3808,(R Z7742 u28 28),Z3808,Z3808⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5030 u14 14) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u57 Z2095 57),(R Z5683 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),(R Z7130 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4099 u14 14) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4211 u22 22) u102 102),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z969,(R (R Z5065 u22 22) u84 84),Z969,Z969⟩,⟨Z2177,(R Z5716 u102 102),Z2177,Z2177⟩,⟨(R u121 Z3055 121),Z7163,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z298 u102 102),Z4723,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1229 u84 84),(R Z5187 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u112 Z2429 112),Z5864,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3427,Z7416,Z3427,Z3427⟩⟩,⟨⟨Z484,(R (R Z4847 u76 76) u100 100),Z484,Z484⟩,⟨(R u65 Z1689 65),(R Z5310 u22 22),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,(R Z6454 u28 28),Z2658,Z2658⟩,⟨Z3689,(R Z7586 u52 52),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4957 u14 14) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1925,(R (R Z5623 u32 32) u107 107),Z1925,Z1925⟩,⟨Z2865,(R Z6996 u28 28),Z2865,Z2865⟩,⟨Z3861,(R Z7769 u95 95),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4423 u32 32) u100 100),Z35,Z35⟩,⟨(R u93 Z1067 93),(R (R Z5117 u32 32) u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2213,(R Z5752 u102 102),Z2213,Z2213⟩,⟨(R u126 Z3204 126),Z7212,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4750 u14 14) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R Z5237 u22 22) u32 32),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R u112 Z2498 112),Z6090,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3500,Z7464,Z3500,Z3500⟩⟩,⟨⟨Z531,(R (R Z4871 u76 76) u107 107),Z531,Z531⟩,⟨Z1734,(R Z5451 u100 100),Z1734,Z1734⟩,⟨Z2735,(R Z6566 u28 28),Z2735,Z2735⟩,⟨Z3725,Z7614,Z3725,Z3725⟩⟩,⟨⟨(R u112 Z788 112),(R (R Z4992 u14 14) u100 100),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u7 Z1992 7),(R Z5648 u32 32),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2905,(R Z7051 u52 52),Z2905,Z2905⟩,⟨(R Z3939 u107 107),Z7808,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4503 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1128 u94 94),(R (R Z5136 u84 84) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z5794 u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3319,Z7265,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4774 u22 22) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1392 u95 95),(R (R Z5255 u22 22) u100 100),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u121 Z2547 121),(R Z6194 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3569,(R Z7520 u52 52),Z3569,Z3569⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4901 u76 76),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R Z1791 u3 3),Z5507,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R Z2769 u125 125),(R Z6682 u52 52),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3776,Z7707,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5011 u14 14) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2030,(R Z5668 u100 100),Z2030,Z2030⟩,⟨(R u57 Z2941 57),Z7094,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4042 u76 76),(R Z7828 u52 52),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4619 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5157 u84 84) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2344 u125 125),(R Z5826 u114 114),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3373,Z7378,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4827 u32 32) u76 76) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1572,(R Z5275 u22 22),Z1572,Z1572⟩,⟨(R Z2635 u52 52),Z6374,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3644,Z7547,Z3644,Z3644⟩⟩,⟨⟨Z691,(R (R Z4922 u14 14) u22 22),Z691,Z691⟩,⟨(R u4 Z1836 4),(R (R Z5604 u32 32) u102 102),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2842,Z6896,Z2842,Z2842⟩,⟨Z3824,(R (R Z7746 u28 28) u52 52),Z3824,Z3824⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5043 u14 14) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u121 Z2126 121),(R (R Z5694 u100 100) u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7135 u28 28) u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4235 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R (R Z5070 u22 22) u84 84),Z1023,Z1023⟩,⟨Z2186,(R (R Z5723 u102 102) u107 107),Z2186,Z2186⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7172 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4736 u14 14) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1233 u84 84),(R (R Z5209 u22 22) u32 32),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u112 Z2437 112),Z5871,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3441,Z7437,Z3441,Z3441⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4853 u76 76) u102 102) u114 114),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1698 65),(R (R Z5434 u32 32) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2662,Z6506,Z2662,Z2662⟩,⟨Z3694,(R Z7591 u28 28),Z3694,Z3694⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4979 u14 14) u32 32) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5629 u32 32),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2872,(R Z7014 u52 52),Z2872,Z2872⟩,⟨Z3866,(R (R Z7774 u52 52) u95 95),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4455 u32 32),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1106,(R (R Z5122 u32 32) u84 84),Z1106,Z1106⟩,⟨Z2246,(R Z5760 u107 107),Z2246,Z2246⟩,⟨Z3211,Z7220,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4757 u76 76) u84 84) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1364 u28 28),(R (R Z5242 u22 22) u32 32),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u112 Z2505 112) u128 128),Z6118,(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩,⟨Z3517,Z7470,Z3517,Z3517⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4875 u76 76) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z5469,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6606,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3733,(R (R Z7650 u28 28) u52 52),Z3733,Z3733⟩⟩,⟨⟨(R u112 Z800 112),(R (R Z4997 u14 14) u100 100),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u7 Z1997 7),(R (R (R Z5654 u100 100) u102 102) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2911,Z7074,Z2911,Z2911⟩,⟨(R (R Z3976 u14 14) u76 76),Z7812,(R (R Z3976 u14 14) u76 76),(R (R Z3976 u14 14) u76 76)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4531 u102 102) u114 114),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u7 Z1137 7),(R (R (R Z5142 u84 84) u102 102) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5804 u107 107) u114 114),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3326,(R Z7270 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4779 u22 22) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5259 u22 22) u102 102) u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2570,(R Z6226 u52 52),Z2570,Z2570⟩,⟨Z3579,(R Z7526 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z629,(R (R (R Z4908 u14 14) u32 32) u84 84),Z629,Z629⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R (R Z5589 u32 32) u100 100) u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u126 Z2807 126),Z6884,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3783,Z7714,Z3783,Z3783⟩⟩,⟨⟨(R u65 Z854 65),(R Z5018 u14 14),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2054 u48 48),(R (R Z5672 u100 100) u107 107),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7099,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4063 u14 14),(R Z7844 u52 52),(R Z4063 u14 14),(R Z4063 u14 14)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4675 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1189,(R (R Z5162 u84 84) u107 107),Z1189,Z1189⟩,⟨(R u126 Z2380 126),Z5834,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3380,(R Z7390 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4832 u32 32) u76 76) u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1579 u29 29),(R (R Z5280 u22 22) u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2643,Z6398,Z2643,Z2643⟩,⟨Z3651,Z7551,Z3651,Z3651⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4927 u14 14) u22 22),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1879,(R (R Z5608 u32 32) u107 107),Z1879,Z1879⟩,⟨Z2851,Z6900,Z2851,Z2851⟩,⟨Z3828,(R Z7751 u28 28),Z3828,Z3828⟩⟩,⟨⟨(R Z938 u3 3),(R Z5049 u14 14),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z2138,(R Z5698 u100 100),Z2138,Z2138⟩,⟨(R u57 Z3020 57),(R Z7141 u95 95),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4147 u84 84) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4176 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z954,(R Z5056 u14 14),Z954,Z954⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5704 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),Z7149,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4691 u114 114),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1210,(R Z5169 u84 84),Z1210,Z1210⟩,⟨Z2401,(R Z5855 u114 114),Z2401,Z2401⟩,⟨Z3388,(R Z7402 u95 95),Z3388,Z3388⟩⟩,⟨⟨(R u26 Z443 26),(R (R Z4837 u32 32) u76 76),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5288 u22 22),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨Z2648,Z6422,Z2648,Z2648⟩,⟨Z3668,Z7563,Z3668,Z3668⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4933 u14 14) u22 22),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1908,(R Z5614 u32 32),Z1908,Z1908⟩,⟨Z2856,Z6951,Z2856,Z2856⟩,⟨Z3837,(R Z7759 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4248 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1051 93),(R Z5092 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2198,(R (R Z5741 u102 102) u114 114),Z2198,Z2198⟩,⟨Z3106,(R Z7200 u52 52),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4742 u14 14) u76 76) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R (R Z5216 u22 22) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 Z2484 112),Z6046,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3449,(R Z7449 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z499,(R Z4860 u76 76),Z499,Z499⟩,⟨Z1706,(R (R Z5443 u100 100) u102 102),Z1706,Z1706⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z6538 u28 28),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3712,(R Z7596 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z758,(R (R (R Z4985 u14 14) u32 32) u114 114),Z758,Z758⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5640 u32 32) u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2877,Z7039,Z2877,Z2877⟩,⟨Z3882,Z7799,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4478 u100 100) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1115,(R (R (R Z5127 u84 84) u100 100) u102 102),Z1115,Z1115⟩,⟨Z2257,(R Z5777 u114 114),Z2257,Z2257⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7249 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4765 u76 76) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1376,(R (R (R Z5247 u22 22) u100 100) u102 102),Z1376,Z1376⟩,⟨(R u57 Z2515 57),Z6142,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3545,Z7497,Z3545,Z3545⟩⟩,⟨⟨Z553,(R (R Z4890 u76 76) u114 114),Z553,Z553⟩,⟨Z1770,(R Z5479 u107 107),Z1770,Z1770⟩,⟨Z2755,Z6634,Z2755,Z2755⟩,⟨Z3750,(R Z7671 u52 52),Z3750,Z3750⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5002 u14 14) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2016 71),(R (R Z5660 u100 100) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2923,Z7082,Z2923,Z2923⟩,⟨(R (R Z4014 u76 76) u107 107),Z7818,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z4570,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u7 Z1146 7),(R (R Z5148 u84 84) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2323,(R Z5811 u107 107),Z2323,Z2323⟩,⟨Z3351,Z7283,Z3351,Z3351⟩⟩,⟨⟨Z387,(R (R Z4801 u76 76) u100 100),Z387,Z387⟩,⟨(R u93 Z1490 93),(R (R Z5266 u22 22) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6318,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3611,(R Z7536 u95 95),Z3611,Z3611⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4913 u14 14) u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u4 Z1822 4),(R (R Z5595 u32 32) u100 100),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2827,Z6889,Z2827,Z2827⟩,⟨Z3803,(R (R Z7737 u28 28) u95 95),Z3803,Z3803⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z5025 u14 14) u107 107),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z2083,(R (R Z5678 u100 100) u107 107),Z2083,Z2083⟩,⟨(R u121 Z2955 121),(R Z7119 u95 95),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4083 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4206 u22 22) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5062 u22 22) u84 84) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2171,(R Z5713 u102 102),Z2171,Z2171⟩,⟨(R u121 Z3045 121),Z7155,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z295 u102 102),Z4707,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1223,(R (R Z5180 u84 84) u114 114),Z1223,Z1223⟩,⟨(R Z2422 u48 48),(R Z5860 u114 114),(R Z2422 u48 48),(R Z2422 u48 48)⟩,⟨Z3415,Z7412,Z3415,Z3415⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4841 u76 76) u100 100),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u1 Z1666 1),(R (R Z5301 u22 22) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2655,Z6438,Z2655,Z2655⟩,⟨Z3674,(R Z7578 u28 28),Z3674,Z3674⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4954 u14 14) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1921 u102 102),(R (R Z5620 u32 32) u107 107),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2862,(R Z6993 u28 28),Z2862,Z2862⟩,⟨Z3858,(R (R Z7764 u28 28) u52 52),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4330,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1058 93),(R Z5099 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2209,(R Z5748 u102 102),Z2209,Z2209⟩,⟨(R Z3119 u128 128),(R Z7206 u95 95),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4747 u14 14) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R Z5221 u22 22),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R u112 Z2491 112),Z6074,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3472,(R Z7454 u95 95),Z3472,Z3472⟩⟩,⟨⟨(R Z515 u3 3),(R Z4867 u76 76),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1724,(R (R Z5448 u100 100) u114 114),Z1724,Z1724⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z6554 u28 28),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3718,Z7609,Z3718,Z3718⟩⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R Z4989 u14 14) u32 32),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R u7 Z1986 7),(R Z5644 u32 32),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7046,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z3895 u76 76),Z7803,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4492 u100 100) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1124 u94 94),(R (R (R Z5132 u84 84) u100 100) u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2265 u48 48),(R Z5791 u107 107),(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨(R (R Z3263 u95 95) u125 125),(R Z7254 u28 28),(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R (R Z4771 u22 22) u32 32) u76 76),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R Z1388 u95 95),(R (R (R Z5252 u22 22) u100 100) u114 114),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u57 Z2522 57),Z6166,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3564,Z7514,Z3564,Z3564⟩⟩,⟨⟨(R u4 Z564 4),(R Z4896 u76 76),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1788 u3 3),(R Z5498 u114 114),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2764,Z6650,Z2764,Z2764⟩,⟨Z3756,(R (R Z7695 u28 28) u52 52),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5008 u14 14) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2022 71),(R Z5664 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2930 u128 128),Z7087,(R Z2930 u128 128),(R Z2930 u128 128)⟩,⟨(R Z4030 u76 76),(R Z7825 u52 52),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨Z194,(R Z4602 u107 107),Z194,Z194⟩,⟨(R u71 Z1161 71),(R Z5154 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2336,(R Z5816 u107 107),Z2336,Z2336⟩,⟨Z3357,(R Z7357 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z398 1),(R Z4810 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5271 u22 22) u114 114),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2630,(R Z6362 u28 28),Z2630,Z2630⟩,⟨Z3632,Z7542,Z3632,Z3632⟩⟩,⟨⟨Z682,(R (R Z4918 u14 14) u84 84),Z682,Z682⟩,⟨Z1829,(R (R (R Z5599 u32 32) u102 102) u107 107),Z1829,Z1829⟩,⟨Z2836,Z6893,Z2836,Z2836⟩,⟨Z3818,(R Z7743 u28 28),Z3818,Z3818⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5032 u14 14),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u121 Z2115 121),(R Z5685 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2962 121),(R Z7132 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4103 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4215 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u4 Z973 4),(R (R (R Z5067 u22 22) u84 84) u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2180,(R (R Z5720 u102 102) u107 107),Z2180,Z2180⟩,⟨(R u121 Z3057 121),(R Z7165 u52 52),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4731,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1230 u84 84),(R Z5189 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u112 Z2430 112),Z5866,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3428,Z7418,Z3428,Z3428⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4848 u76 76) u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u65 Z1692 65),(R Z5312 u22 22),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2659,Z6462,Z2659,Z2659⟩,⟨Z3690,(R (R Z7588 u28 28) u95 95),Z3690,Z3690⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4960 u14 14) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1928,(R (R Z5624 u32 32) u107 107),Z1928,Z1928⟩,⟨Z2866,(R (R Z6999 u28 28) u52 52),Z2866,Z2866⟩,⟨Z3862,(R Z7771 u95 95),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4435 u32 32) u107 107),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1072,(R (R (R Z5118 u32 32) u84 84) u107 107),Z1072,Z1072⟩,⟨Z2242,(R Z5756 u107 107),Z2242,Z2242⟩,⟨(R u126 Z3205 126),(R Z7213 u52 52),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4751 u22 22) u76 76) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R Z5238 u22 22) u32 32) u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R u112 Z2501 112) u128 128),(R Z6094 u52 52),(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3501,Z7465,Z3501,Z3501⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4872 u76 76) u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1735,(R Z5452 u100 100),Z1735,Z1735⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6594 u52 52) u95 95),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3727,(R Z7616 u52 52),Z3727,Z3727⟩⟩,⟨⟨(R u112 Z794 112),(R (R (R Z4993 u14 14) u100 100) u107 107),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u7 Z1993 7),(R Z5649 u32 32),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2907,Z7054,Z2907,Z2907⟩,⟨Z3955,Z7809,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4506 u100 100),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1129,(R (R Z5137 u84 84) u100 100),Z1129,Z1129⟩,⟨Z2295,(R Z5795 u107 107),Z2295,Z2295⟩,⟨Z3321,Z7267,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4775 u22 22) u76 76) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1393 u95 95),(R (R Z5256 u22 22) u100 100),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u121 Z2548 121),Z6202,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,(R (R Z7522 u28 28) u95 95),Z3570,Z3570⟩⟩,⟨⟨(R Z625 u29 29),(R Z4903 u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1803,Z5508,Z1803,Z1803⟩,⟨(R Z2770 u125 125),Z6686,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3778,Z7708,Z3778,Z3778⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5015 u14 14) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2042,(R Z5669 u100 100),Z2042,Z2042⟩,⟨(R u57 Z2945 57),Z7096,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4046 u76 76),(R Z7830 u52 52),(R Z4046 u76 76),(R Z4046 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4627 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5159 u84 84) u107 107) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2345 u125 125),(R Z5827 u114 114),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3375,Z7379,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4828 u32 32) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5276 u22 22),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R Z2637 u52 52),Z6382,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3645,Z7548,Z3645,Z3645⟩⟩,⟨⟨Z693,(R (R (R Z4924 u14 14) u22 22) u32 32),Z693,Z693⟩,⟨(R Z1839 u52 52),(R (R Z5605 u32 32) u102 102),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2848,Z6897,Z2848,Z2848⟩,⟨Z3825,(R Z7747 u28 28),Z3825,Z3825⟩⟩,⟨⟨Z917,(R (R Z5044 u14 14) u114 114),Z917,Z917⟩,⟨(R u121 Z2128 121),(R (R Z5695 u100 100) u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7136 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4239 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z5071 u22 22) u84 84),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2187,(R Z5728 u102 102),Z2187,Z2187⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7189,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4738 u14 14) u32 32) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1234 u84 84),(R (R Z5210 u22 22) u100 100),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2443,Z5872,Z2443,Z2443⟩,⟨Z3443,(R (R Z7444 u28 28) u95 95),Z3443,Z3443⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4855 u76 76) u102 102),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1700 65),(R (R Z5437 u32 32) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2663,Z6514,Z2663,Z2663⟩,⟨Z3696,(R Z7592 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4980 u14 14) u32 32) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1946 u46 46),(R Z5630 u32 32),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2873,Z7017,Z2873,Z2873⟩,⟨Z3868,(R Z7777 u95 95),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4463 u32 32),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,(R (R Z5123 u32 32) u84 84),Z1108,Z1108⟩,⟨Z2250,Z5766,Z2250,Z2250⟩,⟨Z3231,Z7223,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4758 u76 76) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1365 u28 28),(R (R Z5243 u22 22) u32 32),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u112 Z2506 112) u128 128),Z6126,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,⟨Z3519,(R Z7472 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4877 u76 76) u114 114),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5470,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2745 u61 61),Z6610,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3735,Z7660,Z3735,Z3735⟩⟩,⟨⟨(R u112 Z804 112),(R (R Z4998 u14 14) u100 100),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u71 Z2007 71),(R (R Z5655 u100 100) u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2914,Z7075,Z2914,Z2914⟩,⟨(R (R Z3978 u76 76) u84 84),(R Z7813 u52 52),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),(R Z4535 u102 102),(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u7 Z1139 7),(R (R Z5144 u84 84) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5805 u107 107) u114 114),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3328,Z7273,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4780 u22 22) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5260 u22 22) u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6230,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3606,(R Z7527 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u93 Z631 93),(R (R (R Z4909 u14 14) u84 84) u100 100),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5590 u32 32) u100 100),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u126 Z2813 126),Z6885,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3784,(R Z7716 u52 52),Z3784,Z3784⟩⟩,⟨⟨(R u65 Z856 65),(R Z5019 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2055 u48 48),(R (R (R Z5674 u100 100) u107 107) u114 114),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2949 121),Z7100,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4071 u14 14) u32 32),(R Z7846 u52 52),(R (R Z4071 u14 14) u32 32),(R (R Z4071 u14 14) u32 32)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4679 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1201,(R (R Z5163 u84 84) u107 107),Z1201,Z1201⟩,⟨(R u126 Z2384 126),Z5835,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3382,(R Z7393 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4833 u32 32) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1649,(R (R Z5281 u22 22) u107 107),Z1649,Z1649⟩,⟨Z2644,Z6402,Z2644,Z2644⟩,⟨Z3656,Z7553,Z3656,Z3656⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4928 u14 14) u22 22) u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1893,(R Z5609 u32 32),Z1893,Z1893⟩,⟨Z2852,Z6920,Z2852,Z2852⟩,⟨Z3829,(R (R Z7752 u28 28) u52 52),Z3829,Z3829⟩⟩,⟨⟨(R Z940 u3 3),(R Z5051 u14 14),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z2145,(R Z5700 u100 100),Z2145,Z2145⟩,⟨(R u57 Z3021 57),Z7145,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4150 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32774 ok32774)
