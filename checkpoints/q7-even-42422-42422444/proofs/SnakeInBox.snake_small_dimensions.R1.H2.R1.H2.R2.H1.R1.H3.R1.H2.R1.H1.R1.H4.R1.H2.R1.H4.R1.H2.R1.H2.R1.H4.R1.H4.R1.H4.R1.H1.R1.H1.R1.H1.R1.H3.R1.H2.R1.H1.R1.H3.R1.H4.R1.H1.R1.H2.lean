import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s25579 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 8412490002516081475612) (lf 548869) (lf 548869)) (node (lf 1433771) (lf 1130512368053829652) (lf 1433771) (lf 1433771)) (lf 122610110881943) (lf 3227943)) (node (node (lf 1155085) (lf 8855392013067104190508) (lf 1155085) (lf 1155085)) (node (lf 35738356244535) (lf 134703329247300) (lf 35738356244535) (lf 35738356244535)) (lf 193520556818520) (lf 3506533)) (node (node (lf 118209782145171) (lf 15435874394) (lf 118209782145171) (lf 118209782145171)) (node (lf 8486466157489704943750) (lf 6124994653782087483412) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15906676941) (lf 100064618266664)) (node (node (lf 12013887651) (lf 105560230543424) (lf 12013887651) (lf 12013887651)) (node (lf 14027448523) (lf 999917876880851032) (lf 14027448523) (lf 14027448523)) (lf 25233924214) (lf 1026938371845161046))) (node (node (node (lf 1597579) (lf 8264961085922410414108) (lf 1597579) (lf 1597579)) (node (lf 16107700398) (lf 138004682424342) (lf 16107700398) (lf 16107700398)) (lf 66526426882073) (lf 3178821)) (node (node (lf 647185) (lf 136351656640566) (lf 647185) (lf 647185)) (node (lf 1581121) (lf 1103490773510832196) (lf 1581121) (lf 1581121)) (lf 7181492323) (lf 3359091)) (node (node (lf 85231410240267290920763402) (lf 16107044970) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1777873) (lf 828752501456273430) (lf 1777873) (lf 1777873)) (lf 1974511) (lf 12885426187)) (node (node (lf 1368103) (lf 9150621005030519259220) (lf 1368103) (lf 1368103)) (lf 12396716465226540220432) (lf 3162371) (lf 954857684640038936))) (node (node (node (lf 11074084997) (lf 16107044904) (lf 11074084997) (lf 11074084997)) (node (lf 101717107859607) (lf 1103490771363348516) (lf 101717107859607) (lf 101717107859607)) (lf 136904298930389) (lf 3375445)) (node (node (lf 10134659219) (lf 123158187999296) (lf 10134659219) (lf 10134659219)) (node (lf 15235342531) (lf 1130525566756962392) (lf 15235342531) (lf 15235342531)) (lf 130307497435301) (lf 3383707)) (node (node (lf 14832345243) (lf 8486367065097252634678) (lf 14832345243) (lf 14832345243)) (node (lf 1679437) (lf 828753601907441700) (lf 1679437) (lf 1679437)) (lf 2023635) (lf 15435874315)) (node (node (lf 1400875) (lf 1130485978969063432) (lf 1400875) (lf 1400875)) (lf 6107586579) (lf 3260681) (lf 16643981336))) (node (node (node (lf 1368199) (lf 11543461932) (lf 1368199) (lf 1368199)) (node (lf 4228341787) (lf 1103500667102363686) (lf 4228341787) (lf 4228341787)) (lf 1826911) (lf 3473755)) (node (node (lf 10182981044251920580612) (lf 14227816532) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 15369609413) (lf 999900281473581064) (lf 15369609413) (lf 15369609413)) (lf 1892581) (lf 116557292929048)) (node (node (lf 15033958556) (lf 7896161328929044070458) (lf 15033958556) (lf 15033958556)) (node (lf 121510062301325) (lf 8191246172719034187814) (lf 121510062301325) (lf 121510062301325)) (lf 8121147447) (lf 1008906381149601846)) (node (node (lf 3020251149) (lf 1130494775330652172) (lf 3020251149) (lf 3020251149)) (lf 121510599237781) (lf 3195157) (lf 1117009263874179096)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112160655638556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452199) (lf 138004682407956) (lf 11745452199) (lf 11745452199)) (lf 9076798002144061571270) (lf 3195179)) (node (node (lf 81000833945388945089052676) (lf 8486529189186280128556) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638576148527) (lf 134704134553680) (lf 34638576148527) (lf 34638576148527)) (lf 15101321437) (lf 3457383)) (node (node (lf 117659959222406) (lf 125359358771296) (lf 117659959222406) (lf 117659959222406)) (node (lf 13356277897) (lf 7305649324896429572116) (lf 13356277897) (lf 13356277897)) (lf 132507192058063) (lf 123154362794024)) (node (node (lf 55528088969251) (lf 1008918473831350348) (lf 55528088969251) (lf 55528088969251)) (node (lf 13893198023) (lf 8191291226307494019142) (lf 13893198023) (lf 13893198023)) (lf 1121531563521802424) (lf 1035953267681312868))) (node (node (node (lf 7158066364012550996100) (lf 11543085096) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691405331) (lf 134702523695130) (lf 3691405331) (lf 3691405331)) (lf 66526963769369) (lf 3211591)) (node (node (lf 1695883) (lf 117660227125306) (lf 1695883) (lf 1695883)) (node (lf 1581247) (lf 138004682801220) (lf 1581247) (lf 1581247)) (lf 15369789635) (lf 3252619)) (node (node (lf 102814874558611) (lf 7896044233139708969014) (lf 102814874558611) (lf 102814874558611)) (node (lf 972891882010476680) (lf 855785094336987158) (lf 972891882010476680) (lf 972891882010476680)) (lf 1974481) (lf 14228217940)) (node (node (lf 56628540137507) (lf 1117010363385856086) (lf 56628540137507) (lf 56628540137507)) (lf 15101206735) (lf 3260675) (lf 12214255640))) (node (node (node (lf 13221601413) (lf 864793387331960872) (lf 13221601413) (lf 13221601413)) (node (lf 9076626847213796245654) (lf 1130525563267301412) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 52232909840411) (lf 3490133)) (node (node (lf 10403111059) (lf 131954281152576) (lf 10403111059) (lf 10403111059)) (node (lf 55530505150531) (lf 6124985639985762959368) (lf 55530505150531) (lf 55530505150531)) (lf 1612353544697692198) (lf 3506559)) (node (node (lf 14832345229) (lf 963870381855916086) (lf 14832345229) (lf 14832345229)) (node (lf 44535388872717) (lf 8191264186018032074788) (lf 44535388872717) (lf 44535388872717)) (lf 2056371) (lf 1138794)) (node (node (lf 90068884532267570048622602) (lf 1130494775062216712) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 14430134467) (lf 3195149) (lf 102261695397912))) (node (node (node (lf 22541666230281) (lf 11543593004) (lf 22541666230281) (lf 22541666230281)) (node (lf 1126004372998078634) (lf 138004682555430) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 6376087639) (lf 3277151)) (node (node (lf 954848892909928580) (lf 14227947604) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125908377247941) (lf 7231790286609372577804) (lf 125908377247941) (lf 125908377247941)) (lf 16712081637) (lf 125353386082328)) (node (node (lf 2885984291) (lf 918839884214009920) (lf 2885984291) (lf 2885984291)) (node (lf 8117504253868195217548) (lf 130854635896894) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986798679) (lf 1080963975187660854)) (node (node (lf 15906218155) (lf 1130512367516958732) (lf 15906218155) (lf 15906218155)) (lf 9003002018649834406036) (lf 3227927) (lf 117654858416152)))) (node (node (node (node (lf 1335429) (lf 123155772080156) (lf 1335429) (lf 1335429)) (node (lf 16040452263) (lf 134702523662358) (lf 16040452263) (lf 16040452263)) (lf 9076798002144061472918) (lf 3424567)) (node (node (lf 112711552835717) (lf 116560447045686) (lf 112711552835717) (lf 112711552835717)) (node (lf 106115691405495) (lf 138003608961118) (lf 106115691405495) (lf 106115691405495)) (lf 15101305041) (lf 3457387)) (node (node (lf 48929945329673) (lf 136354475212896) (lf 48929945329673) (lf 48929945329673)) (node (lf 1777863) (lf 828753600833699860) (lf 1777863) (lf 1777863)) (lf 131957436039342) (lf 11543085063)) (node (node (lf 125905692565667) (lf 8486466160781729382484) (lf 125905692565667) (lf 125905692565667)) (lf 16040714439) (lf 2007277) (lf 10469212184))) (node (node (node (lf 2483101701) (lf 13690830888) (lf 2483101701) (lf 2483101701)) (node (lf 12550824099) (lf 1130514567479771162) (lf 12550824099) (lf 12550824099)) (lf 12691900407449987498008) (lf 3342663)) (node (node (lf 113261375733894) (lf 126456320278586) (lf 113261375733894) (lf 113261375733894)) (node (lf 5033730115) (lf 138004682817606) (lf 5033730115) (lf 5033730115)) (lf 1035953273856082082) (lf 3449251)) (node (node (lf 102264984453258) (lf 8855274924974350483510) (lf 102264984453258) (lf 102264984453258)) (node (lf 58829979607107) (lf 972878684648833046) (lf 58829979607107) (lf 58829979607107)) (lf 1666396739890462770) (lf 737291)) (node (node (lf 100617059360931) (lf 9150621006130030886998) (lf 100617059360931) (lf 100617059360931)) (lf 132506252353741) (lf 3350935) (lf 14227767320))) (node (node (node (lf 7231862348606289805445) (lf 117653784674344) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12886417590) (lf 138001058676774) (lf 12886417590) (lf 12886417590)) (lf 1558295504352788506) (lf 3490135)) (node (node (lf 1220629) (lf 13690945612) (lf 1220629) (lf 1220629)) (node (lf 11953868503918561476612) (lf 8191029983444245594120) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 16040911015) (lf 100064618266635)) (node (node (lf 4228112411) (lf 8412724203990356328502) (lf 4228112411) (lf 4228112411)) (node (lf 121510062301387) (lf 855785095410728998) (lf 121510062301387) (lf 121510062301387)) (lf 9224480056518695862450) (lf 16643981323)) (node (node (lf 102816082649251) (lf 1130507969201946632) (lf 102816082649251) (lf 102816082649251)) (lf 48933972369429) (lf 3326221) (lf 1116998268757737496))) (node (node (node (lf 106507) (lf 7822284272944942678060) (lf 106507) (lf 106507)) (node (lf 532539) (lf 1130511270018580522) (lf 532539) (lf 532539)) (lf 123160269340878) (lf 3440993)) (node (node (lf 116558702747780) (lf 123159664394326) (lf 116558702747780) (lf 116558702747780)) (node (lf 1630279) (lf 8191093036038052151308) (lf 1630279) (lf 1630279)) (lf 136355549855972) (lf 131950455947288)) (node (node (lf 3422904355) (lf 8855392024062220468288) (lf 3422904355) (lf 3422904355)) (node (lf 8707854109071898083468) (lf 972886383511928902) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16712130775) (lf 102263910383674)) (node (node (lf 11611185293) (lf 1130525561656688652) (lf 11611185293) (lf 11611185293)) (lf 1761367) (lf 3162395) (lf 1026943867054456856)))) (node (node (node (node (lf 1335431) (lf 131951865233436) (lf 1335431) (lf 1335431)) (node (lf 16174817455) (lf 1130514567211335702) (lf 16174817455) (lf 16174817455)) (lf 66526426882133) (lf 3309887)) (node (node (lf 918828891447050372) (lf 125356540198966) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105565935583414) (lf 1130514569895690302) (lf 105565935583414) (lf 105565935583414)) (lf 6913040483) (lf 3408241)) (node (node (lf 50029725442067) (lf 136354743648356) (lf 50029725442067) (lf 50029725442067)) (node (lf 14027366537) (lf 972878684514615316) (lf 14027366537) (lf 14027366537)) (lf 3014769) (lf 12214919222)) (node (node (lf 1026915284114751620) (lf 8412724220483030745172) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 62128917192783) (lf 25636552798) (lf 327704))) (node (node (node (lf 4630618117) (lf 15033172008) (lf 4630618117) (lf 4630618117)) (node (lf 11437512784544503578662) (lf 138004682457114) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15101272279) (lf 3178833)) (node (node (lf 1204243) (lf 112163071557696) (lf 1204243) (lf 1204243)) (node (lf 14161584323) (lf 138004682850378) (lf 14161584323) (lf 14161584323)) (lf 1603336999258325028) (lf 3187075)) (node (node (lf 1946378253) (lf 7896071254737473241142) (lf 1946378253) (lf 1946378253)) (node (lf 927853687049044106) (lf 8191327228716233981974) (lf 927853687049044106) (lf 927853687049044106)) (lf 2007251) (lf 15033524320)) (node (node (lf 1035927981531652230) (lf 126450951569498) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 5839167571) (lf 3383707) (lf 15301640216))) (node (node (node (lf 319495) (lf 105564659515436) (lf 319495) (lf 319495)) (node (lf 136352328261814) (lf 1130512369261789222) (lf 136352328261814) (lf 136352328261814)) (lf 15101304989) (lf 3342681)) (node (node (lf 46730922074117) (lf 13691076684) (lf 46730922074117) (lf 46730922074117)) (node (lf 15369543875) (lf 882806691161735176) (lf 15369543875) (lf 15369543875)) (lf 131407143297191) (lf 196619)) (node (node (lf 6375858207) (lf 864793389076840506) (lf 6375858207) (lf 6375858207)) (node (lf 121509793849485) (lf 936849888703545382) (lf 121509793849485) (lf 121509793849485)) (lf 2023543) (lf 954863185621057590)) (node (node (lf 837765199679471754) (lf 1130525561388253192) (lf 837765199679471754) (lf 837765199679471754)) (lf 12544182333624451366932) (lf 3260687) (lf 1026937269984591896))) (node (node (node (lf 1155211) (lf 9150503889449974857772) (lf 1155211) (lf 1155211)) (node (lf 532509) (lf 1130525563669954602) (lf 532509) (lf 532509)) (lf 14967029966) (lf 3375461)) (node (node (lf 47832447000599) (lf 131955757547606) (lf 47832447000599) (lf 47832447000599)) (node (lf 12027736550504854511622) (lf 936849886958714892) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1630361895557480490) (lf 10470121500)) (node (node (lf 15235063971) (lf 9150548936441364922432) (lf 15235063971) (lf 15235063971)) (node (lf 6376005711) (lf 972888582535184458) (lf 6376005711) (lf 6376005711)) (lf 16577650871) (lf 1117004866834595916)) (node (node (lf 1433647) (lf 1130496974890811412) (lf 1433647) (lf 1433647)) (lf 52232641372183) (lf 3293467) (lf 10469310492))))) (node (node (node (node (node (lf 286739) (lf 100066027552796) (lf 286739) (lf 286739)) (node (lf 1433767) (lf 1130514567077117972) (lf 1433767) (lf 1433767)) (lf 119311441649815) (lf 3309863)) (node (node (lf 24740152582149) (lf 8265105209906579554348) (lf 24740152582149) (lf 24740152582149)) (node (lf 4362592315) (lf 134703463465030) (lf 4362592315) (lf 4362592315)) (lf 193520556818512) (lf 3359079)) (node (node (lf 100065692762246) (lf 868442) (lf 100065692762246) (lf 100065692762246)) (node (lf 14027382981) (lf 828744804740546580) (lf 14027382981) (lf 14027382981)) (lf 15906676909) (lf 116557292929064)) (node (node (lf 15235113123) (lf 1080969471202115648) (lf 15235113123) (lf 15235113123)) (node (lf 14027448519) (lf 130856380727384) (lf 14027448519) (lf 14027448519)) (lf 206716307161176) (lf 1035945571099918422))) (node (node (node (lf 1335443) (lf 8412535038512355262492) (lf 1335443) (lf 1335443)) (node (lf 16107700396) (lf 1130493676758532122) (lf 16107700396) (lf 16107700396)) (lf 66526963769429) (lf 3195205)) (node (node (lf 647199) (lf 105565599039546) (lf 647199) (lf 647199)) (node (lf 21475369022) (lf 1130512371275055172) (lf 21475369022) (lf 21475369022)) (lf 6913024067) (lf 3391859)) (node (node (lf 85232590831888008332066826) (lf 16643981418) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14564335753) (lf 8191093041535610290198) (lf 14564335753) (lf 14564335753)) (lf 16175194321) (lf 13690830859)) (node (node (lf 56627600613411) (lf 1026938369496268886) (lf 56627600613411) (lf 56627600613411)) (lf 12396716473473078771728) (lf 3187075) (lf 963864884028997656))) (node (node (node (lf 13221568645) (lf 16643981352) (lf 13221568645) (lf 13221568645)) (node (lf 7010591510958326464662) (lf 1130512369127571492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16711885013) (lf 3391829)) (node (node (lf 10403094675) (lf 125357211287616) (lf 10403094675) (lf 10403094675)) (node (lf 14161633475) (lf 138004682965080) (lf 14161633475) (lf 14161633475)) (lf 9003074083391570215076) (lf 3408255)) (node (node (lf 86322065875085) (lf 864791191127326774) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535388921925) (lf 972878685588357156) (lf 44535388921925) (lf 44535388921925)) (lf 2023603) (lf 868359)) (node (node (lf 58827831877675) (lf 1103466580228128776) (lf 58827831877675) (lf 58827831877675)) (lf 14430150867) (lf 3293449) (lf 954865381221548056))) (node (node (node (lf 1630343) (lf 123156845821996) (lf 1630343) (lf 1630343)) (node (lf 3959840795) (lf 1130522264866586662) (lf 3959840795) (lf 3959840795)) (lf 53332690034775) (lf 3490139)) (node (node (lf 117108525670547) (lf 123159530176596) (lf 117108525670547) (lf 117108525670547)) (node (lf 15369674949) (lf 8191246156226359771144) (lf 15369674949) (lf 15369674949)) (lf 16712081639) (lf 117656804573208)) (node (node (lf 1835200) (lf 963872580879171642) (lf 1835200) (lf 1835200)) (node (lf 121509793800333) (lf 8191327237512327004198) (lf 121509793800333) (lf 121509793800333)) (lf 974951) (lf 1026920779659116598)) (node (node (lf 3020201997) (lf 1130496974353940492) (lf 3020201997) (lf 3020201997)) (lf 119311307415701) (lf 3227925) (lf 117653784674328)))) (node (node (node (node (lf 1106053) (lf 116558702215196) (lf 1106053) (lf 1106053)) (node (lf 12819226795) (lf 1130488178931875862) (lf 12819226795) (lf 12819226795)) (lf 8191327264458147414166) (lf 3260715)) (node (node (lf 81000834017446539126980612) (lf 102266795671606) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228341815) (lf 134704671424600) (lf 4228341815) (lf 4228341815)) (lf 15101321433) (lf 3359083)) (node (node (lf 13745439023113) (lf 126458870415456) (lf 13745439023113) (lf 13745439023113)) (node (lf 14564335815) (lf 7453223277486374420500) (lf 14564335815) (lf 14564335815)) (lf 131957436235982) (lf 125353386082344)) (node (node (lf 55528357437477) (lf 1035940071595622476) (lf 55528357437477) (lf 55528357437477)) (node (lf 14966972619) (lf 1071978771601145944) (lf 14966972619) (lf 14966972619)) (lf 2056379) (lf 1080990363466727526))) (node (node (node (lf 1089541) (lf 12214255656) (lf 1089541) (lf 1089541)) (node (lf 12550856883) (lf 138001058578458) (lf 12550856883) (lf 12550856883)) (lf 12691900407449987498068) (lf 3227975)) (node (node (lf 1433735) (lf 12482986042) (lf 1433735) (lf 1433735)) (node (lf 1581241) (lf 1130514570432561222) (lf 1581241) (lf 1581241)) (lf 15369789603) (lf 3375481)) (node (node (lf 85772310036618) (lf 837769592289312822) (lf 85772310036618) (lf 85772310036618)) (node (lf 1663051) (lf 882806692101259286) (lf 1663051) (lf 1663051)) (lf 974947) (lf 14362402902)) (node (node (lf 88858040197222780681601030) (lf 8412724221582542372950) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 132506252353743) (lf 3293443) (lf 12482723864))) (node (node (node (lf 11074183301) (lf 102260621656104) (lf 11074183301) (lf 11074183301)) (node (lf 9076653869361651826838) (lf 138004682539044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1558297154224275530) (lf 3359063)) (node (node (lf 12013723795) (lf 136352327729216) (lf 12013723795) (lf 12013723795)) (node (lf 55531042021443) (lf 828743704423596040) (lf 55531042021443) (lf 55531042021443)) (lf 15504007367) (lf 3539327)) (node (node (lf 121506572181645) (lf 8265105215404137693238) (lf 121506572181645) (lf 121506572181645)) (node (lf 1495239061920104460) (lf 8191327236412815376420) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1859795) (lf 16107044875)) (node (node (lf 90068884532267569981440010) (lf 1130496974085505032) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14430134419) (lf 3244301) (lf 954868679756480536))) (node (node (node (lf 9739988966106397196292) (lf 131952938975276) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1126004372998078618) (lf 134702523826218) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 6376087583) (lf 3318163)) (node (node (lf 116558702747794) (lf 131955623329876) (lf 116558702747794) (lf 116558702747794)) (node (lf 117111747289221) (lf 1071938084570038284) (lf 117111747289221) (lf 117111747289221)) (lf 1974501) (lf 126452897726488)) (node (node (lf 2886000675) (lf 9150503900445091135552) (lf 2886000675) (lf 2886000675)) (node (lf 8707800064226900869260) (lf 909834889216999492) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7986798647) (lf 1116992772206690358)) (node (node (lf 95119232770189) (lf 1130514566540247052) (lf 95119232770189) (lf 95119232770189)) (lf 9002984002601856041108) (lf 3277079) (lf 1080981565829988376)))) (node (node (node (node (lf 1597573) (lf 125354795368476) (lf 1597573) (lf 1597573)) (node (lf 16040583343) (lf 138001058545686) (lf 16040583343) (lf 16040583343)) (lf 9076798001593970114710) (lf 3522871)) (node (node (lf 112711552966797) (lf 117659958689846) (lf 112711552966797) (lf 112711552966797)) (node (lf 106115691372719) (lf 16443621560) (lf 106115691372719) (lf 106115691372719)) (lf 15101272273) (lf 3506539)) (node (node (lf 1261056275853262868) (lf 126459138850916) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 14564253833) (lf 7969741118750436147220) (lf 14564253833) (lf 14564253833)) (lf 131407076245678) (lf 11543830572)) (node (node (lf 125905692565637) (lf 963886875604074580) (lf 125905692565637) (lf 125905692565637)) (lf 16040845519) (lf 2007261) (lf 954848888546885656))) (node (node (node (lf 4630585349) (lf 14227767336) (lf 4630585349) (lf 4630585349)) (node (lf 12550824083) (lf 1130517866014703642) (lf 12550824083) (lf 12550824083)) (lf 123709622509781) (lf 3195211)) (node (node (lf 1140957193) (lf 12483117114) (lf 1140957193) (lf 1140957193)) (node (lf 5033746499) (lf 1130517869235929162) (lf 5033746499) (lf 5033746499)) (lf 1876069) (lf 3473785)) (node (node (lf 1286173) (lf 9150422830154240180278) (lf 1286173) (lf 1286173)) (node (lf 99739700883462732043010058) (lf 999900282413105174) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023669) (lf 1138778)) (node (node (lf 127005875298467) (lf 1026943867054456922) (lf 127005875298467) (lf 127005875298467)) (lf 16175079633) (lf 3449251) (lf 14362001432))) (node (node (node (lf 1105927) (lf 1117010363385823272) (lf 1105927) (lf 1105927)) (node (lf 136352328261814) (lf 1130507971215212582) (lf 136352328261814) (lf 136352328261814)) (lf 12765570287405265141786) (lf 3178841)) (node (node (lf 46730922074131) (lf 123158993305676) (lf 46730922074131) (lf 46730922074131)) (node (lf 11953940561512599404548) (lf 8191093033839028895752) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16577781959) (lf 9060024344)) (node (node (lf 6375596059) (lf 8486511180285328752694) (lf 6375596059) (lf 6375596059)) (node (lf 130306155323595) (lf 882806693175001126) (lf 130306155323595) (lf 130306155323595)) (lf 2040053) (lf 837769590141796359)) (node (node (lf 783720904639398026) (lf 1130512367248523272) (lf 783720904639398026) (lf 783720904639398026)) (lf 48933972254741) (lf 3162383) (lf 963886874261880856))) (node (node (node (lf 221195) (lf 864785692495446060) (lf 221195) (lf 221195)) (node (lf 483373) (lf 1130512369530224682) (lf 483373) (lf 483373)) (lf 15034212566) (lf 3473761)) (node (node (lf 47830433718291) (lf 125358687682646) (lf 47830433718291) (lf 47830433718291)) (node (lf 12027664488512300269574) (lf 828753600296828940) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 199018786078794) (lf 136348502523928)) (node (node (lf 11208532131) (lf 9150539929242110165056) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 999907981276201030) (lf 1695823) (lf 1695823)) (lf 16712130743) (lf 954875280248963148)) (node (node (lf 15906218125) (lf 138004682342412) (lf 15906218125) (lf 15906218125)) (lf 52232775721031) (lf 3195163) (lf 1080987063388209176)))) (node (node (node (node (lf 1597575) (lf 136349911810076) (lf 1597575) (lf 1597575)) (node (lf 16174817453) (lf 1130517865746268182) (lf 16174817453) (lf 16174817453)) (lf 48934106603545) (lf 3350935)) (node (node (lf 918828892453707914) (lf 126456051843126) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 105565935583406) (lf 1130517868430622782) (lf 105565935583406) (lf 105565935583406)) (lf 7181475939) (lf 3441009)) (node (node (lf 50031738724379) (lf 15435907174) (lf 50031738724379) (lf 50031738724379)) (node (lf 1777861) (lf 999900282278887444) (lf 1777861) (lf 1777861)) (lf 24696987728) (lf 12483354682)) (node (node (lf 125355399856260) (lf 8486511196778003169364) (lf 125355399856260) (lf 125355399856260)) (lf 62128917192781) (lf 25636552766) (lf 11543085080))) (node (node (node (lf 4630683653) (lf 15301640232) (lf 4630683653) (lf 4630683653)) (node (lf 11437512784544503578646) (lf 134702523777060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 136904298930391) (lf 3211601)) (node (node (lf 1543675923) (lf 116561118134336) (lf 1543675923) (lf 1543675923)) (node (lf 15235326147) (lf 1130522267685158992) (lf 15235326147) (lf 15235326147)) (lf 195719848296484) (lf 3219847)) (node (node (lf 1946329101) (lf 864791190053584950) (lf 1946329101) (lf 1946329101)) (node (lf 113263389532298) (lf 1071975468637028374) (lf 113263389532298) (lf 113263389532298)) (lf 2007219) (lf 15301927012)) (node (node (lf 22542605918217) (lf 131948912394330) (lf 22542605918217) (lf 22542605918217)) (lf 6107603027) (lf 3178761) (lf 15435874328))) (node (node (node (lf 581639) (lf 112161729380396) (lf 581639) (lf 581639)) (node (lf 16644571321) (lf 1103492970520854566) (lf 16644571321) (lf 16644571321)) (lf 14832804045) (lf 3359067)) (node (node (lf 46731190509573) (lf 131955086458956) (lf 46731190509573) (lf 46731190509573)) (node (lf 117111747289283) (lf 891813890416492552) (lf 117111747289283) (lf 117111747289283)) (lf 9076870067985174806694) (lf 1138712)) (node (node (lf 15101075613) (lf 8486367067296275890234) (lf 15101075613) (lf 15101075613)) (node (lf 130305886871693) (lf 972878685722574886) (lf 130305886871693) (lf 130305886871693)) (lf 991351) (lf 963870384875814966)) (node (node (lf 1417261) (lf 138004682309640) (lf 1417261) (lf 1417261)) (lf 1531270608053633044) (lf 3293455) (lf 1035944469373550616))) (node (node (node (lf 1269899) (lf 7896161321232462676012) (lf 1269899) (lf 1269899)) (node (lf 368669) (lf 138004682588202) (lf 368669) (lf 368669)) (lf 1843297) (lf 3391845)) (node (node (lf 84022336846697872777953286) (lf 136353804124246) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 98531217821735768159698950) (lf 972878683977744396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16175177957) (lf 918820094950866972)) (node (node (lf 11476983971) (lf 1008911876090445888) (lf 11476983971) (lf 11476983971)) (node (lf 5302214727) (lf 130855441203274) (lf 5302214727) (lf 5302214727)) (lf 1117028512710705334) (lf 963886877550231636)) (node (node (lf 3154468903) (lf 134702523645972) (lf 3154468903) (lf 3154468903)) (lf 103367511432038939215151126) (lf 3326235) (lf 94568469331996))))) (node (node (node (node (node (lf 548883) (lf 102265050841116) (lf 548883) (lf 548883)) (node (lf 1564847) (lf 1130517865612050452) (lf 1564847) (lf 1564847)) (lf 122609976631495) (lf 3424553)) (node (node (lf 42334217805837) (lf 9150548925446248644652) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362592311) (lf 134703731900490) (lf 4362592311) (lf 4362592311)) (lf 193520556769360) (lf 3408231)) (node (node (lf 117657878806662) (lf 16107044954) (lf 117657878806662) (lf 117657878806662)) (node (lf 14564253893) (lf 6051225691885624573972) (lf 14564253893) (lf 14564253893)) (lf 15906480301) (lf 116553870016523)) (node (node (lf 8338730055520019054755) (lf 1116998268758081600) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966989007) (lf 130856783380574) (lf 14966989007) (lf 14966989007)) (lf 25233924184) (lf 1117010364392734806))) (node (node (node (lf 1597587) (lf 8486421093999130017820) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 1130494776270176282) (lf 1466419) (lf 1466419)) (lf 53332287332377) (lf 3342661)) (node (node (lf 81605370723245044590002182) (lf 112162668904506) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953575609) (lf 1130525565414785092) (lf 12953575609) (lf 12953575609)) (lf 6913024035) (lf 3424627)) (node (node (lf 85232590957989897477251082) (lf 136355548954736) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1712265) (lf 828753600967917590) (lf 1712265) (lf 1712265)) (lf 1974509) (lf 14228185172)) (node (node (lf 56628003282983) (lf 1035945568885227606) (lf 56628003282983) (lf 56628003282983)) (lf 14027448525) (lf 3195139) (lf 1008900880973791256))) (node (node (node (lf 10000375941) (lf 837769590141796392) (lf 10000375941) (lf 10000375941)) (node (lf 9076653869361651925158) (lf 1130514568150859812) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16711950553) (lf 3424597)) (node (node (lf 12013707411) (lf 126456722931776) (lf 12013707411) (lf 12013707411)) (node (lf 15235375299) (lf 134706148130910) (lf 15235375299) (lf 15235375299)) (lf 1892455) (lf 3441023)) (node (node (lf 10537312397) (lf 8855301946572114755638) (lf 10537312397) (lf 10537312397)) (node (lf 44535388921869) (lf 999900283352629284) (lf 44535388921869) (lf 44535388921869)) (lf 2056419) (lf 1106026)) (node (node (lf 90067113590792198824411146) (lf 1130488177992351752) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14295916739) (lf 3326217) (lf 963872580610506776))) (node (node (node (lf 1122313) (lf 125355869110316) (lf 1122313) (lf 1122313)) (node (lf 34638576050203) (lf 1103503965637296166) (lf 34638576050203) (lf 34638576050203)) (lf 6510338139) (lf 3211615)) (node (node (lf 117108525670533) (lf 125358553464916) (lf 117108525670533) (lf 117108525670533)) (node (lf 14295801989) (lf 8191327221019652587528) (lf 14295801989) (lf 14295801989)) (lf 1974503) (lf 9060433944)) (node (node (lf 1335331) (lf 1116994970223198266) (lf 1335331) (lf 1335331)) (node (lf 130305886822541) (lf 891817192172601406) (lf 130305886822541) (lf 130305886822541)) (lf 974935) (lf 1035927978913873974)) (node (node (lf 11611234469) (lf 134702523580428) (lf 11611234469) (lf 11611234469)) (lf 121510330671253) (lf 3162391) (lf 1008923970718318616)))) (node (node (node (node (lf 1138821) (lf 117658213859356) (lf 1138821) (lf 1138821)) (node (lf 16040452267) (lf 1130494776001740822) (lf 16040452267) (lf 16040452267)) (lf 9076798002144061571222) (lf 3309867)) (node (node (lf 95118293049477) (lf 105565330604086) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228341807) (lf 138003206307928) (lf 4228341807) (lf 4228341807)) (lf 15101321425) (lf 3391851)) (node (node (lf 48929945346069) (lf 15033253984) (lf 48929945346069) (lf 48929945346069)) (node (lf 1712327) (lf 7674584206371291693076) (lf 1712327) (lf 1712327)) (lf 131957436235950) (lf 126452897726504)) (node (node (lf 55528088969221) (lf 963886874530332756) (lf 55528088969221) (lf 55528088969221)) (lf 16040714443) (lf 2056429) (lf 136348502524010))) (node (node (node (lf 872488965) (lf 12482723880) (lf 872488965) (lf 872488965)) (node (lf 12282388643) (lf 1130507970409906202) (lf 12282388643) (lf 12282388643)) (lf 12691792317210438565912) (lf 3260743)) (node (node (lf 1695879) (lf 123157785346106) (lf 1695879) (lf 1695879)) (node (lf 1597507) (lf 1130517868967493702) (lf 1597507) (lf 1597507)) (lf 15504007363) (lf 3408249)) (node (node (lf 102265051635850) (lf 8486340043499488362550) (lf 102265051635850) (lf 102265051635850)) (node (lf 58829979623499) (lf 891813891356016662) (lf 58829979623499) (lf 58829979623499)) (lf 974931) (lf 14362001419)) (node (node (lf 88859811084653856798556166) (lf 8855446079352376918102) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15101206733) (lf 3318163) (lf 12885426200))) (node (node (node (lf 13221666949) (lf 105559156588584) (lf 13221666949) (lf 13221666949)) (node (lf 9076653868811560468630) (lf 1130496976098770982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1558297154224275482) (lf 3408215)) (node (node (lf 14161207443) (lf 116561923440716) (lf 14161207443) (lf 14161207443)) (node (lf 55531042086981) (lf 6124994647185017716744) (lf 55531042086981) (lf 55531042086981)) (lf 15504007335) (lf 9060024331)) (node (node (lf 990878240020267148) (lf 8486466144289054965814) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1495237412451287052) (lf 1071975469576552484) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1859763) (lf 16107266160)) (node (node (lf 102816082665643) (lf 134702523547656) (lf 102816082665643) (lf 102816082665643)) (lf 963886882651390098) (lf 3260685) (lf 963875879145439256))) (node (node (node (lf 9740061023700435124228) (lf 136350985551916) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1126004372998013082) (lf 138001058709546) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 105784551419033653416149022) (lf 3375457)) (node (node (lf 116558232961156) (lf 136353669906516) (lf 116558232961156) (lf 116558232961156)) (node (lf 125907840311429) (lf 828744804203675660) (lf 125907840311429) (lf 125907840311429)) (lf 2040037) (lf 9060565016)) (node (node (lf 3422871587) (lf 7896161332227578953792) (lf 3422871587) (lf 3422871587)) (node (lf 8707854109071898132620) (lf 936856486981271620) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7986667575) (lf 918836587893719098)) (node (node (lf 130303739125925) (lf 1103496267310956556) (lf 130303739125925) (lf 130303739125925)) (lf 9003002017000365523092) (lf 3326231) (lf 1117010363385823256)))) (node (node (node (node (lf 1138823) (lf 126454307012636) (lf 1138823) (lf 1138823)) (node (lf 12953444525) (lf 1130507970141470742) (lf 12953444525) (lf 12953444525)) (lf 1777753) (lf 3309885)) (node (node (lf 774704907278172292) (lf 12214550582) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105015911309487) (lf 16846274744) (lf 105015911309487) (lf 105015911309487)) (lf 1013431976714764496) (lf 3285391)) (node (node (lf 1261056275853262856) (lf 15301689444) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1630345) (lf 1071947980711706644) (lf 1630345) (lf 1630345)) (lf 1974385) (lf 11543085067)) (node (node (lf 94569074278532) (lf 8855401042256591503444) (lf 94569074278532) (lf 94569074278532)) (lf 8781650092566125297862) (lf 1941725) (lf 963856087935844376))) (node (node (node (lf 1409392645) (lf 14362001448) (lf 1409392645) (lf 1409392645)) (node (lf 1499191) (lf 1130522264061280282) (lf 1499191) (lf 1499191)) (lf 14564384981) (lf 3457357)) (node (node (lf 5435957261) (lf 131953878499386) (lf 5435957261) (lf 5435957261)) (node (lf 13356277955) (lf 1130525565817438282) (lf 13356277955) (lf 13356277955)) (lf 195719848542276) (lf 3506553)) (node (node (lf 15944730714125) (lf 7527136373262611120182) (lf 15944730714125) (lf 15944730714125)) (node (lf 113813212455107) (lf 130854232965142) (lf 113813212455107) (lf 113813212455107)) (lf 2056437) (lf 15033491552)) (node (node (lf 819750800901554310) (lf 1080987063388209242) (lf 819750800901554310) (lf 819750800901554310)) (lf 1080987069898670284) (lf 3482023) (lf 737304))) (node (node (node (lf 73735) (lf 100067101294636) (lf 73735) (lf 73735)) (node (lf 136352328261814) (lf 1103489671985922086) (lf 136352328261814) (lf 136352328261814)) (lf 15101305045) (lf 3227993)) (node (node (lf 46731190509587) (lf 125358016593996) (lf 46731190509587) (lf 46731190509587)) (node (lf 11953940565910645915652) (lf 828753600028393480) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 131407143526599) (lf 196615)) (node (node (lf 4228112407) (lf 9150620988537844842550) (lf 4228112407) (lf 4228112407)) (node (lf 114912724082829) (lf 891813892429758502) (lf 114912724082829) (lf 114912724082829)) (lf 2007269) (lf 837769595577647158)) (node (node (lf 837765199746654346) (lf 1130514566271811592) (lf 837765199746654346) (lf 837765199746654346)) (lf 1531272257522516036) (lf 3211535) (lf 116554273030168))) (node (node (node (lf 352267) (lf 918828888023990316) (lf 352267) (lf 352267)) (node (lf 483357) (lf 1130514568553513002) (lf 483357) (lf 483357)) (lf 15034212558) (lf 3490145)) (node (node (lf 30238650343447) (lf 126458199326806) (lf 30238650343447) (lf 30238650343447)) (node (lf 12027736546106338197510) (lf 882806691430170636) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 199018786078762) (lf 10470088732)) (node (node (lf 11476967587) (lf 8412679173491640680512) (lf 11476967587) (lf 11476967587)) (node (lf 5436465227) (lf 130855172767814) (lf 5436465227) (lf 5436465227)) (lf 16577781975) (lf 963882479503720524)) (node (node (lf 130303739076749) (lf 1130488178797658132) (lf 130303739076749) (lf 130303739076749)) (lf 52232775720983) (lf 3244315) (lf 1117015860944044056)))) (node (node (node (node (lf 1204363) (lf 7822239228152575868956) (lf 1204363) (lf 1204363)) (node (lf 12886327468) (lf 1130525562327777302) (lf 12886327468) (lf 12886327468)) (lf 66526963769431) (lf 3440961)) (node (node (lf 7527046286980775231620) (lf 12214681654) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105565935550638) (lf 1130525565012131902) (lf 105565935550638) (lf 105565935550638)) (lf 6778806339) (lf 3457393)) (node (node (lf 50031738740763) (lf 131956831289446) (lf 50031738740763) (lf 50031738740763)) (node (lf 14564237449) (lf 8191327227616722354196) (lf 14564237449) (lf 14564237449)) (lf 24696987728) (lf 12483387450)) (node (node (lf 1026915284114751620) (lf 8855446078252865290324) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 62128917192721) (lf 210014640521278) (lf 819749693805658136))) (node (node (node (lf 9463472261) (lf 15435874344) (lf 9463472261) (lf 9463472261)) (node (lf 105015777091751) (lf 138001058660388) (lf 105015777091751) (lf 105015777091751)) (lf 16711885015) (lf 3244369)) (node (node (lf 1812111379) (lf 117660629778496) (lf 1812111379) (lf 1812111379)) (node (lf 13624729795) (lf 1130525566220091472) (lf 13624729795) (lf 13624729795)) (lf 15369789605) (lf 3416479)) (node (node (lf 10537361557) (lf 8265006136212335362102) (lf 10537361557) (lf 10537361557)) (node (lf 112163810721930) (lf 828753601236353050) (lf 112163810721930) (lf 112163810721930)) (lf 2056439) (lf 15301640203)) (node (node (lf 162730472685604) (lf 1130480481410842632) (lf 162730472685604) (lf 162730472685604)) (lf 5704933443) (lf 3211529) (lf 868376))) (node (node (node (lf 1122439) (lf 116559775957036) (lf 1122439) (lf 1122439)) (node (lf 1531963) (lf 1130514568285077542) (lf 1531963) (lf 1531963)) (lf 14832803997) (lf 3391835)) (node (node (lf 10182728842672787832836) (lf 136353133035596) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 125907840311491) (lf 936849886690279432) (lf 125907840311491) (lf 125907840311491)) (lf 16175128805) (lf 100064618266648)) (node (node (lf 1573020) (lf 9150449853951027707962) (lf 1573020) (lf 1573020)) (node (lf 130306155323589) (lf 999900283486847014) (lf 130306155323589) (lf 130306155323589)) (lf 8121147495) (lf 100064618561590)) (node (node (lf 3020251173) (lf 1130488178260787212) (lf 3020251173) (lf 3020251173)) (lf 119311307530389) (lf 3326223) (lf 116555346771992))) (node (node (node (lf 1400971) (lf 8265096202707324796972) (lf 1400971) (lf 1400971)) (node (lf 1423172670513840156) (lf 134702926594110) (lf 1423172670513840156) (lf 1423172670513840156)) (lf 53332690018385) (lf 3424613)) (node (node (lf 84023517438318590189256710) (lf 15033172058) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15503843527) (lf 7969903243938975268876) (lf 15503843527) (lf 15503843527)) (lf 16175177933) (lf 963856091224653852)) (node (node (lf 12013854883) (lf 1026926274868363328) (lf 12013854883) (lf 12013854883)) (node (lf 6375989323) (lf 972891881070067792) (lf 6375989323) (lf 6375989323)) (lf 2039929) (lf 1035944471588290644)) (node (node (lf 4228243499) (lf 138001058529300) (lf 4228243499) (lf 4228243499)) (lf 119311441748119) (lf 3195173) (lf 7527046286976412385308))))) (node (node (node (node (node (lf 548899) (lf 105563585773596) (lf 548899) (lf 548899)) (node (lf 1958063) (lf 1103500665894404116) (lf 1958063) (lf 1958063)) (lf 122609976533143) (lf 3522857)) (node (node (lf 80999653353768227677749252) (lf 9150593961442522431532) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362592303) (lf 138002266783818) (lf 4362592303) (lf 4362592303)) (lf 123710025212121) (lf 3424615)) (node (node (lf 963870385950048390) (lf 16643981402) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630405) (lf 7231862348601457147924) (lf 1630405) (lf 1630405)) (lf 1080994217999302828) (lf 117656804573224)) (node (node (lf 1351717) (lf 963882476483821644) (lf 1351717) (lf 1351717)) (node (lf 16040730831) (lf 7969930296323065118788) (lf 16040730831) (lf 16040730831)) (lf 16711884985) (lf 1035951068658057312))) (node (node (node (lf 1597603) (lf 8265096193911231774748) (lf 1597603) (lf 1597603)) (node (lf 3959873587) (lf 1130496975293464602) (lf 3959873587) (lf 3959873587)) (lf 66526426865689) (lf 3162439)) (node (node (lf 1433739) (lf 116560715481146) (lf 1433739) (lf 1433739)) (node (lf 12953575609) (lf 134706147917892) (lf 12953575609) (lf 12953575609)) (lf 15504023779) (lf 3473779)) (node (node (lf 85232590957989897410068490) (lf 7527109351664846848054) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1777801) (lf 8191102048734865047574) (lf 1777801) (lf 1777801)) (lf 16175177937) (lf 14227767307)) (node (node (lf 56628540153895) (lf 1080981565830021206) (lf 56628540153895) (lf 56628540153895)) (lf 132505178595533) (lf 3252619) (lf 1116987273641295896))) (node (node (node (lf 11074117765) (lf 864791188308672552) (lf 11074117765) (lf 11074117765)) (node (lf 9076653869361651925142) (lf 1103496268921569316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1117015867454570708) (lf 3473749)) (node (node (lf 14161191059) (lf 12885770304) (lf 14161191059) (lf 14161191059)) (node (lf 1613893) (lf 138004683014238) (lf 1613893) (lf 1613893)) (lf 1612353544697692230) (lf 3473791)) (node (node (lf 14832345237) (lf 9150449851752004452406) (lf 14832345237) (lf 14832345237)) (node (lf 42336231399437) (lf 8191237164420267802660) (lf 42336231399437) (lf 42336231399437)) (lf 2056403) (lf 868363)) (node (node (lf 90068884478223274941366282) (lf 1130493675550572552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14295916691) (lf 3178765) (lf 102260621656088))) (node (node (node (lf 22541666164741) (lf 126455380754476) (lf 22541666164741) (lf 22541666164741)) (node (lf 105015911211163) (lf 1130525563401519142) (lf 105015911211163) (lf 105015911211163)) (lf 6510338135) (lf 3244383)) (node (node (lf 85771907383428) (lf 126458065109076) (lf 85771907383428) (lf 85771907383428)) (node (lf 15369543813) (lf 828743704692031500) (lf 15369543813) (lf 15369543813)) (lf 2040039) (lf 9328869400)) (node (node (lf 2617548835) (lf 918839883140268096) (lf 2617548835) (lf 2617548835)) (node (lf 8707854109071898132676) (lf 972881985465417790) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 974903) (lf 100064887128118)) (node (node (lf 11611234445) (lf 1130507969470382092) (lf 11611234445) (lf 11611234445)) (lf 9003002018649834406084) (lf 3211543) (lf 1035945568885194776)))) (node (node (node (node (lf 1204357) (lf 10469720092) (lf 1204357) (lf 1204357)) (node (lf 12819226791) (lf 1130496975025029142) (lf 12819226791) (lf 12819226791)) (lf 9076770979996205891734) (lf 3359031)) (node (node (lf 112710479093893) (lf 112162400469046) (lf 112710479093893) (lf 112710479093893)) (node (lf 96111964126363120197550110) (lf 134705074077790) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15101305049) (lf 3441003)) (node (node (lf 48929945346057) (lf 131956428636256) (lf 48929945346057) (lf 48929945346057)) (node (lf 14027382921) (lf 8191093040436098662420) (lf 14027382921) (lf 14027382921)) (lf 1080995317645164718) (lf 131950455947304)) (node (node (lf 88255274378863047984037892) (lf 8265105231896812109908) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14966972615) (lf 2056413) (lf 136348770959466))) (node (node (node (lf 1409359877) (lf 12885426216) (lf 1409359877) (lf 1409359877)) (node (lf 12282388627) (lf 1130512368456482842) (lf 12282388627) (lf 12282388627)) (lf 12691900403601495457816) (lf 3293511)) (node (node (lf 1695919) (lf 125356808634426) (lf 1695919) (lf 1695919)) (node (lf 4765294659) (lf 1130525565549002822) (lf 4765294659) (lf 4765294659)) (lf 15504007331) (lf 3424633)) (node (node (lf 837755303000948874) (lf 837769593363054646) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 58829979639883) (lf 936849887629803542) (lf 58829979639883) (lf 58829979639883)) (lf 811091) (lf 1106010)) (node (node (lf 88859811120685952352403462) (lf 9150593984532266614870) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 16174948557) (lf 3326211) (lf 13690830872))) (node (node (node (lf 13221798021) (lf 1026932871938015272) (lf 13221798021) (lf 13221798021)) (node (lf 136902151184567) (lf 134702523793446) (lf 136902151184567) (lf 136902151184567)) (lf 1558297154224209946) (lf 3424599)) (node (node (lf 14161240211) (lf 117661435084876) (lf 14161240211) (lf 14161240211)) (node (lf 55531042021381) (lf 828744803935240200) (lf 55531042021381) (lf 55531042021381)) (lf 16040911047) (lf 1105931)) (node (node (lf 2080595991) (lf 9150548930943806783542) (lf 2080595991) (lf 2080595991)) (node (lf 114912724082885) (lf 828755801064947750) (lf 114912724082885) (lf 114912724082885)) (lf 1728691) (lf 16644104312)) (node (node (lf 102815948431523) (lf 138001058430984) (lf 102815948431523) (lf 102815948431523)) (lf 1744981) (lf 3293453) (lf 105560230330392))) (node (node (node (lf 9195012228) (lf 7822239236948668891180) (lf 9195012228) (lf 9195012228)) (node (lf 1126002723126591642) (lf 1130507971483648042) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 123710025162959) (lf 3408225)) (node (node (lf 954848892909928580) (lf 14362034262) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8412670172895966150788) (lf 7231862344203410636812) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2040049) (lf 9329000472)) (node (node (lf 6644097059) (lf 954868681233039424) (lf 6644097059) (lf 6644097059)) (node (lf 8707854107422429315212) (lf 936857586492899398) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16712130791) (lf 102263910252602)) (node (node (lf 130303739125901) (lf 1130517865075179532) (lf 130303739125901) (lf 130303739125901)) (lf 9003002018649834291348) (lf 3490073) (lf 123151745499160)))) (node (node (node (node (lf 1204359) (lf 10469851164) (lf 1204359) (lf 1204359)) (node (lf 16174669997) (lf 1130512368188047382) (lf 16174669997) (lf 16174669997)) (lf 53332287348821) (lf 3277119)) (node (node (lf 918820095354028164) (lf 123157516910646) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 864796144299327662) (lf 1130512370872401982) (lf 864796144299327662) (lf 864796144299327662)) (lf 1859683) (lf 3375473)) (node (node (lf 1269787) (lf 131956697071716) (lf 1269787) (lf 1269787)) (node (lf 1712325) (lf 936849887495585812) (lf 1712325) (lf 1712325)) (lf 24696987728) (lf 11543863340)) (node (node (lf 125355869642914) (lf 9150548947436481200212) (lf 125355869642914) (lf 125355869642914)) (lf 1712209) (lf 137455329968348) (lf 85767946993688))) (node (node (node (lf 2483134469) (lf 737320) (lf 2483134469) (lf 2483134469)) (node (lf 34638307581975) (lf 1130525562596212762) (lf 34638307581975) (lf 34638307581975)) (lf 136903762043093) (lf 3490125)) (node (node (lf 5435957257) (lf 136351925076026) (lf 5435957257) (lf 5435957257)) (node (lf 13624713411) (lf 134706147967050) (lf 13624713411) (lf 13624713411)) (lf 195719848542244) (lf 3539321)) (node (node (lf 1946378261) (lf 7822284278442500816950) (lf 1946378261) (lf 1946378261)) (node (lf 927853687049044106) (lf 7305766419586253045782) (lf 927853687049044106) (lf 927853687049044106)) (lf 2007267) (lf 15033171979)) (node (node (lf 1035923583015338118) (lf 1117015860944044122) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1728595) (lf 3514795) (lf 15033171992))) (node (node (node (lf 188423) (lf 102266124582956) (lf 188423) (lf 188423)) (node (lf 16644513974) (lf 1103490771497566246) (lf 16644513974) (lf 16644513974)) (lf 15101305037) (lf 3277145)) (node (node (lf 46731190542357) (lf 126457528238156) (lf 46731190542357) (lf 46731190542357)) (node (lf 14295802051) (lf 855785093397463048) (lf 14295802051) (lf 14295802051)) (lf 135805726941383) (lf 1105944)) (node (node (lf 6375596055) (lf 7896071256936496496698) (lf 6375596055) (lf 6375596055)) (node (lf 112713566560397) (lf 909828290939273254) (lf 112713566560397) (lf 112713566560397)) (lf 2007253) (lf 918834388870463542)) (node (node (lf 837764100167843978) (lf 1130517864806744072) (lf 837764100167843978) (lf 837764100167843978)) (lf 1531272257522515988) (lf 3244303) (lf 1008922871206674456))) (node (node (node (lf 614411) (lf 8265060173910305767468) (lf 614411) (lf 614411)) (node (lf 532525) (lf 1130517867088445482) (lf 532525) (lf 532525)) (lf 123160269340878) (lf 3514795)) (node (node (lf 47830836387863) (lf 14362165334) (lf 47830836387863) (lf 47830836387863)) (node (lf 12027736550504384708614) (lf 909828289194442764) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 199018785882154) (lf 10469212171)) (node (node (lf 12013838499) (lf 8486466149786613104704) (lf 12013838499) (lf 12013838499)) (node (lf 5436465223) (lf 936859785516154954) (lf 5436465223) (lf 5436465223)) (lf 16577781943) (lf 112159514902604)) (node (node (lf 1062944631225090188) (lf 1103472078591655956) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 48934106488855) (lf 3277083) (lf 1117019159478976536)))) (node (node (node (node (lf 1335435) (lf 7896026204447548293148) (lf 1335435) (lf 1335435)) (node (lf 16107552940) (lf 134706147541014) (lf 16107552940) (lf 16107552940)) (lf 53332287348761) (lf 3547567)) (node (node (lf 253969) (lf 131953610063926) (lf 253969) (lf 253969)) (node (lf 105015844192430) (lf 138004682752062) (lf 105015844192430) (lf 105015844192430)) (lf 6778806307) (lf 3482023)) (node (node (lf 50031738707987) (lf 136354877866086) (lf 50031738707987) (lf 50031738707987)) (node (lf 1613961) (lf 1071975468502810644) (lf 1613961) (lf 1613961)) (lf 16175194321) (lf 12886007872)) (node (node (lf 125355869642884) (lf 9150593983432754987092) (lf 125355869642884) (lf 125355869642884)) (lf 12396644407632502292496) (lf 25636356158) (lf 864785690750451736))) (node (node (node (lf 10000343173) (lf 868392) (lf 10000343173) (lf 10000343173)) (node (lf 105015777091735) (lf 1103489671851704356) (lf 105015777091735) (lf 105015777091735)) (lf 15101272277) (lf 3342673)) (node (node (lf 1812127763) (lf 12885639232) (lf 1812127763) (lf 1812127763)) (node (lf 14161600707) (lf 138004682899536) (lf 14161600707) (lf 14161600707)) (lf 15369543845) (lf 3359103)) (node (node (lf 10537361549) (lf 8412580088802280210486) (lf 10537361549) (lf 10537361549)) (node (lf 113263322349706) (lf 972878684917268506) (lf 113263322349706) (lf 113263322349706)) (lf 2023651) (lf 15436144742)) (node (node (lf 162730472685576) (lf 1103464381204840456) (lf 162730472685576) (lf 162730472685576)) (lf 6107619411) (lf 3227913) (lf 16107044888))) (node (node (node (lf 1237127) (lf 117659287601196) (lf 1237127) (lf 1237127)) (node (lf 4228341803) (lf 1130517866820010022) (lf 4228341803) (lf 4228341803)) (lf 14832738461) (lf 3440987)) (node (node (lf 83418980732527781374738436) (lf 117661971955796) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 14295867589) (lf 972878683709308936) (lf 14295867589) (lf 14295867589)) (lf 16711999717) (lf 112159246352408)) (node (node (lf 1835164) (lf 918836585679126586) (lf 1835164) (lf 1835164)) (node (lf 114912724033677) (lf 130854233096230) (lf 114912724033677) (lf 114912724033677)) (lf 8121147479) (lf 100064886997046)) (node (node (lf 24741897609229) (lf 1103472078054785036) (lf 24741897609229) (lf 24741897609229)) (lf 117112149942421) (lf 3178773) (lf 1080980466318344216))) (node (node (node (lf 1663115) (lf 954857686116761644) (lf 1663115) (lf 1663115)) (node (lf 1564735) (lf 138001461477438) (lf 1564735) (lf 1564735)) (lf 1585320401457315920) (lf 3457381)) (node (node (lf 84023517546408279781031942) (lf 15301640282) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15503909063) (lf 6051207677487115059220) (lf 15503909063) (lf 15503909063)) (lf 16175177901) (lf 1105960)) (node (node (lf 15235080355) (lf 1035933474257322048) (lf 15235080355) (lf 15235080355)) (node (lf 6375989319) (lf 999913478834339920) (lf 6375989319) (lf 6375989319)) (lf 206716307161176) (lf 117656804606038)) (node (node (lf 4228243495) (lf 1130507970007253012) (lf 4228243495) (lf 4228243495)) (lf 122610110881991) (lf 3309861) (lf 7822194192156302082076))))))
set_option maxRecDepth 524288 in
private def p25579 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x81414d460787760f52151c0750389068641f8239146a019c64981a0837b162c13888b28343067c2a4853d0b16306c00b8c41048e09340d082ab040608840db84e3037a181c302861f0d621adc30e8c13130a259414182a2946b162c51a8273116528d6033807b030e311c60d802310d216342c581f7145708040ec49f58b16329a033ca3513ea019c3e7c05d18ad019e4e28067192e019c11c85490a7a1f3c15582468f9f019c11c85490a7a1f3c0e3c2ab0489019e11c81c71882019c3e785490a7a09144a1c58704b51f3e11c82411455019e41f81c718821f3c0338069146a27d44a182030442087428a81db02c6057423d8493091604cc0a28a33146e27741bc83a300e2021c654c63f1447186c2e847cf945a162c3e741c7988228d44fa883f0b1e14d42a38a2d195228944a181bb03fe0304511804b01da039c1f38133097e065c0cd81db03e207940b289dd144e313c059802d038e021c2e7c60d0cd6173a654c2030442148451c4c7180f207c46384ca580822f123e7c7c905061f3a51acca50472162c45988c70f7a28ac141825b145a08fc505810d0b0e28d2653c17b04120762652c2ab1455328e3de88e901ae205a618c20303691afe0528c3100d508e644e86bf051608e2650c207191d327e1dd8427181530a61018c2897bf2f7c24046cb818604f4097423984721afe2c588b2847322741388239118d197636186138d7a197211cc6bf124608e448185670c26187c3658c9f0b3908e61138567107e08e40d384e712351afe2b389030b021aac36086bf1812327e13a8465102e056c4864c9d89022f7c2c146af8d621aba64dca2d033e285264cc6510cee1b22321c6bd0c85250e5128a2d0a9214f42c58a0b049a08dc4a1892e992f0a94515494385160a0c4a14c958aca119c2ce4c938046306a648c07b0b1600b401789e713fe030c0a1812e991f0e1c28fc51f0a21323636086bf181117862f086bb0b792ede5db89c499170e1c0584c8985660022643c51309ca14422edc05f0bb53216007806e990729d45ec8a7298f30cec63c8341005a0222640ca0f13f2272c63fc10b01f516fe35485be98fb015c0528c5301fd31ee249816298f301fc5ec833b13d20d545564c778b16152429e8c3f04920a7a2e4c6bb0b9131d65ca867898e72ab42038abc98e3011c04a4407871e101a637c5d30d72171a636c049013131ae03c803d012930ee2c7803d007e05322eec381187516c631880a50b621772634c5d70149319e05282f50bae3196354862a98c7016402d8a58987701e461d4c6185660fe417d4c5f8046076262ec15b08e9101e2038478833f01ec0cf4c5b97b22aba62cc5e901f5315e01f806e98a331440524c558d5217a2629c5e90d52175a628c5d917a203ea627c07300ea289a617c079028a30ba626c6b90bc9312e030806e986330c42dd45f78d2a17da624c14f01f5311e09f812c97771aec2f9462786822f641ab835515622aa455f805b06ee0abc2d18ac7071611d423c847b07e22eea2d3c6b90c4d168e1bb805b02a602942e985d70b46169c31c862b073e118c1794c458be6310e35d85d49883162c10282a9053504b62c5807b025930fe2c582a7053530f635d85e098770d5419d4bcb80fe2f2a61cc03d00dd30de2798c338d86180e35e868c8bb708fc08145ad8c0602942d685da833f162c6194197832e00440cf4c3580f630ce064813098631ae42e94c2f808a0252616c37f06fa30ae5588bd9157130a60b981b4984f01841078173036d3096363869d8a3216d62da869c9847156c603859a9843004c0138194983f163c2a3853505c60f9a60ec39706cd306e2c58c1980f604c260bc27f173130561c784789733156c5cc45b98d7e16e43558c138ab61602608c6bf0b72303e3558580981b155c16f845b07cd05fe2ab84370b1105f60be817f0aa1302e1eb85b78c92160c2db86b4980f301c35f4c098ab61672603c5b90d56160a602c5730aa6093c2c44c038ab6160a600cbcd00512ffe2b3859c8c1f1b043074bfd8c861af43374bfb87760f5a11dc0f904751a9635285308c8b1ac432245ef8b6e17ba5fcc6410cb71b0432d46118cb61b0435545b38b66184411d4bf78a62197c35886a497eb1904325c6c10c952fce2c5826b04da08c40e94bf1804600942584bef8ada107c5f6c0f907f52fae2a2853717512fa610481d297cf116c28082e906cd2f962cc85170d7e1b0434b4be38afe2f8623f8bdf8d5e1ac43384bdd87720f525edc0c501cd0cde15e833697b301fc1c482bd067d2f5e06080e697ab039c011819a84df162c1374bd38c5a2f4634a85ea979f02a40568028979b05dc0bc855097970e2c19f4bc9872602c25e3c38508e1120e2328482978b01740374bc3818203a25e0c45706e12efe2828596977b0aac1104bbb85e610461cf86270d7218e219bc07f07120cda205c4110a82102a5dcc4910b2d2ede4ea844913b12ed6181840a975f01fc15b8bae976712345d8c38508e92ebe1a78381066d2eb62b084290b052eae2a385391753117c2cb4ba7865a13da5d2c581096e2e8e356867b8d7a19ea5d0c5470a7214145cfc4570b2d2e76196845097370ea40584b998b02166c5cbc6ab172b1b0435f4b938abe10842c14b91819e04aa4b8c5610b0522064b8827711012e3e1e283c700512e3623183bf0895) (q (ReplayFast.packedGroup 6 0x298a644cbb3155931b623c83f105e530fe1c780b0954b0e1423c49f5800e292455c89f506ea2a7e5d98abe93eb29ec03e89f504fe3344300c15100e6015405281ab8bae1aa43008a7b00fa27d4534827f19a201542c58cc7040206ec0b381d9035600640118235046e040c5104a87950e2aac53983751a0a2ab2543c37b06ee29d46828ab2949729d46828d0094930e4c6564175817e08dc63e4007800e05d456349f1840232ba152cce5067905d600382a502ea01fc057833f055a07e45ec8c2d02a601cc02a89f1149202924f8c5d70d5218ac6168055156211a41794175800e05d4313411f80fe047a0bac007054a05d40a9807313e2292605980b719f527c60fe8c2d00aa02942e985d70d721aa431c862b17b22ac403f8c2d13e22afc08fc381023d27c602a807f08d21194179839f055a0d0419e4175800e05d4313cc41153d05d60ba8201000e29ea0bac2a5000e189c67f81748c4f01fc2c580b3016e33dc0ec801901620e0465789ee82eb001c13f8cd1054a30b40a9807300aa02942e986b90b8e05d22d1c02d011505d603f80730b1629ec0ea81d903b6009c0ba833d14960d043138031011627ca152c449000e2ae208ec2ab150d001e003820719d1001e1038c8f040e001c55e811d054a29e42d1815113e1168e0038ab50b4627c66208a9c8b5b0dd402a82b305e9168e28984c506ea02dc039805503fa02942ea85d70d761aa42f986090c56336426c84cf155d136602a82f4854b162c03e81af83b20064058411d800e2ad455e811d153a162c14d8007054a2a4208ec00707222abc15980a906ea02dc08e807300aa05440d78a7903fa02942e985d50bae1ae435d86a90c72182431582f5098a143428a83a106820cb41a1834503922a944f881db18d906be02a858b13ea0764533817503fe16b45244007840e001a0d6c6390741001e643800708920e346208a98800f323c6748006823f322419f4007823e07f461f844902a60474039805519e22acc05f80b706f202942e985d50bae1ae435d86a90c7217cc304862b0c02048400385110a2614542628cc11556136452e823702d606ba003cab306f202dc05480ad07222aac00385a30389047e224815300e6047c0d6807f071a006c19f4c3f991e017c08e81ad03fa340c224815300e6015455980b706f202942e985d70d721aa431c862b187e14442898515098a33042678aaa99830de405b80550746118c17c4c3f80e6112455980b702a601541bc80a50bae1aa431585d50d7618242f985d30d7218e402f80a907222aac00381c50b46048405c800505e629161f88104800f01540b2800702d60bd46608a5c8b4704cc2c7858d03b6168c04a809b00920d9a2d1cab306f227ac0428465073d06b6224815300e6047c68485a31905047e55983791a01047608e811f148a30fc0558213035a2a7261fccdd153a30fc5484cdd8b1609940d68a79003200540ec4a45840e2912644c01b016129166748a4508922a641098c3f150d2916224858b04ca291400c8015003602ac05681d919b906b6039858b04ca29e403e89f5041a34240ec8a67156a05940ba81ff149206ec01881ad19162af20d6c055016e0dd40d680a5098a175428986bb072216946448aae9a0701fc1c680b099d30e346434a4588920474039858b04ca340c674807d13ea08340ec816502ea34245558a45070602c2684c58b1a0f01f410681d9004e0e3419f4a4580aa2aac5598a5d148a0e4405b837903fe06ec28984c50359340e132844902360474039805506fe168c1cb83871a0a29d467b807f067602cc01680b1068202240fc8c6e8b470dfc22480731a0201fc1c6833b067e0d041568d030b4602c41068a769a0301542c58a75156601f44fa820d016e3402682c387041a147a2d1c073016e168a681c1f9016134060ec8a5d02ea07fc52285ad814a06ec01885ac99ff329c53d45238a2213642918aac99fb2b1c1fc8a2099f727cc2ee8abe99f311245634cf794f2278c53b84490bba29d267ac52314ed33ce02a800100d533c650e8449143133be6538a7309b229ea676ccdf153d33ae54b8a9d17b2112454c4ce99906112453c4ce7989e32e409380bf144133961a0839e99c7042c07e428f8372087411a82a1051d338600881b699bf07f453d4cdd867e29d266dc5bf0c7933660fe8265000a001c09383310395335e1fc8c7c98b31aa462c4cd595620dec55c4cd38ba60292668ca6903fe2a7a62dcc5b156916b62e986b90b7601b20d6c5ad035928f653681d714791a8e35e86a30a6121161418844999f05ac13281db03893336294822099970a144944cbd850a32f24acc58b12760a2c4ac4cc987e211ec2394cc794f6075c5254cc580aa01aa26cc4d90a25330e02a803300d5330626281b6997f13442894cbd8b160a0c4954c5598aa17d2621c009014a310c2d2460d8cd6183265dc5210a1932e665c8a3883af05d40eb4cb984ca29ea2fcc15100e617e265bc521177932d606085da9967186c31846cb80f61b2a658c521044132be03c858b03ce0752656c207190d18660a28bd68bf30a3c09086190cd617e2637cc6f0149311613280a5188a0482655c2ab04b5329e03e89f483af162c03e81e503ad325e0608c2980be040a51ac0550166021c03589858b7e172a4b2c26503891ade1df84630899187e0308c288c3b) (ReplayFast.packedGroup 6 0x80c2e981c90d72131431c850d0a2a0e8c548838d14fe119c66046018002080c65b41c98bae1aa431585d50d7617cc2d684d9191e2a62000cc410002072454d86010c4e147e103851e8c0300040e48a9b070e189a0e4c00103920dcc54f860093c30dcc23a8cd5155a01fc64446018c0230b4563460186e632b20e4ca950392292a17acab107062afa152c6bd024907260578151000201cc02a838d070e0e445598a5f155a0acc0ff80a50bae1aa43158caf05e900061528001039231ca203c6bb0c650a96152837306ee0dd46568c2a854b0544000807300aa0a9423c83f1195a334405285d70d5218ac2f48601080d18c603e820101610cee03f833a8c03015431842a580020e4c6688a6900e6054402a80a50baa1aec31986090be6174c35c85bb07260e3c1c580ad000e0a945558a4313c20cca152c07302a2015405285d70d5218ac2ea86bb0be6001c3008265024e02e400280bf05e629145104001854a000462d8aa318e5316e1bc837518b52a8e0008a95995a292e668807302a227a602a80a50baa1aec2f98151000e01cc0d58265024a04cc5258a9480030a940008a970722189a000c373054a001c039805502a227a466880a5000229a251ec5d50d7618242f9815100e630ac0d58cd9147900060008a3d8baa1aec31985f302a20dcc054800700e630ac0d5833304ca0d041a18345024a2aa44f981330092025a000c5d50d7617cc2e986b90b760544003807300aa0004002806d024e048c0dd8265026628f4525c2ab02b927a60a88373015e02a4039858b071a0e445558a5903fe02942e985d50d721aec2e385f30c1218cc52183330002336453989f103aa27a40ed808a948707fc054807306820d0c1a28aa313d227c40248a73199e02624f0c15100e601540008cd900da29cc0dd81d714850a961528cad0c4e0a946568cd106ee001c039811700aa054405285d50bae1aec35485f30c5618c41f889e100fe0cfc00d8025016208040828ce693c30ddc00389e10baa1aec3198073158e2ae41f9833315860d0c18d8aa893c30acc55c463185e60ab4159811915710a961528a9d14a6054c31380af06ee001c0398055071a2a641598631195e16b2318c6290c561aec35486330bae0ccc052834503f6279c4f88a6e854b0ddc178839700e601540a8863119a20e5405285d30d7218e452583f119fa02b4054810513c2009423d82a49497175c354862b0baa1aec2f985d30d7218e40a880a906ee001c039805505e60ab4002833d02460d040998a23873e283623d815e8c63054405780ad01520ddc03980550b1618c41f88cbf014a07f40ff8a67149a0fe40ec8a0d004604124f0c0ad0a9214f408481c702c518c61c68151015e02a41bb807300aa162c66080a503fa07fc5258a4d056627c40ea82f313c2076c31883451446168a660c0550baa175c35d86a90be618ac64782f2997f0e3405783770baa175c35d86a90be618ac64784d9195f131465d4c8f82a2001c03980050566049c1328a4a99130eb419d4c79855a0acc08c8ab297672ecc6208a9a823301fc19f40078232001c639ccad0c4d001e08c800703930e4c3134119800e046405b81c9153d1f2603087c8953f32b454f4a6393de27c453b49f594f627c44f941c9823202dc66480068233072408c89f48d1b1a3461549f5800e0e2c656832b1855046608c800703920ddc4fa838b195927d603f8007071611d419d83ad157d046600381c9071611e41f8807f067e0ab44fa81fd02a201cc02a80a50bae1aa431585e9198e04645318abb80fe0cfc00d87c9840602c208cc1c900fe001c1c5833f056e2f6423a833b06820ab423c83f113ea07f4039815100aa02942e986b90c72175c354862b198e2a8c01985d50d7616942e3847b02d6002408c839f18f107260e487c906e632b455c47c9800e27d40e48c8f04ca0dd4197837308f211842c58c8907fe2ecc3e48c73021e2aea647c37b06ee33020e4c1c913ea07f4039815100aa02942eb86a90bd2001c63684070d1a323a203cc6d08f20fc402a8ab1080e0ffc05f80fd021e2b0a647c00718da11e41f889f503fa01cc0a88055014a175c35485e904ca298c0ba8c8f080d31ce6398a1a991f081c64744079562101c510417582a201cc0ba4c8f98da09fc2a4853d0b16321c5588063080e30fc1268a21046e1d52636c38f07262ac235ec27b03891a361088cbe83971a3435e86c30b3107264fa81fd00e6054402a80a50ba61ae431c80070396080c0e48ab90726144464784750a2a2acc23d83a2839301844fa81fd00e6054402a80a50bae1aa431585d50d7618242f985d30d7218e413280070b16336463685ad195e0bcc2628341065a0d141f88ce10ee2072423c81db072602644f941cb800e072c5248ab8839727d40fe807302a2015405285d70d5218ac2ea86bb0c1217cc2e986b90c7209940038cd918da015465782f3065a0fc40e5847902d60e4c5344c6d80aa31b4664c38507262afa657c05505e633241cf49f582a2001c039858b13ea01fc1c5833f004e32bc515807f071611d419d832b19060ddc1d68a76995f0e2c03f833f004e162c5158cae998f01541794caf871601fc19f82ad065601546418caf0c561aa42eb80a503f233a466f4cc197662aca657c05518d9298e02a8a59080e0e3c5068479017e0fc41ff80fd021e))) (q (q (ReplayFast.packedGroup 6 0x4c401180b90186076403281a181660682003c373015e02b40548069000201542c580b7000e31b40d68387194e337c035819f0262008c05c80c3036e147c1958bd91906285c50080750216029461885d7046a316228fc39705fa0e521c3c001000e31b40d6806919a202dc1b980af015201542c5806b033e04c401180b901860764032832b17b2320c52c8a17140201d411b810b18a101961b98055070e0dcc05780a900aa019428f8a4d141e01dc11b80a518a63202003c0af015a02a4034858b00d6067c09880230186076466f8523036e13142e9838b0b5a02dc1b980af01520154003851f1432280c03a802f02161afa2e9c5490a7a01a4035819f0a4602b42c580a90262008c17880af1862091c0ec8cdf004a02dc1cb8373000201540d68395067a0d0453d8075014a174c35c8639074214545de45238b1602bc05481310046076406180b9033e148c2d6c1551441148e66f80b706e6015453d838780ea02942eb86a90bd20a3653480551442282411b8c7e8343311c4f9406b800228e2034c0010b16081c65081c900d228b403d8131002e02c40008c9b145a162c03d8131018627fc0858c9100aa0dcc1c6839307222a6454e8a97056601aa034c20700d2321a07dc58f0b1a01ec03c807f13ba0db430b8a3080d301a465081c9000214f42c5854701520dcc1c68393072206b407d81a1146627a4559819f026201dc50d841301720fe44b1828d0a4503ee0008393035a0e441b980ad015232840e4820700aa162c1c38a2f00ea07f40cf8131014a285c05c80c30bae2804354810b0bd203ec315823714b106860008393035a0e441c68373015201a465081c9040e14f42c585470342147c5188ab500ea07f40cf81311432104c05c83f912c6148e1458c7c8343148c6538001072606b41b980ad015232840e4820700aa162c0d0819f0262008c05c80c3036e13142d680070c5a07f434a8a79141e27e42f583f919c506862918ca700020e4c0d68373194207241038a2703fa0682291c001072606b41c68373015232840e482070b161af452e851f14622ad40ff80750a451af60008393035a0dcc05482070b161af4098802303b2212c0fe895983fe2932425cca10392081c0d046bd80020e4c0d68373194207241038a2503fe0686657800680d332840e482070002162c0348a2d00f604c400b80b10002326c516858b00f604c406189ff021632440d0805506e60e341c9839115322a7435e8a968b6301ec0988017016101a665081c900d232b20e4c001016602dc4f78c47146501a60008393035a0e441c68373015a02a40e481fd00ea328410380550b1602942eb86a90bd216c43158069146627a40cf8131143602e406183f919c62812315c00100aa162c517819f0262285c01180b90186280408580fb046a30c2034c00100aa162c0348a31156a067c0988a190172030c1fc8ce3140516c60e4807503fa00041c981ad06e6015405285d50d7616941c8838d01523284103884b0c5616c4559484b80ea00040d080550b1628bc52c8aab026205ac19880b9018600240178a008c5700041c981ad071a0dcc054858b00d228c455a8a5d0a47067c0988a19017208dc66b41c99942081c000862b0a46329c53b8a27039201ec3e48001144e067c507858b00f604c406189f9021600bc0d08055071a0e4c1c8851f14f20e1c35ec33100d70fe403582f30d1b169c2dd4523995a18ac103800101520e341c983910a460e1c28f81ad03fe16c2315c0b3016e298a2d8c07706e6081c0008055014a175c354862b00d228cc4f48caf033e318450d43878002162c517838714e5148e000858b144a0e1c526451f8002162c5188a75070f317c0984069800206841968068835b05540ac8a1d033e28da034c07700aa001c05284c50ba6143435c85150359001e02a80770b6216b2000cc41070e189c2c5800700d2000405989f5070f328400080b70166001c2c58a9b14c601a6132884b0002001c2c580690f8d0bd665e8958824b099411b892a800300040308203024a0dcc0e482f519de148c3138c2d000e162c563826513c21dbc61f42f583920dcc10182f106f60bd408f851f19a90bd655d8ab283930dcc1bb83750d1904960e4812502a231045d98600824b04940e480010406329c03080070356148c35e862683570bd41c383911559049662081c90002080c6538073024a28f4313807300aa000465382030392049451e8ced014a0184003858b035609943b780b0947b015428885130a3e33d42628a9b18f207f463349e987260e1c55e412583920004653800700aa0494676862700e627a2092c073070e2a6c0928a768eef11e423a828f8872103a0e4c28f0c4e07240008203194e018400386bd822e162c0588cb90edd185e1a28776851f00041018c870393310414781c902a218041c78a96839307243138001194e0724676807300aa029451e828f83920a3c26cc1510c4d0a3e0e486270002329c0e48ced00e6015405285d90d2a185c2eb86a90c56175435d86090be6080c0308007035609940938005000613640e284c503b60a3a0e4c001194e001c039805507260e4430081c9152e29cc092c26503fa02942ea86bb0be61824092812700061af2300c15102a62a720e4c07300aa07240528601148607f453f4a438002329c3008a6c839318041c683930002) (ReplayFast.packedGroup 6 0xcbe03f8338860301fc19e41b780c206da0dcc0610371076603e81d883a701f40e941d580fa0752135c58b04d50bd62ab83e88213017c084409780f2025a04ac0790129026e03c809a820f017c083410580be0412152c55509850a3e2ab83ee851b155c1f5426d8aae0f9a134c55707d908e62a9858883f7162c13641d78b1609a20e4c07b172104ae03d812a825f01ec097412580fa0492000c00113b101ae02f806a80df00f402f806e838b14141b341af8916057a0d6c0630601067e1f080f082eb3104001416b875e0d9a098c5c700831ae42f840038082080c0308003033e01ec2a4853d0b1604c40118c31036e091c15584e5044104962c58a2a8083162c001807b0262003c00b819f0a9214f41268001008201bc4e840418b1601ec098800f002e311c11c819f008201bc032c001139d0106155806f05ea00042c7858d139227544e08237065a01044ed8ca106d9010603289348007000c65380610b1a05d40348041024a080c030821f189600440b5417582ea000a0d5c02705dd0106030804100dd068600082ab139d05d610184d1197505ae27281b6824f0bfc2074125987207da08ec28312610196141806482070e3c26d40a58bb20292041c03d178901962c5892f12560cb4493402b870a02c2001c02b0b16000c03e820103b2020c034402b8b16000c03e820103b200040158083138900ae00180650722162c03e820103b20004015808313a103ee1fc898680cb162c03e8201035d00ae039802b1942000c03e82010b1607540ed89f103ae07046318a8700ca162c03e820101060762032c00100ca2752041c019002201ba032c0011392275c4e389bd03fe00dc1a280b518de022a001c0030056136451c402b805628b452481ac805729243004003989e000400180fb1472040c09280630056274453f82ab023900ae55c85490a7a093403282f1034209942c587530eaa24ac497832f0892288419880bf14d22b1c636816b08f20fc40ba80ff0bd617a434a86a90b52182c2fa8009038a0484015808303b604cc04a89f2824b03ec31380fb1572040c07d8a390a9214f4001824d024a06ac1c28126835714f42a38776824f0994034858b0342049c49541a194d208dc51041278b1e16342c5892f065a249c18f8366824b09942a4853d049a151c2098cf90355040e53d80fb8a9214f4001824d0002163c2c682071942040c0338a2d146227145128a27141628cc02e8237024a0e440588079024e03ea092ca25141608dc29e858b0a8e29245178413146e0fe412f89288207081c0018103024a018c17883910a26068417f84788343328410385490a7a09342c7858d016201e41b681a1153233ac54d861713cd06862c582650eaa1dbc3b8876d19e20cb411b8a5c824b081c2a4853d049a151c6568a49082604940d08a9914a62a5c54e8a1507f211244a48a7f10a2069c4d28509177906862a3853d1492104c650858b04ca06ac67881a114ba2aac55a823707f224a20d5c58b05ea24ac4b182ab0f8e03e450941a18a8e14f4209858f0b1a162c678844914ce2abc11b892f12520cb41fb892715820c741b341258a9214f412680010b1627244e089d1176e0492081cca1040e152429e824d0002163c2c689cb14de29d45268a0f00ba08dc0818391016201e43b3875f024f0db419687568207283c29e8547149229cc2098a7907f211244a44003800601a402f8103023b049c0ae410380be152429e810280d300044ed4003995a017c00085490a7a151c1c983910006271408f840900d2040e155824500d73214081400387220e4c000853d0a8e01ac00189d9023e102403482ab152101ae000853d0a8e275408f8409023a01a621c816280070dcc034805f00ca313c22480030d7618a4332806b023e0fc4236847b02be049e61d806e823f017c642810480d711241c88c6306e6081c02f80010a9214f44e982b300d611b41f88109196e0912035c46705e5000e224839107260dcc650805f0c66000c0358a9b152e0acc19983451872279a035c39300d5000e30485f30892000400189d080d718242f984490007099400182a480d329ec02f8cad14ea328453b8375149a016400089cb00ca313c1c9839100d2029405a8c3913c501a653a8a730566289c53c844906ea00044e58c4f0baa1aec3198333068629c4021806e80cb01940fe81fb14a501964ac8a6e800f081c6584003800605ac0938a5d0892299a000cc4100d2189c03480070002080c032806a8003047c0348cd1000e162c035807b033e04b40988065026602e4061800108f228845048ab102aa00bc08583ff051a2b0c2f286b90bbe037c1e98307155100061008001035a162c03d8131018602e40cf805514f62b1c1468075185a17ac34a85d90342029208fc007023e11e423a82f100d214f42a3806b033e0a3a08fc069000e000408f807f067e009460d8a38823f01a41788cd1000e33540358065040229ec03a858b00f604c405c819f000206b45108cfd14d208dc0d08c7c80cb162c2d8400780d200040038cc9035a01946538cdf035602bc0568069194e01ac0cf858b015204c401180b919920dcc2a4853d05e230c411a8247070e047c0e48abd143629dc1fc807518f90e1e05783950a522ef2032c007199201a400380af00ca047c55f4065800206b40348cd1015e02a42c5806b033e)) (q (ReplayFast.packedGroup 6 0x2b46031805f00ba2b9456883f715c531b602f8b7f00c6102c3954c6789da066a3adcb7f18ce017c031840b00c22e045b98b3316ba0fdc11c856f0ae61c1e3c1875b034e1c1a633c0ad18cd318e056805f18c631b40878c67166531b60568b8118cf29d423b4c63815a017453a8ae188ee2b825bfc0ad087a11dc2c3832116fd280e27386ea8cdb280c33646178c2e1b22630c1a70dd51bd637a86d697932f243894c5f8da61c1c07c870098b717043168cf305e531662a5854f0309315e0ec8c53845609aa622c403020904c605a8153026a112431a81311889314607680e7189f11741364c4b86ae312615b832e988b02f409a8122987f02545d4809881ff053c05f80fe987304fc04a4c31879230b61628550985700440734bf58872125451a8b9a97d316b43304bdb820a09325eac7b91026035c47246f58dea035c3924bc98e76062c37f4bbd8d5a19ec25a4bb78b16165a5d9c55d0afd2e461e185790aa12b1e2218c0c9587126c25a4a0f88ca283c297852d0397072c2794a0f88ca283c55d4ac18b5e1a0255fc57908112af624d89dd09e52aee232844a95731284279471d8bd21a6a38bc7170e392a4606b8a90956b062c25d4ab3887a29d24dec2c713792ac600f81b4955f10ec53a471784e61c5a556cb950b352aae2d883d4955301e400e800d00f603b40a64aa388be0db254fc2cd07a92a7603c800d00fa007c0cd81f6953710fc13641278aea049a54cc4550866261a54bc18b152b126c25b4729865a13ca37cc6f90db6035c394423b8ada08ea548c3b908360f5a543c56d01f2106c06b83fb17ea0f5a53fc32d09f11aa635481f694f707dc53cc00d003e066a2d9c5b30d8929de232844c930b00b466289850b4529d62b8823894e717f43624a71841205ec0db4a6f8406299a536c049013106060c081830aa129a62a8818304dd299e0b981b694c70aac10e4a5f8ac6166a52ecc8d0d55296624d8ba494a72e8c2c04a3580be28d225cc49b097129363af84f494971464524c5b50d6528f62b88a3c948b19742264a3d947a058a521c571147b10ec51bc251047128d6031840a946700b41a28088945f012c0764a2d8b8e021a515c14f017e0482512c205043918ae01d862a944301f450ec20b016117861e98cc50bc2037a50dc3870b79286625685770aa1027615285010a06027250bc0c9020d285627a8a1384fe07040eb4a0f8baa1b2433085ad09e614ac2cc4a0b83e602620a3c1470b2d28261488a058456075a501cb950b3128061cd8be493ff069c5a849f9893212da4fac3b9082e0f5a4f9c5890cf127c620b8467192a12042eb86c893df115413640f18ab6327a075c0f1001e03aa4f4c2df051d279e29e859693c3082c14e49dd896a276e2f4868e93b3119424049d78d5a300a4eac6430cf612d429783d493a70ee432183d493a315542cb484b8126212a4e7c5790825272e2bc824693930b8c4e3c3c305192716233841d09012706171828e937b19141ea49a58b5a13e24c3c3c305e9259617482a492c7105424a49598846300a4a4c465089d24c6261863a925f1ab42c1492b858e12d2494c4ab095200a2493c39708fd214621183d5058e212e1b8839709091f1e10b80b08eef14cc2cb4771887e12521a5c07700e20d2a3b7c07700ea1d523b3c57f0ebf1abc347434b87360d2a3abc65f0d5e160a3aac49b09f11d4e1dd84508d8301e405846bf801e065235ec049012d1aee19d8119056e2f0235cc04b03351ac62e486288d5315540cd46a7807a025a352c0c918511a86282836e811702d401c83490115135e154816289ab009406280c7035a135426b85508d3f12c42a84695985e051402281f3012e03c4348c45b0d17155c2cb468980f20532343c45d0b2d1a0e22f8098857f0b0415f85508cff01d40fe8c448cfb115c1b34677805a0d246628675930a0222335c523074519a60258bd68ccb081c290821e8cc7017c058465989fa165a32bc26502a2048232ac29b0ca30a74327c22b04dd192627f81f68c7f10d41e18c0c8c6f0abc179421384262f2231ac34901110d8622d82f48297052c1b080968c67154c2cb462b87a6037a312c13301cd188e15a81ac83eb07d42cb461b979a067215dc1490b2d0ae615d82b90aa1185e2eb847e8c2b0414125c5790489090e12185430495182e03a89648c1302dc1cf460580e228d2300c04b17a9168e03885a280db0154036412180e60482045c0710115048e039812285ef016c17b408780e2021a179c05b05e50bee02d82fa85f3016c17c40ff80ae03fa07ec05701f90cce03b8332811301c404445ff80be315a2fec6b10d4917ce35886868be31ac432745eb8d6218122f4c6b10cf9179635486548bc71aa42f145d98d72334a1c2c6b90709175e33b86748bab19dc33145d38cee19422d8c6770c9116be33b86368b5b1a7c34845ab8d3e1a222d4c69f0c69169634f867e87d71b041f545a18d821a2a2c4c6c10d0514c630d86588a47186c31f451f8c36189213ec66b04f9144e33585fe8a131a5433444d98d2a195a1c3c6bb070d130e35d862287df1aec2fe43ed8d4e14c21f5c6a10a6109f630a827c801316bc00443e98b5600221f3c5a900110e1e2d28008870b1684004433f817e015c624417f8ae205fa19ec07d17d10ce60258bda813b01e404e409980f202620dac0610369) (ReplayFast.packedGroup 6 0x33e613f8cf7822e09aa67ac11704fe17f4112826a99e7180c678c6990a2d33be48688e91206246c2328ce119db1974675c5630b3133a650788e299cf162c2a9859708ae057a672c279117d338e5e2832899a315fc1dd8cd099c30eec55d4cdf917e22ec4608cc1119533764748cd9920624344918cc187762aec2ad8cc099af0f2c2a84bf987762fe43a94cd59206243449183bb08462aec5fccbf907a9276e24d89db0969334e027819a99a3184455d4ccf88ca143a666c0d7193d33261d886ba998f1d4c660c6110b01269624d89a50cc132fe4538271117532f61d781a493b7276c27c4a5d94ba160a65dc467090132e62d886b5180532de1d68cb1888a1252657cb9514bd32b617082a4994f206413c88c899371b1c2cd42ed85da064c1524c91889e1a3a647c81104f22302646c8c3191309e44094c87901609e445d4c85902e09e44634c83916a09d440c47d3883a1f4a640c8ad04ea204263fc80b04ea229a63ec20d0a2131e64578275102531866398c6098ef108c20b88fa98e709e4138880498df094c5454c6d916609d440b4c67903609d445b4c639196231c461875f9806126c3af84f898c3201c13a88a298b7108c21287c0987f162c61f467f82a219fa070c03b01c11aa62c886a8898f158c26344d5816e316a1c8c39109a92e462ab8b908c6b02d431a4c5f840a02c2543c3b9150d19de05a86768c1707f43054605805a181254dc45515350cce1ba8332834b117c0d24c45840e32da51cc0c9188928c61428bfe8b4702cc2d14a2780e601dc5188075144e342451c4bb58156017c00d80ad0232018463b80028f1313343c44ac9886e2b220a5c045029507be1ad81ef17691d2e27f84fd0e952ed65da809898870adc1344bb58022004c0e980af065d2e9e25084f88e97026400983008e6f16543b8472d872608340584723873611fa229c54303ad113e3578580869708ac122430380ea1cc42298723060619842d6874a86071cc41a58737174e1c9c21f859500e601dc228844f076e0efc23089ef159a1cb424a8303176a301e55f8c9688a70d2c39b8731174e1c9c21f859500e601dc2808c0d075a1cf43a383b7092a1dbc23086930baa114a5d3c07300ee1d4c33085ad188601cc03b87530cc216b403a874b974e1d1a1a5c73100e601dc1a5866112910d2e603874b0b5216b41a58c438e46140439e876f0e8d1d5e3ab8b8c980f1654039807700e213f427d87470e461cf43b786930b5e17541a682c7059a1c9c60387370e6211445c683b70e5a305621a826c980f01cc03b82c7059a1c9c21f826d076e11443984bdf80ee01d45dec4f70d1e1abc6094b89831627e25bfc203037103861e980e096c7008c007819a96c3147459cca490b092c9e2a7824896030aac28642f7855e0bda572c2710f592b8e02580ee95c30b3425c4ad984f621b2566c45505e910162028c1490031c7428c47ff807e2f0a3fec7fd10020b343ff4a038aa20ae44f8c4af00511c262ad870886670ac41a18332933f02c42378104867b05ec19e4931871611d23c5c7f90ff6062c409450d82ba058c10e822107d711641f5450b8a1602bc28647898a7e14dc2a2854b02fa1d9610181b68ec70d2401c80b506ee0abc3b186370c523194261863d05a210941cf4763869200e405a841b083e0b44498839e8eb7106c20f8421133d1c3e2ae8499177a1602341c00b0d060252386c45b04d11c2e29c853308251c2660385988e0f065415247038a9e0932380c15707f203f236ec15b0de904c601d81308cb3115c32c46d38a9609a2004c52300110b2e1b182ca8da30a1452f46cd8abe160a287ca5d18250fae27f859682df005c005855701d905b60b7816d07d50e762bf83eb0d550e662a5853f081d0b2e1b285968353156c2cc41a58a0a024c1b841a397be1612079cacd0b0e03ca07bc499096903ce07b8acd015a02ac030843d09de13b427380f30a1e2d7a079c0f30da602b40058019037611dc0cd8b4481ef2b3421e80ad00ba2b82079cacd087a03cc07b805f159a161c03082430e6a1cac13f89f10e4903de2218acc81e72b342218ae303521b742768acd0b0e10f427784e706361c1c381870f0e120e741cc86cd0f121c043688765034a068c02f805d00a62b3c56c80f701e60b3c1658c428e03017c02e80f9159d1b3602f805d18be2b3a0d4c6dd15c613b4566841500a602dc57284e70e0e1c0c1dc87090ec600cc50186cd0e021c2c386806d17de0b2c0d485bb0c9a0e1432180d313e91c3e3c5870e8e071d6c381476387720f5432386410b4a192c5f787650e021d8c0dd89f895cb10f45664ae3959a161c571806100be005c0058b25021603b45884ae380c2017456a46b18d620222568c5030b2d2b3636b81630556318a3c5c769034e1e2a564c5710ef91e263b181a70f11280e38c81a70e7d1e1e030805f00ba1e1c566811116011e1e030805d021e0434564477d80c6017c1e1840e8eb71df40d387588dbb1b7405684748dbb1d6c5bf806300c2017c0058019081631b456886dd16722d8c0b1824f18be06ec6338b4a8dbb1b740b1476189860b4236ec06100be280c5938c6d0eb6093c27386dd083e1c263b08787034e1c2236ec6d318c21b72501cb7f18da2b443ad806300c20fdc0878b6115c6093c36986dd034e280a571c06318da0fdc5c480ab1999)))) (q (q (ReplayFast.packedGroup 6 0x256669b88d08b53108c2ad8cd111fd0d3616683d50c8e16942d485ad15c20d343aa8187010207040fb413792b204dc69e4ae987620cea4acc1370266086c64246938a862e82274c1c11acd138e08b81fa827301fc22b8139176e02bc29d82a917e6075c095802303a504e608c8013012a332209bc13306561a4c09b8d2704f62b6409c8ab909c504de099807f06560cec18080af004a004c09580ef026e086c69f8bf30e0e09fc61b413782660cec1808013012e0adc01280af065604dc64684e917791a4e099832b15d233946938959093613cc09cc27b10c21a4c66e85d5082a04e422b8cfe9acf045c112826e92b304cc5748ce51a4e0cac13d88650aaa2edc22b813910c6256432f4ce582660cec18080af004e009410d81d302560aa40fd4ae98266359a09cc86119c2218a09bc1370382194209bc1330eaa1a4c67282790baa1d4c45c813702720b345744651825619426b3cd271a71359655c890119c2242a328c65103f5358e42e827b101535860e087549abf08ac50482910ae6093c19e824483c70b340f14d5d89fa09ec4044d5b84ee22e26acc4670b31355e13d88149aab15cc1278244902709ec4094cb18b2a32c26a9c4ff09f62af443245898b121aaa6a8c18b107d353e211890a9a9b062c4194d4b845615dc1244d4984ee231a6a3c27710c935163fd8277100d350e2d28ac29a8315742c04ac19012204c166849b13b612d40f08ac0985b0b0c6164cb1876632c2383c02700261c1a61bcd41093609ec42a8567186d138e2718866986f30dc2cd4d4184f6219269cc2791a7116be13d885c83c71a3c34985e90b5e2b840f1834c92b31abc4ac4d3f84560a441354d3d84f621a269dc27710d134e613d88588eef1ddc26d4707858a0adc3834453957e102414e84529a6f0b3469ac4b51a672e8c6014ac195820d32698c80904f222e2697c4e511cd34b61c0832e9a570b345ee49db9012204c16689da9a53162c1158a188ca304ac3284d2784360572308c6110ea534961ac8596869f116c1a7838104da0f1408c4d2385562f140324c07980e102a690c57509b5347e22d8d1d8aae2eda68dc07f171e09b417a82b701c600a268cc11907020dc2621c07f0052039c6214d1788d21c224d1c4671345098e06180e681e3098c22f809301e2344460c814d01da004468ac20103b13446011802503b202bc08c4d0b84e222c2683cc19029903c607882629a0b006c6834cff87621252663c3bb1a1513de12d8a3a87db33ec48840f19a0a070419583ed01e2344427b860319fe1a644728cc711d5344647f890509ee331c2d0869699ff0eec049845f06561a3c34986450baa1d4c08b814d01a20f6c16381a507023442663cabd0a2e0b1c1cb81a49097159c142859a81e3162c049845f0656240c47486331246156c0788117198d03c60a680d101e21ef21f6c1cf039a162c22f81c1065618cc1f6884b11ca2384476849b043613e445d868f0d2616b42f485d50d8e33fc47183b1034a344e1638ac299ff11944a48c091462045c13f8c571121212e22f884b08be162c3198093065633fc4d288511212126c27c86930baa1d4c08b814d01a203c43db49a5923226944884cff88be162c319832b11fe241c47e849b084633fa1f6c90307da23a2688c119029a343e012801301d9342e2c186ad0c86184c1eb875301a2045c0a64d07815a0462682c45f1a07162c4e848518776117c670865f0c261914337885098ff1754364859887db162c22f832b0c660fb4425c3b10ebf0694313c31b09290fb6491845f121a33542118ce1058e184c337884a84c71d7c6368d0703820cac6818d0b1906098c2aa83ed1016201427b8a0f0d2620442ea8b9f0ea6098431343ed83820cac13a88a709ee283c3018cdd115a1a6420a8457092a0e5c28b42639a0631b468381c1065631fc63c83bb093613e434985ad0baa1d4c682880504c2098c1f68a0f0ab6189c6408c671a1b115c3194d058656340c0e08c6d18f2126c27c8cdd082a283c64084571a09342e6818c7318da070419584eb18fe31e424d84f90d2617543a98d0b0236086c4034d0b8436228a681c8ab19df09d44074ce787b6326e2d886808ebf0704195858b19ce1d7c2aa8c9b173e33a64708ce911d11d9e2ae87671571326e2c585551a0633bc5cf8c9a9a13205413c88c499cb33944074c9b89c213dc34786af1a12283c64d890a9a1323f44808423176533be2aa8b9f19dd340e4918cfb173e24422dcc5b919d533de2a5853f0811326e2b18ba719ee16b413f8c9a99ef0eec2508563174e1a3c34985fd0baa089467b87529a0303240954cfd850a2272677c4e119dd33761dd868f0d2619142ea8cfc8ebf339c5ec832b0ebd2ef640d827911952e8614e826a8ebf070466e84570b16165c29d85330ebd14461c685108ebf33745d08d010ebe2ef4476475f8ebe2ef440d475f9742340c3af84f70ab61a4c2d685d50d8e1d4c67c859a9a0b0eb424a475f91fe1d7c20a8419081223ba681c907077613dc34786930c8a17543a9844b026e11a41eb88fb082a1022680c9231206205c474855b077634042bf86ad0c86184c67e4d01882a106420488f699bb33746808ce911c134066808bbd1221340667d84230ebe283c47f4cff89f21a3c3578c0299fb1d4c09b83d699f7283c48349a5934a3382618cc310231) (q (ReplayFast.packedGroup 6 0x205a2eac58b1555137623289a283c313bc07885570b1601fc68281e108aa2b0419d8301015e009c012801305860adc5b78ae918850bee5f787c083c32b6418082c50586009c19d838d015e0bec5ec80f10aae0cac483891108ca184448f84dd1a52078448c88a10a8615d447d8b8d0cc217542d686c90eaa284c5ff4ae1827a2fca4b1cae111951d7e2bb84af0aa11a4e2348465135d0bee56c8301058a0b0c0098025004e0cec1c680af1a0a2f64078855706561a4c17d821b16de074c504875f08ba346c5db841515de139466e896295df242447f88990f7211945d686110d5e2d1c489475f867602bc1808027071a086c0e98a09058a00945ec807f065604ac5f98be104fe19446ab88668d272b6418082b70586009c19d80af01e2155c2c5807f15de2b641808013004e3414078855706561a4c22e8d1b082a1d9c272855b121624042328c9c8d270c0416282c3004a009c19d838d015e2f64195812b0ebe3424694869303c12fde19e81d693bb126c4ee8ab897c3082c2a184db03c20cf410781fa841709bc135820b03a52dbe22a815b18852d1e0f0854310a12bbe22a815d15d309a409e859709fe074c25c4adb89fe2eda56cc0f1158313f468f4aab84562e424d5c46913552a7e56c881a92c713fc6a98867058e258c3b34a53974615fa39bc3b30e6d28762ba855093b7062c41c49a584560a540eb4963882a09b24acc68f0be61322444c04f009609a2428c4650cbe1b144a4813999f23022078c0f1027223a2383c4fb0e0d04e627781388ca32ae46198a5e8b5f2384471885111cd0bee27d830104361c1a09cc5af09fa0bec078832b11c2086c09c88e308ca19422d7c2fb01e22f64195833b060202bc1c68027058a086c0e98a0904362384476855b0b5e202c0ad88e308ca184447381e10aea196c46f485188ca18423afc55b19222ae23abcbe118051d2e5298ac28cb710743ab42fb81e2196c17d88ed065634bc55c868f190e1abc22c89631765196e07888e311c2119419586519a5e184655c8c3319d511ae6a4886888a72aac34041379a723512078c0f1026e32c4078813709fe114c69e885088a70cac07884ff09fa0cec18080af004e074c1c08595026e125420a874b09f61644161865b08a6126c235815b1aba0b3469a8ad9158111ae32d849b0026009432885e908d604cc1dd8d290c2203b414e855b029a075c08b822517ee1d4a229c4e508a5196e432891911fe156c13b88c302b62f5464f87b8826f13bc09b445390c2114c433446b8bd2114c0f1c8c504ee219a09bc0f109fa13ec1958137122a335416688d8826f0cac07884ff0e9613ec27e8301056e004c013819d026d07860da84da826f04dc0f0891111ba21b448389a508ca0b340ee8b4683c3126c2358cbd19ca234c16681e30eaa07740f08aee88d7218c6728860826f31dc48c40f189de196c235813701e2196c3af8851902e21a40ad8d488ebf04dc078865b1206248c17d832b0ab60eec40b891508b2125420a8583198e1ab40498643153e236232dc0f106563362274c58b1751114e1dd84a10ac62ae4274868f0d8617f4229859a81e313bc07842ad8cb616846b2413982b604e2078c0f1055a11ae2aa846b0e0e0c0422b8bb688d715545db845908ae0cec18080af004a0b1415b821b0ca2079415242fb87022ba2156c2ad01e204dc5ec832b08d6115c1d88495082a2144057838d05f6206c0ad821c85f71d7c17d48519a0a01fc08c86bb002630fc61c853b04de2874135475f8ab6162c60186ad0b2e184c30184e90a7614cc29b8753022e09bc13581c1067a0aa4631875509b609dc444446b855a03c409b832b06760c041c080250026026417d846b0c23206c2fac86d04ee056c465446b88d6116424a80ed082a053460181170c2111ae56087fa85f7203c0ad85e8855b03c409b875f17b20cac19d8301015e0dcc1c0802500260ab410d846b08b2125420a82fb1232241c46e83bb186d0bee23d851505f62142235c6510382276a17dc3bb0ab6097460186ad0c86184c27483d708961d4c05e846908d604842fa85fb18ca148c17d8bc504b62b6c5b780b70745214647f880f093611644b189588ebf115c1d8875f1a4d13a625083bb0c26180c351875309d22e9a1a6c27f140903c6275813701e20d344284cc1859a27521a6c32b198224644838911134a126c1dd8ce108ca070432f85d514121b244508bff0ace09fc1a685fc99832f641958cc119a2337c672881110c62eac22f8bb70a66337420a8419081223c2672c3bb0936156c67084650cbe19842ea85fd0b5a1b2411287551426302266fc8fd10c2108c66ec49b18061ab433d8603096e07743aa4cd1865631da660c55b065631dc24d8cbd1982218c41c8cc983162e9265ec8fd11a2108c69b4c7791fe33044844c37859a2e866a1864707a92146078832b0bd2337c4288cc115c309dc436485184ee218a2f4c8bf0b5309dc43044b98caa2fca078c21b01e1114e13f834d844a075a078c32b069a349c078845301262464483891103ee33840c3865f0bd212e41638cbc88a7156c1958d2701e2024c0fb818708a6214452c890888a7296447f434d97b20cac19d8301015e0b0c2d4891911ba241c48883bb134a0d340e0841508a631da2d4c5a91212234c47e83bb069a109c3db45a98ab6108c2d4849b19a2) (ReplayFast.packedGroup 6 0x261a2fec32d10a105ae16384fd075e05ac1b384610656112a271cd5f045224445d18bff0456089411489231142126c2b38907077617f432f868f0d8a138a5ffcbf7174608a4491822909362ffc69f8117141207044838a770cc216b427a4bff84522284483856708ca2ffc08b8c7f14ed2ffe232859f84d609bc13f81c10b3d2fde1148bf710d90f261e48a188cbb119453b865d17fd30ce5248c3309e9357e11482ad12313546654839e97ef09dc11488ca97670b1c1b441dd8a321a6433d8603152a07746ab4aad955a16124edc9db16992e8e11488ec969b15fc556cba31529283e21384190fc91c5627e84e88a13070427c4229855a08a428489088e232ab434b450984522434114886309de1c42052c0a50a1211b2388c90f19aa20e22e9c22b17ee0d2a1e0c565077e11a4522859c8253008c094427d89de141a114c1631abe0ab411488ff08ca22646b984ef122d08a627781630ba60ab41e08d5f0aa604cc12e8507176e11745d98197045221a43de8d5104f908a638882a1141e1c541144a0f8e2235bc50787bf1082062c13e4a0f97b635cc447471189de35aa1e0c2ad02c6174c1e087bd10d2162c22f89a3032e20fc0c5827d0c7e23a21e0c58b08be268c6b5855309d20c0c6af82a1026609740cb8229078235cc66a882a8783162c22f89a30f7e21040c5827d0c7e23aa13ec425087a139c2858b4c8453126c430871104fa21544148567141e29246b683310d8606240c683e9078208a43514d73984a29226b7c895106e159c0c58d6c9ad7119466e8861120a20dc66ac18b1887200454a4a17886e261a2f8c799084a20ca2e9c163055a17c426e88ff1abe23cc44c87b9077e2fbc2e986c9149119c650b8107004608cc10545f19ad6058c66a8d5f08ca23dc62187bd0be2107c338848099ab35ac0b18d5f19aa35ba6b8c86b0316210266acd5d08ca166436186c50c0617c46ab81dd10be215466a879a9adf11946af8d5d1adb166463a8a949ad7308c43084e7120233ac361867b171220da6b4c4171a55167e6ab8c330b3d359e22e8ae889c7119424d859f09c616626b2c5650cdb19b42404d6188ca119c4d34d5d8aca159c4494d5b88ca119c3f14d57893613d2534c58b14d2082a6a9c18b0f31352625084c98ad6069c2644d45871611c26a1c3a5016134f63a98d3997d213ca5fccd47118525be19682cd0c0e2fe432381170b5a3584137487f92de09dc43f43cd8b16082c1378023079934de15f81ac879b009c1e681809a6b1034207838f08e934be02280ec9a530e4c2384d27819a041a60ec32b1839346e28c8699181e1a5a19dc38b067534661c0833a9a2f0cac674c2c706cd304661e8628981f180c5ca8b8c9767233447088e9065a33a2322c65f0c8a181a5a3c46719d52b662328a4893c309bc4f0826a855b13b41564a158d321a5c3018b950b32167c2958a149493159c2cc45af8ab630440d444fb87160cba156cad909f60ab446888e111fa241c21184eb120a0e6c1f684e112010fb628b8a4917650e1635985ab09910ab61568ad907d90ab656c82ad070a16bc2fbc4230b6f119438445af89f6233419684e10b5d0e1646c8cdd09d624841cd8b46855b13ec471890d11a60cb42ad84e1055a303a169c3850c420b4a1f3c5610b6e181a090c1210bee0f9a682c3bb1739340e1cd851694ef0eec53b4a4d949a160267fcbd9081133ee11881d699f3217413b88ba802b01ec00a888499cb00640c281d10161337e03d801f041505ae078816a9873041412144fb85c613ea39cc7390e6a30e266ec4651205336613b8854988723dc3de889d188633561df8bee99a3356c42d4cc78ac2157c4494cbd90be09dc45e4c439206118c47b44fb89da13ea611c46708ca23ba27dc45d16de13ec56c8c4307da3244611827f027a087c10081fa9923318c3db842111e1308e61183ec98ef21ac13b88c898c710a420e87b298872b6422e82690a9e318c08b8c4298c7082c0a680110131310e27d845d051e09a41db841515b2310c6318c030d5a1ad430985d718ee32441cd84849923236464888d09963080410f4c918d6e2e744674c7791f21adc4824c639246241c46e832d19f50fb6491890711ba0cb41f64c4391fa23c468b8910910b09ac0fd807d186d1e9e3d3841f110930fe03d807d03f530e661b8029025304a41054c37846208cc014468980f61a2260ac0af043d2fce68c836e97c30f0c22e8c1497b70cb45074a038aea280a5c6c4a1142a297a271c52d04fe13d422681c109c52dbe1e18c14968f156c5f24af1852208ac5ed444f889e1a6a577ca4b18252ba61e1843704d913ee22e84fb1a05114608b845095c315cc11581d704d60cf40948bda95b315542c585011751280e2c580290462280a555c2b7060111fe2c186b50bae119423f44b9808a0252042c07f01e2155c682808508aa2b0456d833b060202bc013802500260b0c15b8c4303a62dbc134813d097102160f0870703c22b64042821b121a240c1808013004e3414078855b08ca321422e8d1b082a3272042c1e1010a1c1e2778922810b078456c83010e0e2454013833b015e004c0ce809910d2243448188d9056e0b0c078807f0ab61194042859504d209b420a8c0304f61aac40b8b950b3a09fc57040858aae2edc22e8817107e02140c58af0934713f431946119a7a))) (q (q (ReplayFast.packedGroup 6 0x1e74119879e84ab21c44378233850a2e62114c99308421f720b5c16b12c507861a9859682d7059423584070936048422c827d196e150c2308479015e0a740eb81c1186621520b2c277045231da004c49d02d60784004812108b2153c32f826d05ea15f411582550462039416f82330266162c12e82d7179e0cbc5bc81650a2a0ecc5be813d028a325c1ba8b3f15f62cc451580b5068a17ec29183a082cb155c22c82ac80af30a420740098cbe05ac2ab81210db6162c22c859703c2002439c8737076611e41c785850d5a19ec399863b051d002632f816b02421b6c0f086ef0242155c38a858b08b2165c28a81290afa11ec27182550ce22784566828f16321cdc1d98b31027e0f1420282e5017611e45be805715f60c045e78b7106e601c405a803516f20594159800907451ce62ab812115320f0c2bc8a688e67344c23546ef89c62a6236dc16b0aae048422c858b055a197c0b581210d03116416f83ad181a0a3c1e28459092a05145e583688cbf05ac21f812089f3070427c41e192c613bc0f0896289c704f44f041e183c2138c2a1822b146d138e0f0816b09c6048422c858b0c66141c2b9855717fe0b7c65b83ad051e101431dc7cf0651138e090816b08b2162c31981e10a0e138c4f044f9865613e22fac25b0491138e09e89e8873b126c27941e1824205ac2208962830711a4271416b8242056c2358cf902d608ac1128183073a126c13b886110aa0eec0f045a981f22cc21ceccf902d608ac1128183117e0eec24d888d03c315841ce416b88d616a40c18cf902d621844b7885b0242218422c83b10ab6160c27e83bb0d5a04e432184610c0e0784674416b84ee060c2d48cf9117e25bc45c812108b2156c2c1816b0d5916de102829c8b5331dc2cc81828b3f284c6ab45999496300a271c3bf17d9127e163870e8307060c24f812102b60484115854304fb111451b4183830609f2156c5070b2d060e1568183093f12744b1423d8cf633c20c1c12102b633e4203846b02422abc0cb85710876154c1d6812108b2162c24a846f1862060c09f8369058e2b0c34085b10c0e17a20c1ccdf04d6082c137823d03063392203ca4302410ab6156827d84fa101c24ec15b0241101e4768907080e25bc491440790f209dc4b543cd9a9a217213ec27d02410ab609082ad0be90f062b289dd0b310bee203863a855b04840ad82ad05f6048443f84e310fe154c1e681170242127c570827f078223da17dc121055a0bec24e84e38ae6127e1dd8459075a32dc23089e108f2045c09f838b089a0da44de865e893b048415682fb0776154c1e68459075a32dc23c813f07162ecc5d042fb8b16048422c89a31102127c2ac849d08d20bec2cc81170d862fdc137449f8aa60f3408b82fb093b077443d42fb8aca11a41df8a450b310ab6090815b0242162c22c89a30b520ab2167c461196d0ab64c1898110e63354426427d88b2162c13e86328453077446341cb88ba0bd2090c12103960ab448441cb855a072c0908229055a04840e585b711fd08a621487b883970ab4090822912310486090890d0396167c2a7845d059e105417a80e504da048411882d70e710b3e167812113b6218a167c229024224420e5c4e30242167c1158863112e158466441218b3e08cc118854f0452072c090845d059e105417a826d01ca0bec21482d70dda1bbc61b42fb8f1e1e3463142cf839608a44918cdd034504860e584e30242108c47441218b3e138c0e5855b044a04cc12e87470e8623a44818cdd0776300c35686ab0c86184c35189d5172a0f5c53b849d093e0b3c60480bd02a204820e5ca5d0396167c11982310a86153c17d873308521b6c676473394ba0bec0e5859f046608c42a781a308ba11943978733086a331a17dc1cb05f6108c501885c85f7072c2cf822505f616dc43042fb8936156c5d1883705f620ca2fcc0bd0bf1280e2ad8a0299db117420a877d198f0bd413680e518c70b5c0144a5d8b3e308c11581cb198e318c64e42fb87760e720e5c59f0452241c11588a105f6138c24d84650ace18fc46e832d03950bee114859f044a08ac24d88a111f615b44838463077e1a8c32682fa93e315d42a884ad895a27c22cfc59f14ba24324edc55b13b529762cf886314ba156c664cb49107132662348138955b0b6c1344a5d8b3e08a448849dd99320fea3d1c429083a1e8a2cfc59f14ba10a43de8aad0b3e29742148423082a04a466f89dd18c5280e5a4883293bb1ec436b855708ba0f0c4c3863f04da03943d782c705ae0cb44ee8a030f7531fe1dd81398d5a1aac3098b95027211325ffc2f514d304f45344bf78382180c6ab4ba383162d325a4c49b1991297655685b70b3d0f562ad8a5c82d722ec1dd86430c2605ac1ea4af19a6612da556c59f10c2240c3da8429106e062c55646b789ca24022cfc229055a162c271855717461adc1e18bf70b3e28242bc81970302074c057847518621194491886d1086062c66a8bff1691167e23289231142159c2cf811715e207040eb827f0b3a1b0c3098949065a18fc46e4af188ca31fa2cfc59f12451ade5d1822902522fdc6af8a091a7e0cf408b8af10aee119447d891f19da1ada6afcba3045235ac08b846511f60f0413f8d5f03ad35ae232826f1abf070463fc9231142126c6194bff865a249456088dc974708a44834851886a) (ReplayFast.packedGroup 6 0x1c5a0e6c1cd03ad113613c880c87a320e4484818b10c50f362d3865284c31054130844d084e339421481110df215542ab8849137e229c1e88bd519e22fd40ae80af12da155c1e643d18106154c0ad83d104b62794192831515121d8c54149bf93be28fa453c55711c521262a982610222273412d810d137e113421384291482154c12d85571016238468088491386046c4534a418aae056c471444d8222154c2ab844d18b633b44764a3f978a32940218a3e93bf020c65289df064a0c5452387631481316e2a9855707a20f4c476444d9a4233a21e8c55302b6096c540831f1399098613085530f81098620a85530aae1ec462d87b30f6e0f4469987b508c214ec609850f0d5a04e430987ab04c21132699c5930a6614e4204830d09291a3634689bc99cb155c672877a97eb164c5fa80b09a43154c21380d7103533c62ab87b319e2109c46f4d138b4e1882208c377082226f21afc35f0d791ac605a89bd068a1ac267fc155109933ce05b8cc299e3154c47d4ced8aa610944884bf588de2fd24cdc99b08521f6a674c5530aae23b237cc0d10b26155c37c47f38846109c3f94ce58a6614e402f8063081d1be634486f88eff00ec3bf4cdf8aee093266bc2ff1a4129362508a4c8d0f155c3434ccb858604625c3c55704921f945c881048cbf197c5c349d593aa24ba664c1cf04dd331e22d82e904d925ae1c9896a94db155415d83650a0629b20d4c46503512f8e2af846317c532e622c812a948711745214cb7908e0adc00143e788460f9a64ec55b0e9531fe54c84550866318e026826c97cb15842c049a188ba09a24adc56317c919f61d8867c8fef26c43fb841b13411e762a0879c9283256c1458940841b08340ec4c3388b60a3a618c18b1231113e227851c97ff22640c5885495632ac40584bf78046039a05fc0bf01f91b6e36d80e697db11543454bcf817e048a5d9c3f708592d960168cc484132d5411b8b64836b147c2e8417b82f608240da45718ae204225d0c0c902092de601f8bd695f700fc07642bd87120af40d64ae1984a297a551c207044129ce3c48a6f054929a615b84fa8423030408341ab842206e20cec04f0356067252ec45507661dc243ec3b9083232e41eb459d94e616723d0c87d0f4a108c3d0487d8852109c43e471d8a2e1c7425a4a4588b60dc2521cb8f04d928de2d586c687970f2c2074a1b99e613ca50acbcb19fd284e20c8978940700ac1c1840893ff073409049e9828604aa443c123110e33124f0c15707ea21324eec37f0c6d276e1bb83f70c6d26f61bd82b305e5178601785e08eff0abc1e982d08d9b2d6c11b8b6688ef11dc4de872b0e6a105436686b50bae32ea2d9c5650b66325223bc72b0efe02b423b89db0556058a4edc06300be2ccc5c083f716e5274e2b28c9c853f0a7c4ed873513a6156464e429f853e274c4ee87348f031c3c3c049dd883a10a437149db853e1dfa4e9c29f137b1cd43a7872b08ce03ca3bfc73508ce11943bf4583846a095a14fc29f015a10d42c149b78846327214fc0ad053e160e23a8a34853f15c43a784150aea15e42b885590a861cd405580610e321c9439f8583136e0a7c38d828b0dfe095c4ff49b78e5e26a62328c7e8efb10d43be49a380c2017c2a6853f0491267e18d8268822b02dc08a4993943601b24c6c43d146925e660189d30d5925ce28186d3054925be22b8cb689ab0ddc26a46a181261a82176c50505d92596280896486d70304082436986d616541b4496d842a02c24b5c2070161257658c8adf02162cc24a3c1f7042a07621b7c07900fe0dba499c1010491005603d807d014e195400a4887977616f2349c22f183109563498255136d0e5623983948c8b1914670488184e2215a3d3c7a7110d21fe2c5827c90f70ba41b848798aea335a439c07b00fa09ba437c07f10dd21c6053821c8c6b00e431a46bf80461afa437c2b7005112a618084a9056e0a92426c0bb01f9212669f8256908f04640014845820a09223f7c5470b2d17e60fe82650bf1185630a82428fa315dc3ee85508e6f1cdc3e847e9805e33123eac7d5108a211a3f2c249019b03342a847dd845a1f722cfc0610156167a3f1c3fd0aa11f7611780288fab0a1414588488fa32574145894684ab119c4d441d183a209523e6c45d171e00a407182f48f97024c551479f957e15e43cec54f04891e3e1418cca8f1b1ed423487b28e8f356c3f784690fc91d0e02680ec8e73232c13888b68e6f0a1414189328d7715cc35d46ef88b218ca36dc0c5018e154235dc22f04891a8622f86a08ce3096c122465f8b0e2db22fdc28314bd167e02f829b0485138e141882c893b0a0c5cc42cf84e22322156c2850cb909f622c859684ab09544b941d1855a106415684270f9905ae13e8419084e1f8a0b2c00b0036017403182ef065104a6090815b00121054090845902ca08ac66f8129059e13f41d88715092a14cc0b5813f04de082c19e81d10032267c5318248880f167c2cd42cf88d60b3c2038aef10d50b3e0b28121080e258c115886b08b214641678a14880f09dc4178cd5119108a61148419084e1fa21a9c4210fbd0ab64b684210f9509f63ea8421131909564bc841b0fa105960048415024211640b284fd07621c5424a853b13c204fc0b5c36d0d760cd45e5416580121054090868102d600240b28255084e)) (q (ReplayFast.packedGroup 6 0x246c2758915093220fc277892307662e2443486b9082a10fc21c831b11d223dc52388d9034a03c235cc4ef07661ae424a890308b2205c22a88e91246156c66687bc958b109c21088e915ae23da4bcc607120503c635c84fd08ae0ec456288e918da03c41b382c712f12b1603385570cb1019e40b858b025a019c459811b12051ae6277892315961ae447484270f791ae656584150d722b1447b4acb89de248c23087088d731ae422a855709de248c23783c304da304c49184610d562e54604827f196e165a562c4ef124610843de46b989fe11ac27f886902b609ec40b417982f212f435c4ab78c2a30a211ec23d15851c463888516954f116c1364a1d894e287202bc40f0182015a550ccaf0cf12a3e24c8a4695131a6c2f984c8836b00e416881b501112a064da84b117e230aa0d5c4d1035529ee40a88e701ae1eea524ca4918ea2b0a050c6290b7a0bcc0508cc48bc302f42f04a79818604aa532c045012d296e3c789388cdb11943364a5790022e2252acd3f14120a440648a710499291e16684b4943f0bac3864a0f867a337a4dac0250026039a4d7c0d71021263e47580d710311fd647080d7101d1d6e3ad87f5084e10a44c7499b9a9e266a4cbc07f071602c23fac75b0fea26ba4aec3ad17811fd63ad8425132d1fb65978b1702162b723f0cd6113691f4e3e987f50fc2105c3f6469384561a4a3ebc95d0fae2c0c0888ace8faf043c0868aca8fa71f4c50787d68fa7108c3e949598a82153c12347e3957212844ac47898aa615cc6028d55048e1e243f18ba08e3b126438e49ed85be30ca4f4c5030549279e1df8c9893cb178c06f4999858e0cac35049858a66279a4a0c27311591f2e28281208c3f162c343454d8a0a1f2a29fc54d0a7e09122e1c3571555144e06189e881f7112407d41e5891635120c7c5c11985059e10081e480db05ec30f81f6806306ec0b3803100da063c28985c28087010c5e241d984d60762496c1d71831228e1038c8a83cb079410f40cd95d6311457340cb81960332036c0b700d91c161c58cca8d530d0419b40ff81fe31545154655884e10a44cc45a384e609dc45143ef92820a14141892c87571e6c3fd80d710b90e1e1df8a468593086c1c38d210aa6086c12d82c9064e2a2a164c3ab13f60174164826107e2041450883f707ea2a0c547838f07dd0eae164855715f50e1e2a9821b04b61aa40f380790b460b242ab8217043634bc6ad83871422058c28a83ab076611ec085803115120e8c058837700c62a0a1d5c47b021600c428a837307560e8c544438794d601e402a866306e6058c0ae83ab026604fc5448a290caa02dc05e83868d531aa405b84ff0b4600c42a9821b03b6096c4f28705010e172c2df806d0376293c2728d328e0b04cc0ae46a98aa6086c12d8529151119ae0858a108b4719ac10d89e513da19ac38281e50d52155453c82c9042e086c0ed851514aa168c1a4855314ad168e05b85530aae26142d185d104b628bc50f4a55816e15542a98557009e0bbc1a089850b46174412d8743143f356c291810b074228441b9866293db19ac38281e50d520b242aa85570436076c52a8a1f009e0bbc1a083af13da02cc4c24a1f8cd6287c29489ec943f086c164870514aa076c0598a1f130929562a9855704b628bc6ad8a89022231ec5454a1f8cd6086c50f89e58aa6096c4f24a1f868219ac38281e50d52154c10d8a1f14aa0d1c52bc25b150129562a9825b1509287e2a98d2d04b62a223e3c04501dd1c1610d84f68cd7086c0f884f78aa613da1f7c55509fe1f1c318807914f50b262a9821b04b60b2469c800f002e00743e383ef016e02cc54489e5074e051404b43ef802e00743e382c91a7215545b18a3b0062086c0ed83730a6a155c28a80eb0d2a058c09989e508f60eac0438a890cd61742164c017003a085c05883ef0e0a34e410d855304b615545b18a3b1a9a2a2c2948a89016e0b221f7c0c9002e00743e383730436154c12d8a291a7214a454480b700aa02e42c9821707dd1c1669c821b0aa6096c6ad8529151202dc02a80b9003a164c10b810b142203243318a2906e60fbe0ae8133029a079c5358655070f19fc53e42c99a7200c41b980b9004a003c01185550aae085c0ed8515062233142dd85bd0b8a313429183a106820bbc29084e5036e287c1648a5714aa1c041a18a650716296a164c3ef006201542ab81bb02ce063c5538aa1059a0b243828386954f1c045538ac506860e2c55b4c6f8aa631ba6adc55304b627ea6a6cd39042e086c27f8529082a02e4012800f002e00742c98163092a02c41c58d4c874702dc1d18cdb198935362aa85530aae096c0ae8a8913f604cc3e580b7022217841778a809a73003c10d8bc51a4132a665483a09a6729c453781f69a43154c12d89cc99e30d5419b46a9804e004c3544ced800a0bca674c0c101d92a7627f8a9c87af0ee420c83d698b7140462d4ce58776035c1eb4c5b88b60ba41b74ad785c62dba4e0c455087e2702324c07900fa1922529c2c716dd291e1968d39089529062828ba88c9f01f403d864e947f0a1456b49df89fe18ca369c45b05d21b4c4b249d194a62b0a4e1c37106da0b1c1958abc937f140c4e848a7812e07da439c5551093140c5db4157859a2b0a07ec0bb02ae03f238bc1330d611be629d801f00fa003403c88730d52) (ReplayFast.packedGroup 6 0x1bcc236c0530016017c02e87d7002e05b21ecc44518090f560ad8052877b2b1437184190dc107360ad80e8837b01843c38b1282db056c073405380a6250c0b6416f8ee61dd41eb86fa82db05b40298bb5015601740b78d21160105be0b786ff00a62ed405581bb09ee2c020b7c16f176a02ac0308a610a1905be5da80ab02da06f40b7850c837b1b5c37f8bb50156017c02e8787037a348428641bd8222043c0dd8afe82db0064005819b00a613b412d416597f611b43338c650c6e0bcc1de83d8822b140c34340ff837a28d206cc55d07b5027e04f8cc481a713ac0b240538dae293438f805f00ba005c00580ff079e03b43eb816318f61d3c02f805d0016005c1e780ed0fae10e402987190e562e4c138871b0456279c397405380be01740058017079e03b43f687d70872123c20a8bb500c60184029856112e21ab435586b50c8617bc367872b077203e45088b2d159e2c94581811502da0364069859704ee2f7438982af0a06264c39d81cd03762d3207fca4d0e9e1c94055806100be058c21f80ff046a0a741ea86cd16610f5605580ff046a0a7438f805f00ba28fc142810f165103fe38c815d00be01740b1843f0fae04f40998061048619cc4d1859f04fe27bc12e85d51a960b1c17180ff08421e043c140ff80c6017c5b88b31167e03fc1fc83d49597018c030805f0ce6273a562c42708421dea556c3e30e850826556806300c2082411b83f716b52ab602f84a516520fdc5b344a580c6018402f84a494ab15bc11c4a53887a111423b4a4d89de02ac11044a584122cda1c2c4990709128e25184a49027204c43249c99392145a1ebc0d707ad27563538c6b08ae0712496cc2313aa23f2349c6931259292e21f87d388aa0a3a3adcb8f04d10b563ad87d280770f4c01d82d494270fcc596495d8a0a2572503c3b30c7527862ae8a4c86a710641a9472d80fa1cb24eec3f5017d275623488f093930d0c27949b592e22e5c4254979931e1efa491cbd3017d2486049850517e5246e1e380e6922b331c2a58964921b10d40754903804a004c077420f92b2083c33940a580e611241be80a48feb1fd43da48f7878627ba0ffc7c11036035c47641fd83fe07f45a748e98516325246cc8a904ea2032463c22f14a915962b28d588ae315cc2b84129896604a2004c4b300111a0621f86808d73115435c48b386ee18da44ec45b155919f627e867c90fb02cc5b2410d821a2782434c3f313b91f9621a89c8802b008400a47bd828a29923b8c13d14f11d7e1e18c7e8e1308bc3f241838aca060a00ac00d00291c1e116875e8d93012c60040bf829e02fa339c541164d110622a8441092916ce07280e30959146e170836689070b3421189d481e310a40d1406780ce243466e80f10e12248a078c4e70906019c486851b11ee13bc21e850b19ba03c45c5451b89ce246c2418067121a119c07884ef0a162d1c5c586c90886175c47487570f790a0627f868684770a0411d44e989d20482241c4ef09061ef2274c50509d1120e4908067121a16cc47b842511d218fc46c839b1206120c33985b50a35129624c84a505a5089e07c82268b67019c486841f0f7903c603380f107e211ca113c28b044e16ca078c0f10e0e1c26033890d0e1210a43de4757884a1202078c8f712421d1448d877111d2019c486863f11b20e6c3ab8067121a1ef421480f0907f06cc0c2477180ce24343b884e70346248a3b8c067121a10943de475780ce24343ab80f189ce248a033c0f11242019c23081cd1246139c48d8745984a33aa11dc22704751ae622082f48b5f091c1f6cd0104d50f6e5258580839b019c0dec4610b5d019e033892301e21ae44904067888a07344638067124606f42768915180a2274078892109ce246c41f84991512145a033c1bd039a231c0ad88170f7a03c4490855b0ee2019c48d83ed084e2b1421088e9122a23dc529871c80cf1ef40e688c702b6205c2ad8771092a019c434891507b61d1421088f70e930bfc2ba83c308111d1648187bd102e156c3b8891507b61d143a48c0318da21f41368acd009a26d453c8c37110a09bc1d48a2090fb153c1e189e711ed0f6e2ad88170f7a23a4075842701ae300c5038c0b07b61ab429788d90cf6291a434c55b0aaa09ec43485030b2e1dc62c084550d5a23a44818643084e33920e6c0f11242073449186b98ab6160435985b5037a14720e6c4e7054206f407889210e8a1d2448d8563190a11ac138871108b222cc13f8cfd092a08ac0e68b9a837b0e5c0de88e90b6311543b8440b8a0a2eda1edc067102e09ec2cb850510d106f63de839701e20f3c0de849508b2115c40b80eb11b2240c06b827511660f6c32385b10b561ad464286b9163a11a447b887d09ce0bfc491840b12e2340469f889c90fb142c58f46b9884e248c2738c0509da246c44e883f122a18ce24c84c887b70eec5fd83db084e0b3449184ed122906f63de81bd11b21ae422b8979102e09ec43485050c6621f44914979872e10540ad88c712f2248c2a98d3b0a0a06945d4831d000211a4481497997261ab4321827710d206941638978837b1ef42228439124623dc247887d102e056c4638a13037a11ac16689bf122921f606b887c8d7310e447b45a9884216a2319c0670c6516961668d2b193612d2078c4ef124603c42d286b31806105435c40f189ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab433d8ac3058e058c3fb84f884771e1411d8857174620b23fbc4ff0fbd0f5e40387ad07ae22ea3f9c4390fe331bc54683ea8fdb2b0c163856117c2230445c848311751fae4618a950fcf20bc0c588588fbf2fb42a38a9a8993139446285610afe1acc2d584a1099220ba3eec27910051f6e5f6843315191f662858b828fa32d3424d89d10f9b061c16380ca8dd7180c5a6849b13a233040c382c7119e032c00486ea8f8b04242d447c38196223a3d0c7b9047622ba3c4c45d10e510ee057843a8e5b1cb409b40fb884603ea07fc45f01fd04b61e2889c807f00fc61d41258b1a04940fb403f801e04b42c7858b007a00fc6834787849e1e2221dc0a90875178608885e08dcb1b943fb478584e21eaa3c1cbf909f300242d140cb819613e4350478194b2019a3bec77d0832109c3e2477d8f8610844b0477b89fe2fb23bcc013012201345f94775809a0bba028c08f00a11dce0c38b4c8017002c014476b887e041c2d4476982421c22069c2c701a51d6e090871e8dc7232413888b483e31b8c461409983e20262083c10704220f1c5664749886a1d221a9c353132a109c3f5471b8e361d6c3fd475d8f4209ec405842310211d6e13988048eb323e421087be8eab09e4411474f88aa1c9220ec58b08391cfe21a89c68e77155c27f858b10fe107236bc2df06e1137626e86d68827342c462440d881a0c1420947198aba1c6239ac273115d1b7e3fc827b1051195632a86de8e5f1174392472d8242168a395c88b04e62152392c57505fe10d41e1805710a11c7e457827310c9168e2d1888110b11c6e13d827510ad1c662af856112991c4e28286908e1321ac13988b488f3155c23c47038ab6166a37fc86b04f6206237ec50310fd1bee1158b8c8deb219c139827b1162048440a46f38fe6267421487de8de3236c033832d12091bb6148825a8dd722f413888a88dd315e41e186c0874f0e9c05846e58dca264421087da8dcb109c20c87e68dc709c445746e188ca23fa36fc7f108461f6236ec2d7065d1b5e4d589b28d9f20b413988288d9308ac14881210d911b3611582910d9334fc5048d01141d1b062ab85510b1e0bd2345c55702d2118a341c6431ad119ce14a80b08ccf020c0fb46318202039a305cc6305e911fe2ad847e8bef17dc3d8842111bd17de20c84270f650fb61f6824c8017038c00545ef8e1221122eac2c70b9f10cc47b45b382122cc2069c45f01a510761408120822710740894479878611e20e1c1c30ea9167e2cf85b3068a0d0c57a45b396d60d2457b459f95f22ddc1a38b6c8b072f34669400b80161d6a296c00b0e59146e00586c8895b002c2d944a58016265a243c00b095911e600589f088ef002c451446d80162fd2231c00b0fa1114e005892888a3002c521444f80162ac2225c00b12d910ee0058a0287ab002c4b543bd801621ba197c00b0f990a9e00587dc853f002c6a14237801630da109c00b110908260058630839b002c51041bd8016317a0ccc00b0d81065600582128057002c01540b1801602c20b7c00b173500a6005802882d3002c5c741658c061a12089c46313a503fe205812881f70b34241852b0a5a114c25a40f3998224ba043c427010d034e04986a1029a0cac22840cb8a0a024c0fb40ad865a2af2043ccc113ad017600580790f8e00a45c7805385b62a9a01bc03703be05a404385cf0c150066154850c802f032c082400b8dfe002c00c84e70e7d002e005805d0032034c21d8a3508c2014c557824f034e13bc3a2876880170174056800b00a6006400b8ac901da034c21d86dd037902b600c80d3087628d423084e709de1bac3a286f080bb1b5c06980530016005c0b680d300ba1154079828f003202b418b847908810176005801701da0174079ca530031034e00c80f308c2263423b405f855e0b4202ec05300be017415587d68033006437f40ab8686112a030c41d17c500660308019053e1df423b406397a21352030c01900c602b423a873500c21d643b585f70eb9018e3a780190e6a018c2148bad0d6a175c4ec872e80c7159c37986e1136e1194372406180a6018c030805f08ee2b2c2bc89cf054e1c0a00dc5010a35006602980ab043602ac275801701fe02ac1d9845708aa034c21c848708b21a0c65c800b00360bbc00c8199002e03a4056832f00c6017c37a8bc915fe2c245838b0d16162c140668b0f069203ea07fc0ab07aa002c00b80e7003206545da84eb0a4a2f2407f86f513ee165a07fcbb50d1503d623c85b0815702ac1558052815702ac38c806100a6017c15482428157160c055806100be017407f84390dae122c07a878501f22c9456781bb1642087c0f88321063625745768b2f16560d243bc40f5882a25c43568643087e10e402980ab00c2017c02e80f501f22c9456781bb06420c6c590815b165e2cac10f81f112ba2bb41a4816e81eb1ad42f786ad0c8611ec031805f0ef608240e680f502ca2cb411b83bc81eb03d408941cd80a6035c0ad86fc82cb11ec0298017001605940e68b1a877b014c15484a48413018c030805f00ba2c945aa8ad516ba03d4085816586fe059207fc59f08da03fc371805302b6199c1de855708aa175437486f10ac2014c5da80ab00be087c1548597089e14140f982090dda1b7c57683490e95199e029805f16620aa410445d5802e002c07389c08b3f) (q (ReplayFast.packedGroup 6 0x8a4254821b15de161435985b50d5a184c1318805121d12a62aa84a904f91fee2ad880a8dcb13ac3fd426b8452056c275881d0ff5098e28c88ea845308a40af42438af209aa114c56104520a4427586e48453098c2708561048613ac11486e595de320a114c57d045628240e08a7107da15e411489e10dc9090e121826385c62a6c2a589e90a82138413185608487208c121883f0a8a123c4df483f863627a2121c2a9104603ac270821b04860aac6418b1901b229ea121c56109c2282469f8a711a020aac12148238ac213ac38d864f1412080460a80b084c71c6c69f88c70255072622a8d3f03922b3430582629043117400780e51a0d1fee59c87fa903f08b441f44a98952000a3fdc1210ff61da240ec99b0aba202e1ed86f28ff71f8c68187fa8c4f0c5c313480788ba27a42298972900b1bc467089048ff7216c13988a48fef2bbc46d47e39282218a2b0c4eb15de227c577884100ce158427086f1123a069c3f147f38f5609d43c847f190c209ec40746f580ce15ac37a47ed91d62fec48247eb8fc2109c6b147e18f3609ec3c847df90221f7613d88628f4f09ec42d41b18362088211fc5790aa2103c11f800281e3119407847a5883e32ea1ccc4cb07311e8e05382208d3f007c01084b08b131e8c3d34099979a1a7a023c0470131059655c81651a9115ae5f285891a9115a62b5894f0ad225522b5c56b0ada26c23d1c7a30f4a108444147db88be24823e8c4b917e51dae24b892a84d71dac1354767863e09b228bc517183a1d9a3e6c5170f8b0e5c375423384660d9a105ca7904151f0e27e83af0f430b7c5224795859a339c523429d853a075a3c9c0af05391e3e52d828b0f1e255a3c1c4730f051e162b187108f0709545c04185830a14b426d476b9742090a3abcb5b021e2c920efcb4115e6077c5a740cd805e00b406647559ac226b423487e08e77119c3a247259512340a202c455051e27bc52e8405140d1bae33d86031586345c1ce44639432121c23146e186860d2457e40d397f6181c06880d2893f01f403c81f6889b126c3a587cd152908ce15e8328846308c40e78a7904dd0026033800904661ea2004c2330012109c226849f126e09e440e449f889a002421484210466127c39286e10dfa1baa392c939127a1bf622a8ad6893f11340048429084208cc24f86e10dd6173c163855b0e961d52375c27910411b862108279103d127e49c893d127e173c31f82c7126a02b449d444d8012109c2268233112111360048233084211742268ad711251136004845d04661084214844d093e173c1638c9d1131127e2108892889b25444a5872516de127c4a94419859a02b21f3c79308321e52119c3e704661b821f3c2330012109c64386eb00121084119856108aa0f9c2c086b30b56113456b84e1106a352447a444d8ac21604356867b089a173c1638ac319190f9e375800908420f9c22a8ad711790f9e3758009084215841f346eb801210a41198c8e8cb309e440845d58f62108c3db423384661752307c429084e238a2eac7ad0012109c45d882f001210a4210856108ba17542c086b30b562b5c2708d4912ed17562b088c107cf230c45e85d50e95002603383e70012336444643e78c1e0f9c00487dc87cf0f9c004865887cf13ac00483e70cb3166444f43e780120f9c44c85850d5a180c33d849b15e22b0c4488187058e33043e143e78afa096400484ff0b0a1ad42eb83e7112e276444a460f801222321ebc5550df900264da80090ac215fc35985ab105e352427088c48013196464686590dc226d430785610afe1ab432c80090c8615f412c880707ae03ac45d88bd01ae10e458c460f8cb2183c370c23b0f59183e00486590ac215fc356867b1586183c16385cf0afa096413c876b1019183e2b0857f0d5a19ec56182c70b9e15f412c860e8cb326d446187ad001215842bf86ad0cf62b0c1638a95030e126c22c86030afa09643f580cb1172330445d8b6f0c1f1dac45e44f99a2a07da004c161136a1eb4004860f0ac215fc356867b0fd6180c27c88c30fa21fb227cc4f91185183e2b0857f0d5a19ec46087eb0afa1acc2da84f10e5e23243078d031171183e2b0857f0d5a180c3e8860f12ea0c843e2460f85be0692264c2790ff1114e07280e308a50026275800887cf2fb43ef865915190ef60d283bd0a9900260048c8d001213243078d470f7223942b0857f0d56192c2be82590dc223cc1f387f312110f9e27f85610afe1ad42eb8757090a09c42308397115e02142a6858b11fe23541f3834906862a1415d8af68dc31ee40c188fe8c1f002426485610afe1aac5ca857d04b2183c3c184ff0fb624243708a308c1f002426485610afe1aac30788f30f421cec3c14659863a0192004c4c900121bac3c2856102c209e46398c870b1603cc404843918de19623c2c5610afe1ab433d8ac3058e173c0b046eb8f0600242be82590fe6058a004c4c900121bac2b082790f0a203407c87908f0b15f412c816104f231cc64387f70b1603cc32c88088dd7155c0b0845518e62b6c09b423b84f21e42004c4c90ac215fc355860f0d5a1e1437584f90fe2002411d47f18afa09643f887fb07d70b241f547fb864e01923fbc109142113e62b0857f0d5a1bac301857d088e1f143d880f309f21f443d746eb8dd6237a3e2c57d04b21f123c2c5610afe) (ReplayFast.packedGroup 6 0x344c02f4511839e33ea046c08d10411216148834a88a31b742284477981a246c4f6446f853e00221a7c59b0e221f14361429f89520a7c16f8387053e12a423781a50d4214fc1a7446f853e0e1c254846f09fa2eac16f870d028a1f0a237c387053e12a423785570b16117c0ad87cb0b2d0e2616f8368853f0aa41c384a908be2aa42428505012615f4259821b042a01b42258beb08ee0a7c2a683890ac213c223bc4770a22153229fc31b06420692242c485070e04842378485097613941c384850242156c2bf86ad0cf603cc29f86ce8ac31ddc29e80030712136a29fc4b30dea2ffa25dc60f0ba912a61a980f0890b056c1c34453832e03c21c3c38700110f5e1d682df0b622a6c5258705185e0da21c3c453070e12141eb845b0a0a34721ebcc130d66114c10d869d0d6a175c2028c13090a114c1c384570a0a2edc359869d043615f41eb448588a6304c359869d0436320a229c45315de1bfa237caef0e11114e60986b50bae0e1c23784850e362b043f8875d08a5121660986ad0cf612cc241c78b152a205a237c3870762115c27e8c130d5a1bac308445393b21f72202c90511d6243c21189d887af095c075897913f50f462148484875710fc2024387852a0d4e0c3855b0f010cf62a78a9a852b0a540188c8901e200c4461829581e20a5469842e794ca13e214ac0f105ce09e414a880d190a126c16c880e85cf03c414a88bd190a126c45f82d988d20e1a14ac0f102c203c4642855b0e960b1c16685cf190d08a62e7876b17210066620801883a312bc40f4053878a014a02ec04500b902960a980a483931da437f4019840a00620b7c1330fe9041e2238a8a81e303c40838c130d6616d4356821b0fee19ec0338ac30936180c4e480670c061bc41ce4139941207046ab8066820f03c4018821b15de245a079ca9500cd03c6079810718261ab433d816f01e204e40e4820f106107260e88c130d6a175c0e488390d9e107441b884108ca1e64214872283a3304c356867b041e1b7a09cc15b0271072660986ad0cf6083a09cc031020e05bc07980f118261ab433d855b04f61fe43c58ab5174a0b1c29785cf153620342a7880f08d204e438d40f18392218c078879a8393056c38d843f039103ce0b7803101e6304c356867b03a2083e54b80668363235c16688e681e7156c42d885d01e6109c3cd416f820e00c4432881302de304c35686130e6a34fc46a88e5022e23fc682806682df056c60986b30b6a083c46a41078362041c0b782290dbe20c441c86cf083a1cbc42088350736018441b42298062041c0d882950ab60b64114429590b605bc08381b118261aac5ca8863052a1c6c395872f10be23a442b429582de041c0d88c1310c61ad42eb857d052a1074397858918461c8c435429590c61f84078c0f110c108a646a8c130d6616d44328813041f24246818735083a245a0d8c107006206c441d8831107203ec41941b18062041c2ad81b105b200c460986ad0d6a175c33d855b10ba083c43b842313b221d2107c483059a0f4425d41b18eb6083c4324107820e06c20e8cc130d5a19ec41d88331062055c033410782de07440ad81070ab600c416c8812820f056c21f87e10afa095c018874f020e08a45a1842110bd08a614a8bfe83a300c40ad8c130d5a19ec2ad820f10ca07443d38d630fd603ca107cc130d5a19ec4098ab504f6358c166880883a31e2c3fe84ba82df05bc0e882290dbd07462ad8c130d6616ac018820f03a20b665a4806683a3219c0e88854841f304c35985ab122622640e8cd4900cd05be0b781b182b61b7a0b7c031036207442be815b102613c420a8c130d5a05bc163840483a306c40e8857d04ae0b640c5820e85b310fc5a1420f806206c40ad81d1041e15f412b8c130d5a156c0b787e10c220b1c5a685cf17fe084421f82958b52217a107cc130d5a05bc1638a4a83a300c40ad8812836300c40e881b1041e08a609086ce841f074401881b102421bd439541b18eba156c2bf86ad0cf606c44098d63059a1e9c3c589f9104907460ad857d006213c42be82570fd607443f0843901d60c9c29280650212123c2cb89cd0cd627ea0e8c03101d615f412b8b4316320eac13d878a836315fc356881302df19ec07b84bb0f1609ec433403189c208a40b1845308b208a42b0857d00620b8c21f89c115ae2a6c60f825b0a82152c2a78b8713d20cf40b7836b12b2083c14d416f827a09ba018c4eb08a6116411485610afa00c40b78aa9052a06c43be849d03a106c60d889e90956096c29f41b185b20b9c15385790362096c30e8244852b114c1eb816f8452168c2758031082a114c11485610afa005414a857908b2096c0b785d2852b2bbc1a9416f852a05bc24a846f016100c627582290ac215f43fd8789006227a40d8825b095100c63c482290afa13ac2b081db09660c6c18f831704b62d0c56f8b7d00622d6c0d8c1b10ec91e263c487fb88a6116411485610aaa212411585850d562e54356860308d62e340f147898452168a372c2711171114e2b0822908a6304a29fc7650953187429f44538d5a1aac3018b95190a318437d8d0884531384114426383660932114c22904c60b8c22985030f12201c00f8079128d114e114815b04c60b8c5f08c910452056c372426b8a96114c4d04263982e08a413585030952086c3fd826b0a06))) (q (q (ReplayFast.packedGroup 6 0x10fc0754049813a11ec02d807d16aa0ddc00e8a4f14a2048c56a80b7029230bc04d809516220d04007804902160e7c5a98b250c7a0abc0828c6507e20bca0a4ca51149e00740f9859682471a9c5df8c6a813b057c02dc07d16aa0ddc02d801d149e29440998145027e05245888b3d017a027456a80b7021604445928b5b037a07bc0e28b53055e07a45ae84d702460bcc1f881090baa17bc1348446824701cc3148c65177631a409181f916be11240cc838d16ad07be0a98b5d03d3100423941c5949e29440e28596837b00740a48a4f14a2165c0de8b53038b01241b28a0a837b007409f8b3d028a2c4404e8ad502222d6c2458b5d08f606f45ab844905f506f6528801d0292293c2cb809d15aa02dc0a28b11027e2cf405e813300fa2d541bb805b03de2d3c33f801916a1067e5ab8155871a2d7a04ec083003901f600e8083003a0e5c5278a5115aa01f404e8b110f7a30bc282815502b3011430c41558eae34940a0cc2f008a05143de819f0389027656a811106222d6a03ec01d149e294403e8b110222153203ec2cb0f79007603e8b53003a027456a831b0ead027603e87c4803b007408f8ad5003a0dac588807d16a604443a1401d80fa2d4c04e8c97162200742018b5b02221c1200ecaf3013a30a400e87fb016a2d5402d8c9716221a9459e8135185202e4012800f004605045a8867f169e084c1064141985200741548793037904be103838d0cc50276579807d16a605040978133162200d41f880b500e2293c18f8ad500aa04445ad840307fa10045aa8b5d0e461ac45ab807f056e055400c8b51013a05640fe804f0bb2077c51641558af2293c5288201030207a40aa82a904ce0a6a0f4c14d08b2135c0aac34b041904be5888517046a057415082a904862d4455b812f045a2cf409a85f9169e080462b41418a2e0fc403e8b5315e6293c026831f02a2050403f8b570c4a2b5405a8a330b96319418389bd16a9054656a802d009a0fc415b82b516ae2d5438b8bd68283013400c809c82630304556408b816a32a4044407d95e60d241638397149e1d8c045801900f9022e3fd8ad500aa0d245278019043e076c04585d10a46182423d816302be076c04585c716a21fec5278a51089605440fe81e916be165c0a383d5071a05045888b5d16ae04c459e415196a202d403885d902aa05445928b3d01921a9455b822b1831087e527801916a21fec56a8055069202d40388265026618d42e385d10a460e8428a821f03f208042ec815502a22c9459e80c90d261a92132ca4f00322d443fd8ad500aa0d2405a807104ca18e43b6821f03f217640aa8151164a340459e476d8a422d7a132ca0d0c1101f65a8807b00fa01fc61f8b3d169e0da4132876c8ec71d8c57947fd820a2c923b1c327062a2d6c3b18b548ff70de45af83d516b906d61a481b48ff3020c579420d841a2d7a3fbc3491aa218d23f8c31316a91b2e5ad86cb0ead1fbe1bb830716a91b2e08886a5162208ac36547eb86ea2d5a3f3ca4f14a2165a3f0c3f111651f761888b548f970c6c5a947c5863e2d4a3adc39f068231223a1c31b16b51c161848ad48b870cdc5ab454d860a2d6a252c11116210ef61838b5285db04ac59e42e9861a2d5216ec32116b50a962008b248497126c04989c3072e1c120f5c4a5005615320c8c1ff14f62784651409d854e092a034c75b0b1e162c281809d054a064425f81eb041a01a41b842a58a92151429e854705c20a9204ec54505da0b0c28182dd03ee02742e1817485bb163c28184bf05ba0dc46508069864a01a216ecc710587024c22f85030aaa0ba43a18027004a004c16e83bd0d422ee424982c30b16314468342e982c61f1417484bf0d4206941c0844a8e870ba425f87da85d31f1422f809305d2140c2aa85970a8e14f42a28549024a324c15280230e8605323e2c07f05c21a82152c555054a16342a847a797aa11bc0ff461788ce185c2b2452f8f721c743df450f8836105c3db43858aba0e146a0448580222fda148c50f1085090e148822b04861212072c0e502d1143e618886c8a13304c35686030c261194196850f1576252413f852f022e14240fd46cf884a1b3a131c54f0a82098a0c9c193032200a2066c0cd19891e9644b88910ed6224a3c4c7e711851e1e027804909f11e063f782688eef150460645ab8b5633aa3b5c4170ed3119c6b247678a0232b23adc5550eb51b5e21f89ec86670eb436b42fb86fe0bec199437f86ea0d0c3044351989a169c1fc837f19da1c020f0c35103c11d761948495071e34da324c0af0441029e05388710c9208823adc501173d1cd62b9823880a30394028472b864e1d9a2eac5410ba90e4e285847304aa2e1217ac99f05e9040e1c981028e472d541bf8b5c85ab056c16a471188863012384c50314e51b3e4ec8bfd17f5145e2bc86ce85d30ba440343a78afe1acc2da851686db0e9c1b645258a4a13c2322c1a50a9a0b1c19586448e0b08f44cc8a1a8deb27d45fe87a48dbf162c35d418b906e062c43044518a9e08b4117860b05ea114407346dd9aa61e6a367c22f12651aee11582910f0e34fa335cc2d0601184621a84510c1f039417289a08bdf1aec61c45d58a96153c2f745d3954203da175c053065e0bac072828e8b6321b413988b68b5731d407b45a998b209b22c4c181114d014617580508ac3) (ReplayFast.packedGroup 6 0x7423d801900660f3c22a826d018e016c59283f71766194c62680bf05d9016e00e8033007201062e7836a806700cc00e805f00720bc41d6863a806700b45328af300822d64178801d00662c9402d848d0e4500ce0208b5900be2d6c01c8b53005a007400c87ff15aa21f42dd85a710d200ca02dc02d00be2d6c01c8b53003a11ec00c83f70c6e18b45e884d9017e10c459e829501862b8a020c05f16b600e45a9802d003a11ec1bb8063016a01041cf8ad50c7a17fc63289db164900e602f803916b20c6456a802d06be2bcc1838b55009a2d6c00c887d0b76170462684d900b60f3c07780c101862c9459e83f7017d016e02f8b5b003a11ec00c8bb3085a2c941f8836a80730c1c5aa802d003200e431e85bf00b62d5c0448af310fa0562044c35714c900e61838b550112051c02f8b5b06ee0134016801d08f600643e78ad5016e00e4098839f15e62d5c1a0887d05de170426c84bf052a10c41f981bc828f00b44814131803a11ec05b803902620e7a02dc05f16b6319402d89bc8113017c0168089056e014c5ab86bd15e60d1403e80a5863e2b52044c3cf16aa00b400c8089063e2b54052863d0b7e21f457982df14c9029605b805f16b60ddc00e847b00720e7c5798341038902261ef83cf16aa017c5ad8377003a11ec00c83f1085a194c2f285a70c7a26f45ab8c07071613ec625834115e602d41cf407d803221f42e285230166007423d839f06ea2d5c03f87fa807300b41af8b5914ca007423d80b70071017e00e802d00f90106016801d08f600640318cf319b61822016c02d028a2bca01cc34106ae1fac1cf402d8f9e2b54016803916a604cc00e8019027a056c59e8041164a0dac1f8805f16b205440748341068a066202fc0b300aa11ec00c848d175e2d745ab8049014a11245aa81f90dce0e0c05840418032053c020848d09262d745ad89dd0bce2eec5e78449175e2d5a020cad5016601540388b5900be1fbc020405f95aa00642dd887c8083053c00c8c4d0082176419f8a2b03f20a2411a825d052e2d4201cc0390166056201cc133003a11ec01c8b5b00be0c8c1898b5916aa0ddc3fb405f8266006456a867709262d6201cc05f164a04cc01c834106920d1c5ac8d1916ad00e601c801901d217fc56a405f80be0fd45ae813d167a00740ad8039026600640a380890b8e01045728a2a828f0d242468b5880bf007401c8133028e18b42e6805f01122d541a083470b85051e00c8bd1017e04f459e405f93b621a45ac8033891a2d7200eca4f14a200cc00e81e100bd03a643e80b30ce9017e019801d070214a41da405b87e2051a00ec03305ba016c2ff8ad516ae00cc00c830d16aa0074579804907e20fcc5e38b5c803b0514022801d1786016e5ab803300322c94190830d064a2d6c5aa8ad507ee01244de8af30c5a2f4405f8513167900ce00e805b16a601346748b2516b2017c5ad805b16a603a45aa83f7063e00cc56a4131868a2bca074c3bd00b71f3c5ac805b15a9018e1a0834914ca2bca02fcb59003a006402f8b53009a0c741828ad516aa04c40d780e917862d7405c8b2507f2018c380413196b22b5405b8b55003204cc0a28af3005a21f42dd85bd0b920224519834116ae04c4592835114d22d7202fc15900b7007407580190266051433b8af28067006426a8bd1017e1dc459e401d80be2d6c00e8b59079e00cc0a58b5303de2d540a3805b03d22bca0f7c019062a2b5467985c50a4607bc1bf8b57057a133c5af41ef88fa2d741c7847083d305140af414b8066017c5ad801d16b20f3c16f82d7063e0c1c56a8b55029607160a3801910fa170426c8049085a2d5c23e81bd89f62d72019c01d00320fc431f803316aa057c5f0831f05ae2b543de8af3009206661808b5680b722cc01c83490ac100ce31f8b59079e006418a830715aa2d4c5f0803319e60cdc53285bd16ae167c261805a828f0fdc1b58b2480bf00745ac83cf07c62d4c0a3834100be05663e78ad480bf00640198cf30b7a130c02f87dc828f0f8c5a9801d16b20f3c00c831116aa0abc0ac87cf15aa00cc0a38cf282b30f8c5a9834902971ef4579414999e60d0c15881478ec216f200ec317003a2d5c04e8b5305620f3c00c83f116de052c5798039068e0b44310851f0b4e17144de887d16aa0c3c56a409d803211cc3a38b5c803b007468c4095879a10ba00ec01d05d1016e15882d0806f095423784dc803b0074528803706ba1a42024c68d10f900de5ad801916a62a9c1e18aa50ee20dac5ae8b3d164a0fd44918868803b0d041e7801914a20c8c1f18ad516a600cc1858b5500be147c2e2887d0d2a2bca00cc05b15aa02545ad8111162200745ac8a4f14a200641d98527028e057a00cc01d16b2293c01b83ad0752082400c801d16b212345ae847b00b62b5404a875716b60444588836b07e2325c060804915e602cc02a8b51156e1e7c0fe86cb066e2cf40528b56806f016c56a80950eae2d6c0888b1106d6325c2bc80c100922bcc059801d16b2057c26b8133027a2d443ce8b3d087608241da8b4f0c7e00dc5178b40813703ac07380c704d9012602481451622016c56a811116b6025600e832116b1016e00e832516b1012600e8b5901062b540af849316b61d5c08881591621007600e804901062b52024c04900b600740af848f08ae2d6c53284a480fb)) (q (ReplayFast.packedGroup 6 0xe2016c01716ae00745888019005e02dc0168cc516a61714291839f06820d1435e8af2807300745668b5b162200640ae8109174234fc6028b3d03fe0f9c0b5811b0ef900d600783f10066005c5ab801d162200645d081af02be2cf45ae84490f2e10fc0b7400f87e200cc00b8b57003a2c4400c8133006a2b54017800f00762e8459e809d0916124c5ae8b5902a6112405b8886801f0fc40198039001e041201ccb5516b60fcc5ae803507e202740998033003a293c5288459091a04240828005065217540128af305ea29b415d836505dd00d61f8811f00672d545928033006a0fe41fb8b5d16b606bc099808315e60c8c0024035964a005c5ab8b55137a007458880bb003218b45e88701017e33fc5ae8b3d16a201ec0ca8b5e80672c945aa801716ae0074588801915aa00bc01a8033137900d65928b5507e20fe41fb8b5d16b6122c6948b5e806718b46598bd10b8a027c4264017802e0c8400b8b590fba00640198b53006a2b5467985bf016e015401c801700822c945d08b3d00e6011c0a9803c808f0ddc03f8c6903f205540584041802e00e401d801900662d4c01a8ad519e616ec6268701007b07945ae403b803a2c4405c80bb0ff900e60198b53003200e42dd8cf3006a2b5201cc3f100662d4c00b85a7189a22cc5aa83ff00b62d7201ac7f900662d4c00b803507e200e401d8b5506462d6400280b5069222cc1bb813318ca18f4511403b80720c4c00b4039806a02040198b53002e006456a80b300720ffc5ae805b17a2063a01ccad507e200cc5a98017003a2c4400c8b55019a16ec2d38c4d0c6e028c391884d054900d600e801700662c4401a8b3d026a00141918040806b00cc5a98017003a2c4400c8ba1164a02ec0f28b5d007200ec5aa8723006900ee18580168073005c5d08b2503ca2d7400e8b11017600cc5a9801916b21f741bb80358e020fe42f68cb30c6d00ce18d8017806a00cc00b830916a5005e00b8133006a017459e806316ba007458880bd00762bcc5ad80190c5600e42ef4017806600ec5798035007a018c5ae8b5b003a2c4400c809706aa0d5c5ac8b5308fa0f4c023842d07e2005c0af4047803a2c443298039989a043403e403380762bcc01a803d00c62d745ad801d16222d541f98033012e0d041aa835716b22d4c4598d130efd00ce0318b5d16b62d5401a801d1622017459e80bd003204cc01987c4806b018c5ae805d167a00ec5798b5b065600d45ac835519e2011c5aa8089026600e2044c3f3003a2c4400c835f052a2d4c1e9809510d101f60378b2480c70cec01d8af306b60d643f3405d80c62d7402e8133025600945e5405d80ba2d645ad803b15e6018c5ae838b18962d4c00e8b11003201f459280bb0c56177c2d389db17b22d5203ec06316ba0e2c03f80c9186a30a411586730c29018e01d8af3027e018c01d8af3065601745ac803516b611f4230801d16221a9c1ab835916a630cc1e98495104d018e02e8b5900762bcc099832b006a1a9c1ac8c6b0a0a1f9a01acad5016e00d202ec03b0bba2bca01dc07d15aa00645ad8bd916aa21f42e084d90b7a130c2dd85a7065601745ae801d1622018c5d78aa516a60fc41e982af05ee10bc1c2803a80fb0c94031c01d162204ec002405d95aa02cc01acb5b16ae00745888ad5005e006402e8b5908fa0de466285bb0b8a169c291839f0682067c01a8b5b00ba2d6423e8ad506f2006400e8b11005e33142e285230eb5017600e8b1115aa00bc00c805d198a16ec2d38baf16b600d601a8b5280bb293c52881e0806b21a419b8b54800b018c56a801d1622001405e8b3d00f602ec5928b59006a0064074834516ae04bc5af4005800a017400e8b11006a00640318ad501d221f430283410b7a076c61e80df079e01f425f819c80fb076c0408cb103bd018e18f800596b22d4c31a85cb0bc6319400c801d162200d40028b5b01ba007458880bb017a2c9459e8a3917421f845aa40058c6a172c2f180b507a618ac00281b480bb2d6405a801d162200d400c805d16b6018c5a983d30c6a06d42e5800513c9018e28a8b59003a2c4401a806316ae0d141ba808a80c7018c382801d162200d400c86a901d1018e02e851516b20074588803516aa0ddc0458341068a2d5c15b84fb16b22d541bb8b5b0a2a00645ae847d0746029202ec05d0fe214545ac801d162200d41bb806316a60d240454063863a01765ac801915aa19dc3e5405b803a2c4400c83f1080603f45924041803a2c4459e813515aa02cc00c8b530cee178416e8b588073007458880bd00322ebc5a9803390d230443154017860e0c4400b402d99e6336c1bf4017803a2c4400b8b2501762d4c5ac8b5b00320c5456a8cf30b7a30f40704017823e2d4c5ac847b0032293c5288ad519e61714291837f16ae0af426984cb002d007600e802d00722d4c02e8b25018200cc5ac806300821ffc56a807d00b500ce01982e880bb00cc5aa805d00bf0c345ac405d8f9e2b5402e80c3167a00cc5aa803916a600645278a5119e616ec5af8c4d07220fc405f405d80722d4c02f802d003a293c528808916ba12342448b5900c61f3c56a807d15e612e45328b5f03ea14b469785a900b902263b88b3d00be2d6c00e847b00320fd44ee85ed17a214c42e0842d079e0564016801910fa016e3e38af2806700e402f8b5b005a) (ReplayFast.packedGroup 6 0x124045890f043602da050c08b09de243a045c0670d3a01240508aef1222093c602841501462424323808b11a61c4455988e31a5623c2045c049016e028457789110dbe028c04589088147138405184ed1221028e48585150aba02d2050c839014624440508909112e15ac270890a8147028427689088143225c024829f1222154c05188f10ada02f406088d309ce242c41c80a102c9030605b850508b62edc456828b069d02f647880bd11a623c447188fd003a143c060864d0305030647180b70c8600645488810817b238c05dc49b0a1e1692051c049053e244400e88970a2a139c41c890b1a9205940d380950d0a0cac163867b01460284469863f11c603ac5bf89af0a162c52051c0b70d42359c4698a8f11c50126024890900ce02ec48780bd0145012605d890f0092242c57784df122100663218613003102fe612884a817b230405d890f016e019c32c82c300be242205dc04909ca242a024c04912220024024891118261ab430188c100ce128427a849d173207041a688ac80932304277890f01761b442fd8897115a08ac0338b8d0c06012205dc6c70b6a13bc28c890e816f1f7c09087e2816b0f6c48740a38146234a052c3c30c21028e24d85190d32180c27980a1865a23f204bc3930fca0f841218393192e34d2045c05f1901022640080f680931a6428c4047834e2dfc002402d953e04842d8401d81461efc045802d0f8200743dc804700920222016c08b01461efc04b80a50f6e13b43dc802d072e0282052c0970116028c3df80b50f5e0e6c01680a4816b022c31f80968143110423080a0812f028c3df84e70f761e343a24089803a1ee405180890f7d022e05a87b9003a1f043d880470f5e0b3405187bf0f32025c27387bb0ac603dc04a8c250cf21ea42cd85a107b2022c3d64097816a1ee400e87c10f62011c3d782cd01461efc3db839b0e3a025a05ac4ed01671f040518aef0f7d029627687b8808f02943dc804701461efc03380b30f36141434e805f0d8e1fcc11d858b0f5a343435d87b70f522b643da40b381461efc66a8798814b13b4023c34101461efc3e0801d008e1ee2051c4ef0f82007427587b88143139c3a287ba805b1454259802d0f6e173c16384e70a5e1eea016c7b508ca256c04b401d8afa00742be8aef0f7e086c016409f83ba019a04ec457081500763e087ad00ce126c2378c130d5a1aac3018b95003900b63e0855b005a1e6a04bc4e70f75025631989f301ed022e141828500ce1eac37d87a881131ebc3db8d030d361abc6a084e10f75012604480490062155422a85cf09822edc3f940898f66157c1ed408785c611544e0843f0096026a023c7af0a02138417087bb0aba011c04383a700cd021e3d784e10f761574023857f0d5a180c32184b30afa1b6436a845b08be1ed43d8879107762fec30380db01aa128c351806703222ae4198817105a5011e023841505c213842808c9108ae0eb45e080830465011e27087bb082a18fc25d8457075a011c2dc40819a9228dc425407d84560fb203dc555143901be5ff882a80c71b743dc40618b2e14ec0eb405f88be1414125405d8422349c386405b883e1da2024c45d15ad00f606b88908073224c2348894806b304c3558b95006a22d44828b9903520a0c4878049119100d6033803d006a1bcc01c403d920a016c01e8c77001208ac60989e711f21aac5ca86ad0c06162c2aa874d171a329c48e82c3094e21e41e481930061016e02d84591032156c01a88eb120a33343df405b807a162c0ad855515a21bfa023c461092900f601e890f122e00d4475804904461efc21380870b0a236c35686430c26011a024c9050ab600d447587bf193e056c4bc40478f7e24143f68019131d00f601a88eb084611ec01cc5850d6a175c2024035806a00f401c890f11b6019c6418509120900f6023891708ba00f456b88f8808f00e4487803d11f21efc21485850d6a175c240846117c21d24163870f123900f601c890f0226241201cc0390eb200f448b85cf058e156c020c74b00cd00f637e87590073241401a855b0072245c601846f007a1b8c078877300cd00f6356867b0b1608ac11489e711f100e660186ad0c0600d403386f11572138448e4035806a00e201dc55f00c2196c1cb832b17cd00e622d85570dfe102c641403598261ab4301867b0ab6019c01a8917152a11346b840358d020b0c0e4403388c225ba017c1a7000900b60338b490f310076381849d09ea09fc3d581c1140900661dd80d2802f0afc204400f88ae116414a4005800a0ef40168b5b003a2c440078ad5005e001400b8b5700320f4c0a4805e805b0c44002400f862a0016002832515aa0074588802f005a04cc007801716ae2d541598019009202845798c3d027e2cf405e80dc800b00b4099800515e62d640198039016e00d201cc01716ae003c5aa89bd196617140168133000a2bcc019801d162200643f4803580de2b52016c15f006a2d640078b55002e2d5c5278a5108f600b401c8af3016a0d1420840398d4e048c1b189d4805b00d45ac801716ae2d541bd802d15a900d6019815f092612342488b5d006a005c5ab801d162204243528987167a11243fa403582be124c0198a4f14a200e40af848d003a124c39a84911622261c3cf8c1703fd003e007815f006a003c1f88033149e294408480398baa)))) (q (q (ReplayFast.packedGroup 6 0x13e13d81db0966013c60986ad0cf6120a027c1db0242304c35682730cf6083c416404b852602c201cc2790ded00c6282807a802f005c006874f0e5e057a00bc017043600e401882e309e1005e00b804b0ef600e40068259006210d431f83cf08f60fc400487d90a1610ac32985a715562dec4de830716e9012e01882e300962a7401c800d05ca0b5c0278057014a1ce411b81cf042e0a7202bc039177a013e0068008809700e401882e3058e18fc006808b0096002448c404b816e002448f88dd07361c7201cc435001a00cc51e403197c2173c0af4029805208dc6644017886a00342c78b6f0a7a0f0c2a4854500721b02006c3c30af203340688031001a18fc21a801705ae012c2a286c10602000c03e8579184e013c2068249081e0e3c300847502b6096a027c04f0af2015a03ec04f0af2049c02bc101178a034a025c00d0aae033401880170af20f0c2c1401796de1cfc5f0858f00962e445408435078618c4093400d806203342bc83c30aae015c006801f00f21a7c0928550801b015c00b8be105ae0f0c307809901c6003406885790aae00a403e8a7102fa096c2c6866700c901f600680d1019a15e42fa801717c20f0c30782d70132038c0148057001a10d401880d1019a15e42ab807d030215e4338861d04de050c29281f680af005c5f082d70786183c04c80e3019a1d2404b80290366015a04bc00d014d005e04c84350786005c136860b0169005e04c84350c7e00c406685790786155c2ca858f08aa0f945c88097046202a425880130582005c5d88ce2815310d41e1812705fe1d245d88b790651026621a863f006203342bc83c30aae2144063873f0dd2072c2ca858f05ca02ac24f847901310036006803104360344278407d8bfe034a006c4350c7e03342bc83c3024e1d24080800d0a8a1b0419d85ff00f9003621a83c3024e040431f80cd0af2155c50c870701aa003405284631a02182c69f8595012d003621a83c3024e04043a4800d0152317407340d590a21cfc2ca82e5093e00a2069c07d056e285204bc0d305cd01f603285db000501ee22d877880630f0c2bc87e505c610d454d8be1006219a469a403185c62f843f2863f0062033406a8b9109560f0c03d850301a215e43b282e70dda01f2018c0cd01aa2e4425583c300f6140c06885790c7e1f941718a9b15ae2f8425e870909d600c4173809702c103562c78ad681a30344171843707860344066857901aa15140bf80db05b628540ba40db8786155c5558307047d035606a8a1701a210dc1e1860b019a02d407182c7006615e42ab8b910572277c24b817f0f46118c1978181060e33dc2078461196a075c0f884b50cf61a6406d88b50e8a22c206dc519059d02d605a80e681ab034406685790786155c2ca858f08b611745c882b909ce0266258809901a700442c440d1886e03342bc83c315d2359c55389c70b2a163c0bf8b91090a05e417384ed150213341cc8cb500f90336115822d019a034c21a80d081a70f0c2828091143e012c27c40d18786182c2ca845d0f0e271c19c82e6819b0334068843308aa1142068c15f019a08b405240cd8a920334068811502bd0346066822d01a216540cd849e81a310d405483c316de11d41838abe819b15241178557153211542cb84ff02da1e8a063c2d70e7d02ae18d8579020202aa05ac1010af22434055c30707950256288812080af15d417f80b4808f27ec4fe8596807f00fc5e2403d82b6022a01cc30700ad00ce15584ef018e00cc602809514ea00e43a24033803a025452a8a75180a00cc02388348067031c0668095093200f411c854114aa301407c8047015620cc1dc841b0f2a1dac41c83c1006620c2055cc0d106202ac41b40cd812a08e453a8c0509da20ec479802f01f206ac2b88b34818f025452a8c05113e011c4204095812a031c11c854114aa301444d88e713de115416384ed1226189c2308a4900cd025652a80cd11ae028404a8467047215642778a011239033652a80c711ce1ddc11c40c794aa29d447a8c0514aa226c06388151136007454384691201031e1dc803d02b6028423389f50c82192c5f7801c807b295401e80c7019a239c068815b0ed60282068c03d14aa29ec066c03d14aa034411c85410d720d84050890111ae2f6c03340c7807a025652a8a7511e900f601e809514ea237c276803d047203442a08a750d720a3416388f3125a16aa01ec03d047203442a08a55180a031c35c8361051a0b1c5bf8005034e13bc420808b08ce2d1c2d586c709da16d4681884e818f025401e8c0514aa2dfc00281a71065025601e8239012a007420d80f90ae22cc204ac09502b629d440680d70039025601e8a75018e20d40d38c0509da23cc002809503560f4c5c140c7807a29d460280a1082e007407c85b2807b13bc11c80d10ab2150453a8c05113e00f435c83610142223c4968a00807b00f453a8c051006056c3d2403d980a00f400e4087992217dc0668087082a115460f89be810f10540638087003a10840ad8cbc819b03343dc842111e503360338aef192215f405b85f7193a0b1c1d540c58046038c062820a80af0f0c02b40c98736185a04dc09b051d031e48a803081570efc234895b19d61b0c33d8613015603da061c0d70d9d030622e82ea817b1c642b440b7806a249205ac4af0309028e25087288117) (q (ReplayFast.packedGroup 6 0x1d52000c47300021c4a010c08b0076236200dc5470e25002e00585050f42024416f845b034a026c21f815e8017002c3e18c2f000e116c00584fd05be1e02005c0070042031416f845b0c7e002c62d84e10a0201dc00d8233013a04640578075008e299c3c086bf07ba2614003824d1882146a023c50118b60b7c22d87670da609ac3e8400b8042031405a83d705be011c03f8119015e13c422d8223032e1b2438d81d500a2074400540478042031433283d705be116c31f836707121634063804700b20bf41ca4059878e01e411186c90e36023c0258169020a098a023c0070aee0b7c03c809d08b61c3438380470aa201140408059090d031e05a84f0804304b46178021016a199416f845b0f8601dc1b48bd9058a0cd427885770f92136a062c0830f86031416f808306d2046422d83c50e55031604180af178a00440e982231412208438d40b58e220f5c39640a1800e2eda04ec54f054e0114386408180a212b4345407586d604141e3826880df001c2cb4047800e222430d403d835200ae04e802b010200f403a843d0066011c037897d09de260c02f8980810300f403a843d0066011c277898300de25f4040897b12ce0e6c04e801711760b3411e89808103020401e4089859a022204ec03d00ea10f401985e880eb00f4276803d00ea02062228033010101d600388ff007a00ac03a80810066105422188ef014224b400e88e11aba225411380f9077222ac1fd80ff0c9a1a0c4684081808e22fa03ac92d007a01d427789a709ce1d1447a4075808e00f403a84ef13061d14273897e80eb00f438888e100e71dac045406f89da00f2023c03d008e13bc4824047808e225401e851904e222ac34b8b950d32180c03386fb09ce2402023c047017e2412023c8370d6e0204033403d920e00f40048047115600f413888be80db13fc049821708be193c1b640478456241c60986ab172a1ab43018067171a2404272890515de241a01ec907007a03644828907008e086c036403d807a241c0238c130d5a19ec03780f1030e2a544dd84e5137101be0378907008e304c35686030cf6156c015844d00cd01be483806d008d00f64838047007a01b660986ad0cf6062c079403d808e00ac033805f0079011e02388fe807b241c60986b30b6a00ac4688d030079018e22a807515d1018611585ae8087001c04e402b901e33bc4558279117e00ac47f8043008f241c2758aef1209010e36f803309be225441b890116fe069c2c380048057203c13c88bf0056241c0198443088a10f400e88e1011602c4477402b896633bc4558387101e304c356860304f223fc09c88be8047017c09440078056164c299853b0aa6155c2c8800701d6057415582a9018e011c122824703fe010c1018105004606dc27280630b3225e2003c0610aa6096c0038a9280c700742c98591021e0444508836b008d018601585530aae0aac03040438aae03ac2c985530b22011c4e681ff194a020c021832506e20a52030c15b05aa041a015c0610a6614ec0158063038e0aa403040638056018429d80630056090405a84d11525018e15582a9139500ae2aa802b032e01bc60a80610aa6155c12b8a3b0522018c14f88e5084e2a2c19380c50406113a015c3f10aa600ac12b87cf064e01ca015c0cf06e602d417f80cd00c2085437c84c507e2164c2aa85370a66154c2ab85910a72095c3e08a83139a031c17c862917760aa453e80d11422049c385810b0056040c1c581eb008e01b468787750281034606381330b261a946148c97145202e40a6865703ce29aa067c0610df2112a063c5930aaa154c2ab859101d6031a066c061019e03c414f82150df215542a9855708da095c06686550a7e2a2a067c061053e01bc2aa853b02ce2e6413f889903ae0a2c457406f89ca02d2030c061019e01bc164820504410186067806f0592192405a855304a629f42c985370a6a1644004873700c205ec63e8cd680df154c1298555032e28ec3c4806f0b6e0a1453e40cf8a6614ec2a980cf040a080c33840cf84420b2410e40b58aaa154c05a84f0819b164c2aa85570b222f540758046816b02d41f885330aa614e41938315081e17fc6558072818f1e9c02340b5816a031c2a982c90aaa065c27b825b052214cc29d8a25048a0022063c2c9016a031405a85330a76031c1548244818f0b2410c8a62818b154c2aa819704ae273451d8005052206ec14f883a816b02d45378203037210e420a80c50a42033418880c6819b090454940c78e1611840d1808a818b0b242aa8553052213dc1558a3a816b080c16481b70022008c53183f10aae03b40394019884a0062038c07114ed02c606b86f48033119400c40ab88ca0eec2ce40a98456346c03340a78d1e1b1420340a5811607c465f80fb00f50216498808481331aac5ca86ad0c0634245c68c84812f34fc5db80cf197101ee37288a480ef140443d403980720fa2039c073151501d63af80b480e709844fd402f929e00bc429407197d229fa00cc0190c8a19bc4934059818a1c6a02ac05900aa06fa02bc0eb0aae1b6a01cc06717be015c39080390ea2015c0b1807300ee01c403a858b144e025c4f1807b13d5025e6238a2680fb1114019407b9a22306a039c3030ddd015e3a8873100ae00cc221872680af01cc03b80750ea619842d680670ede1cf45d384df0e81) (ReplayFast.packedGroup 6 0x2dc0458023005500de10d801b00c9008e033802197b6010401082c3009100860038bdb0082008c01b827500be0082011c03d004e001c5ed8041004600fc01040498042019c01e8027007f030c059403d97b60004020401b8436012410d803d09fe006c2c5802d011600fc013802b00da07ec0eb811704560ab401a406d803600ac10d803d0b1613fc016803f004e0254045806709d6001c24d81c113fe01b401a8567050a02ac32e8225022e0762036c01b00ee00ac10d803d0b1613fc016803f004e022c03384eb000e126c629806d022e01c402040778b1613fc016808480eb019410d80608037085c10d8c41003500fe01f82a1009100fe01f841d00c9001e003891880df001c48f4065800e1ce2030c0070b6101760038a9e80a3001c633404f800e258a024c0071779011600388fa8083001c46e403d800e232a01bc007116d00d600388a0804f001c4764021800e206a007c0071085002e22b80a080130144045400795de001c2758034800f002c00480071025002e2be800b0012001c10d8c8c80172bbc05b400980ea001c00581f102b60022005c00908b20084013800708a62fe2004cc130d562e5401e808a800f304c356867b009e018460986ad0cf603cc027818701e2001c005800f08ba011434483dd00f211bc327854f008213fc2a38541009e00dc1e1808718261acc2da86ad0cf600240338ac30dc2147437140458016153c0038187001e010427f846f18261ab4301861300560edc00484b30afa019c24d8b9d14fe045c0e0826f011a13c40e881688083002c2a38687000d002e2378c130d5a19ec003804f06a60a54020800b189d0106003804f06a60a54020805d008a08ac0718aad18261abc0048067153601bc0244045800e013c1a982950082038c556800f001a017460986b50bae1aac5ca8a9b011601141388565117901164e288a88083001c0278353052a304c356867b1342002e1638ac300cd002602e800b0012304c11586af008100fe02c8280800f001c237400b809e01ea003c04f182600fc003800b0d5e01ec115804180ce156c053400b98261ab433d800a800f00fc60986ad0cf6001c005c2cd148e14ac0204007808a304c356867b009e003c0788187000e2a540f68a0912bd001e0278c130d5a19ec01f80450c26061c54a84b713f2257c24b898b0b1608ac69f85770016045c003898914ee00aa022c03f18261aac5ca86ad0c06013c02e855b008a01942cd825f1aad01961388968808b0b34020403f807e013c466403f807e23ac60986b30b6a1ab4022806680c30a540c380f2807f0d4c007804f052a01742be806107d6096c01f806480c3013c02e8c130d5e12cc052822b0116019c030806f8bfa00aa030c8cd135200aa02ec4a9009f003c027821b00e9013e027846f18261ab433d80f3030e180c033800f09362b0c16380cb0afa0124609802b18c208ac04c8ccf0aee09fc12d8060809f304c356867b01e6061c3018067001e126c56182c701961acc2be8457009e02dc0108c60809f115c28285b50f99003e033805d18261ab433d8a95030e2b0c16380750c0603c427e8077009e2a5c007867d014201ba03bc05d053e304c356867b152a061c07886ab172a180c03b822b171a00c4366886680ef00ac60986ad0cf62a543558b950966215c13a878b00ee06a4045407780ea017460986ad0cf62a540c380f109fa117c1d886ea80eb304c35985b50a3200d2037c32b038620b202ec13700ba33e42d18c130d5a19ec235812902ae334202ec02b18261ab433d87330e5a168c2e78cbd067a279a02cc58d00b2162c02e84f90022348a02ec0830341016665281a080a710f4019405188ca00aa025c50508ae01ba022c6030cf6126c4e48ac2800f001c04b403b800e1d7201bc0070cd500c600380fe805f001c520402d800e09f2013c0070e2900860038ada8037001c286400b800e1542000c001088600cc00582df09de006c111400b8002110c0198ac70a8e1a442828136800318fc015803b0016009c0168021000100b6005803b18cd0006005803b000200c46334027804e14141eb40278dae116c1998045087e11dc005c681000e0b7c22d800b051e09a42a380270a020c8415d87a0804f00ec22d82df001609a41e380011a0e024c025400b8016001c31f8473005a007c00082df00ba116c270850104d6259405e857b04ae05cc652817700ca15441ee8233072e0c340138255123e1e0c5998b7307ee00ba013c5810d6a175c00e83d10115002e31f8001006e11cc016803b04ae009c2828197168a002c148402785be009c22d814517e500b616f814508b600b41b780c106421e82016c03b0a0a1404016404b801616c2023c00709d100ee003803b09d21a0401dc0011a3e1404282803b08de204a01dcd1f0a0a2a7a018c46f18f100b6000802d001711bc38f4001801600041d681628003000400583ad072e18fc3888031007627b43e7802b032e11cc02387c1052209545698b4b021e0dac591404781160074214847e80770c840054031801600c419089148063001c00583a518b6012c280800108b6308442385968003001c005800100620c8c221825b00ca290422d850501423182018c2df13da006c01884768037014c3ed400188b60b7c000801b04d900060058323082a1c441d783ad072e18fc000825516c2))) (q (q (ReplayFast.packedGroup 5 0x1401180830412008201bc02300b602440418069010a08240358315000a00860eb800b8a8600da002c023000a018c5b4807d00da020401081a708c2002a048c00716fe016e02d8036811f1324022401b803200340d68623078a09b2005c00b003502360058220810f002c2094085801616da041c00b0c91020600587d4800f1cd4003407f80161e4a03ec00b0f1d01ee0058c6080f3002c67c407780161b8a03ac00b0b4501ce0058bf880e3002c0f1406f801631da036c00b07dd01a60058aa2802b002c00a40658016329a031ca75000d0186222800680bb15cc003405b8ade001a02cc443000d014e00588bc80a3002c45d404f801622e2026c00b0531012e005815c8093002c462404780162322022c00b105d010600588c2807b161c00340378472001a01ac00b10b100ce0058162805f002c09b402784a2002e003802f001600cc466802700fa01ca019c023000e009c03e808b006610540648007006a13b448b4035800e009c03e808b001600cc20a8035019213bc4754035800e019c013807d0175009e00384ef000e002c01388df005e233c01a82cd09da23ca01ac00700fa022c013802f119e23e41cd8033000e105418d83210cbd00be0038035005e01f401181c9000e00dc005803500fa022c017803d0ed6217201ec00700fa00d4276802f008e027c38f4037800e00d403e8047005e009c454827310bd00be02c802e806b001c2778007004e002c03e808b003a00d447c88eb0162206201ac007003a01f40458035006e030c0154037800e139c03e808b004e203439d8814806b001c00e800b004e237c03e805b0115009e02980068017002c003402389de001a010cb83170a0fd4509401b8e8a04744a24019800e117422a803302c1005e2738006801f13b4003c007001d003600b800d001f003c030400d886e00cc006825102fd0036006801b08ba006421b8033026d006e006801b003210dc019872c8037214400c8ae9009a10dc0198579001a0f0c557806305ae0c1c09e840f196a084c2d14019801a0184006800f80ba00640ad800e8033001c090400f800e013a005c4430065001e0038037016d001e00580410056003c003801b004e1064033400b8056141400c80670042002c04540198056014403280590096022c0008027003202ca00dc041001e001c033849b002e011416c802a801f006c05b84e1001d006e00d8022801f01bc011858b007a01042818067001e00d40458bed005600fc013403580de12843928d03006a1a6434b822b181d00fe250856301460cb41dd868f1a7a33d4328402380ea00ac28180b70046022c028806500b200b201ec069006e) (ReplayFast.packedGroup 4 0x4c5708745098e0a1c151860d06fa18bc01c886905e602e41f883f9020a2cea009c0010361002603388011585000e00b8013008a01240018035001e295c0204003801e019c020800100a2001c0118047002e012428c8699184a19ec3018a5f0df62a3c1ce827f009e0cac00185050011004e011804680131d14004802d00f50046009882910820054007883b002e0004419883d003200440218067106200fc0154019800220cc2e98785058e0b341cb808f034a20c200ac08b002a005c41e85630cda00aa00ac0010be1004e13b80448023138c022400d95c2244a000c0050032006c13683c5078e152c147801300460004007800d0b161dc400a8011003e00a4283861f00ad0056002801900360a3c136804b001a0054072400d800e008c00b801d00b2006c54d800d0a8e00642a7805d0fa61f3c01d802b072e01dc01080870f0a256c141846900a5008645488b108d2256a00ec023002e022c015808700ee11943a24005807a001200dc00d00460c5c019808301e9004e02e8006801700bc03a803100e5001e0138005806601840038063021200dc002807f009a00740e6804b0fae04f4005826e800b0014011805b0a15001601b805b00c60014010801b035a009400980ed0fae0072010c00500660e3c1c1849508b2012a002c09100b6)) (q (ReplayFast.packedGroup 2 0x12cc13b800b10b6022400b80708003000403c800580460014032807700ce0004475803111b60b34056802a800b000c13c802300ce02fc28c86990c06355c0e0800500be023440189a500f5001600480670936000c28c86990c0613cc1588d5700461a6c2f580550be6310c0c6818904e2076c00280170a16) (ReplayFast.packedGroup 1 0x8023002100060008003001e001c0118017122e244c0068283015222ba000c023000a01bc0018001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25579 : (runProg 6 (evenMask 217) (s25579,get4 s25579 0) p25579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h55 h63 h64 h76 h79 h80 h84 h88 h90 h100 h109 h116 h117 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u88 (R u80 (R u71 Z368 71) 80) 88)
  have u16 := (R u80 Z758 80)
  have u24 := (R u88 Z1182 88)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s25579 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4931,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 (R u71 Z1158 71) 88),Z6144,(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,Z2222,Z3501⟩,⟨⟨Z247,Z5274,Z247,Z247⟩,⟨Z1554,(R Z6538 u28 28),Z1554,Z1554⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3782⟩,⟨⟨Z535,(R (R (R Z5392 u26 26) u90 90) u109 109),Z535,Z535⟩,⟨Z1817,Z7040,Z1817,Z1817⟩,(R u126 Z2815 126),(R Z4130 u84 84)⟩,⟨⟨(R u65 Z854 65),(R (R Z5628 u109 109) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2007 71),(R Z7763 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4598⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4959,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R (R Z1233 u72 72) u84 84) 88),(R Z6232 u55 55),(R u88 (R (R Z1233 u72 72) u84 84) 88),(R u88 (R (R Z1233 u72 72) u84 84) 88)⟩,Z2252,Z3632⟩,⟨⟨(R u7 Z306 7),(R (R Z5325 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1606,Z6602,Z1606,Z1606⟩,(R u57 Z2518 57),Z3833⟩,⟨⟨Z620,(R (R (R Z5412 u26 26) u90 90) u117 117),Z620,Z620⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z7205 u28 28),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u116 (R u88 Z2911 88) 116),(R (R Z4263 u26 26) u90 90)⟩,⟨⟨Z917,Z5781,Z917,Z917⟩,(R Z2053 u36 36),Z3317,(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5085 u26 26) u84 84) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1375,Z6374,Z1375,Z1375⟩,Z2280,Z3707⟩,⟨⟨(R u65 Z415 65),(R (R Z5345 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1701 65),Z6692,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2605,Z3881⟩,⟨⟨(R u80 Z682 80),Z5438,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1924,(R Z7491 u28 28),Z1924,Z1924⟩,(R u121 Z2956 121),(R (R Z4295 u26 26) u90 90)⟩,⟨⟨Z1023,Z5964,Z1023,Z1023⟩,(R u57 Z2102 57),Z3355,(R (R (R Z4797 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5200 u26 26) u90 90) u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u30 Z1450 30),Z6434,(R u30 Z1450 30),(R u30 Z1450 30)⟩,Z2401,Z3738⟩,⟨⟨(R Z464 u26 26),(R (R (R Z5374 u26 26) u90 90) u109 109),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u100 Z1750 100),(R Z6845 u28 28),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u116 (R u100 Z2695 100) 116),(R Z4010 u76 76)⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),Z5542,(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨Z1965,Z7615,Z1965,Z1965⟩,(R u57 Z3022 57),Z4342⟩,⟨⟨(R u30 Z1084 30),Z6052,(R u30 Z1084 30),(R u30 Z1084 30)⟩,Z2175,Z3413,(R Z4866 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4941 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1167 71),(R Z6168 u55 55),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2236,Z3519⟩,⟨⟨Z269,Z5298,Z269,Z269⟩,⟨Z1564,(R Z6550 u28 28),Z1564,Z1564⟩,(R u80 Z2484 80),Z3789⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z5397 u26 26) u90 90),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u100 Z1848 100),Z7088,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2857,(R Z4162 u84 84)⟩,⟨⟨Z868,(R Z5734 u117 117),Z868,Z868⟩,⟨(R u71 Z2016 71),Z7824,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z3120 u128 128),Z4674⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1251 57),(R Z6254 u28 28),(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2261,Z3644⟩,⟨⟨(R u71 Z326 71),(R (R Z5331 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z6628 u55 55),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,(R u121 Z2541 121),Z3854⟩,⟨⟨Z631,Z5422,Z631,Z631⟩,⟨(R u100 Z1866 100),(R Z7248 u28 28),(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u116 (R u88 Z2923 88) 116),(R (R Z4276 u26 26) u90 90)⟩,⟨⟨Z932,(R Z5794 u109 109),Z932,Z932⟩,(R u100 Z2061 100),Z3323,(R (R (R Z4784 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5102 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1391,Z6392,Z1391,Z1391⟩,Z2310,Z3713⟩,⟨⟨(R u65 Z424 65),(R (R Z5349 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1718,Z6735,Z1718,Z1718⟩,(R (R Z2635 u52 52) u55 55),Z3885⟩,⟨⟨(R u80 Z693 80),(R Z5473 u109 109),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1937,Z7554,Z1937,Z1937⟩,(R u121 Z2960 121),(R (R (R Z4300 u26 26) u90 90) u117 117)⟩,⟨⟨Z1047,Z5980,Z1047,Z1047⟩,(R u121 Z2123 121),Z3373,(R (R Z4822 u76 76) u117 117)⟩⟩,⟨⟨⟨Z158,(R (R (R Z5204 u26 26) u90 90) u117 117),Z158,Z158⟩,⟨(R Z1495 u94 94),(R Z6448 u55 55),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u63 Z2413 63),Z3754⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5378 u26 26) u90 90) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1755,Z6893,Z1755,Z1755⟩,(R u116 Z2703 116),(R Z4026 u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z5604 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1972,(R (R Z7740 u28 28) u55 55),Z1972,Z1972⟩,(R u57 Z3032 57),Z4358⟩,⟨⟨(R u88 Z1106 88),Z6076,(R u88 Z1106 88),(R u88 Z1106 88)⟩,Z2185,Z3425,(R (R Z4872 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4945 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1174 71),(R Z6194 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2240,Z3575⟩,⟨⟨Z292,(R (R Z5317 u26 26) u90 90),Z292,Z292⟩,⟨Z1580,(R Z6560 u28 28),Z1580,Z1580⟩,(R u80 Z2495 80),Z3806⟩,⟨⟨Z561,(R (R Z5401 u26 26) u90 90),Z561,Z561⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z7097 u28 28),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R (R Z2875 u117 117) u127 127),(R (R Z4189 u26 26) u90 90)⟩,⟨⟨Z897,Z5756,Z897,Z897⟩,(R u71 Z2022 71),(R u126 Z3204 126),(R (R (R Z4735 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1279 121),Z6272,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2267 u36 36),Z3651⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R (R Z5335 u26 26) u90 90),(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨(R u1 Z1666 1),(R Z6652 u55 55),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2556 u117 117),Z3861⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z5428,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1888,(R Z7253 u28 28),Z1888,Z1888⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z4283 u26 26) u90 90) u109 109)⟩,⟨⟨Z954,Z5809,Z954,Z954⟩,Z2070,Z3328,(R (R (R Z4789 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z87,(R (R Z5157 u84 84) u109 109),Z87,Z87⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6412 u28 28),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R (R Z2320 u46 46) u61 61),Z3722⟩,⟨⟨Z440,(R (R (R Z5365 u26 26) u90 90) u109 109),Z440,Z440⟩,⟨(R Z1734 u36 36),Z6761,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R u116 Z2646 116),Z3915⟩,⟨⟨(R u7 Z719 7),Z5488,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1952,(R Z7588 u28 28),Z1952,Z1952⟩,(R u121 Z2964 121),(R (R Z4307 u26 26) u90 90)⟩,⟨⟨Z1060,Z5996,Z1060,Z1060⟩,Z2140,Z3380,(R Z4836 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5237,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6464,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R (R Z2449 u79 79) u109 109),Z3760⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5383 u26 26) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1765,Z6956,Z1765,Z1765⟩,(R u116 (R Z2714 u84 84) 116),(R Z4038 u76 76)⟩,⟨⟨(R u1 Z828 1),Z5614,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1976,(R Z7750 u28 28),Z1976,Z1976⟩,(R u121 Z3047 121),(R Z4408 u117 117)⟩,⟨⟨(R u88 Z1114 88),Z6092,(R u88 Z1114 88),(R u88 Z1114 88)⟩,Z2189,Z3441,(R Z4883 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4949 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1217 88),Z6212,(R u88 Z1217 88),(R u88 Z1217 88)⟩,Z2245,Z3611⟩,⟨⟨(R Z296 u72 72),(R (R Z5321 u26 26) u90 90),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1602 u79 79) u127 127),Z6580,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,(R u57 Z2509 57),Z3827⟩,⟨⟨Z606,(R (R Z5406 u26 26) u90 90),Z606,Z606⟩,⟨(R u100 Z1857 100),(R Z7133 u28 28),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R (R (R (R (R Z2900 u24 24) u52 52) u54 54) u55 55) u64 64),(R (R Z4254 u26 26) u90 90)⟩,⟨⟨(R Z913 u84 84),Z5768,(R Z913 u84 84),(R Z913 u84 84)⟩,Z2038,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1363 u28 28),(R Z6292 u55 55),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u100 Z2273 100),Z3689⟩,⟨⟨Z387,(R (R Z5341 u26 26) u90 90),Z387,Z387⟩,⟨(R u65 Z1694 65),(R Z6672 u55 55),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2585 u54 54) u58 58),Z3866⟩,⟨⟨(R u30 Z660 30),Z5434,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R Z1920 u117 117),Z7287,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z2952 121),(R (R Z4288 u26 26) u90 90)⟩,⟨⟨(R Z968 u84 84),(R (R Z5828 u109 109) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,(R u57 Z2086 57),Z3341,(R (R (R Z4793 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5195 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6424,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u126 Z2390 126),Z3732⟩,⟨⟨Z455,(R (R (R Z5369 u26 26) u90 90) u117 117),Z455,Z455⟩,⟨(R u100 Z1741 100),(R Z6840 u28 28),(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2658,(R (R (R Z3987 u26 26) u76 76) u90 90)⟩,⟨⟨(R u7 Z725 7),(R Z5513 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1959,(R Z7592 u28 28),Z1959,Z1959⟩,Z3018,Z4330⟩,⟨⟨(R Z1075 u117 117),Z6020,(R Z1075 u117 117),(R Z1075 u117 117)⟩,(R Z2160 u58 58),Z3386,(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5266,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6484,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R (R (R Z2453 u79 79) u109 109) u127 127),Z3775⟩,⟨⟨Z503,(R (R Z5387 u26 26) u90 90),Z503,Z503⟩,⟨(R Z1790 u36 36),(R Z6996 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4060 u26 26) u90 90)⟩,⟨⟨(R u65 Z847 65),Z5623,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1986 7),(R Z7755 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3060 121),Z4546⟩,⟨⟨Z1129,Z6124,Z1129,Z1129⟩,Z2207,Z3447,(R (R (R Z4905 u26 26) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4937 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 (R u71 Z1161 71) 88),Z6148,(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,Z2224,Z3505⟩,⟨⟨Z259,Z5278,Z259,Z259⟩,⟨(R u63 Z1557 63),(R Z6542 u28 28),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3784⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u100 Z1845 100),(R Z7043 u28 28),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u126 Z2816 126),(R Z4150 u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5629 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2010 71),(R (R Z7765 u28 28) u55 55),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4602⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4960,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R (R Z1234 u72 72) u84 84) 88),Z6240,(R u88 (R (R Z1234 u72 72) u84 84) 88),(R u88 (R (R Z1234 u72 72) u84 84) 88)⟩,Z2254,Z3633⟩,⟨⟨(R u7 Z315 7),(R (R Z5327 u26 26) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z6604,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,(R u57 Z2521 57),Z3835⟩,⟨⟨Z621,(R (R (R Z5413 u26 26) u90 90) u117 117),Z621,Z621⟩,⟨(R u100 Z1862 100),Z7212,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u88 Z2914 88),(R (R Z4271 u26 26) u90 90)⟩,⟨⟨Z921,(R Z5790 u109 109),Z921,Z921⟩,(R Z2055 u36 36),Z3318,(R Z4775 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1388,Z6376,Z1388,Z1388⟩,(R u100 Z2282 100),Z3708⟩,⟨⟨(R u65 Z418 65),(R (R Z5346 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1703 65),(R Z6700 u55 55),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2611,Z3882⟩,⟨⟨Z683,(R Z5439 u117 117),Z683,Z683⟩,⟨Z1925,(R Z7527 u28 28),Z1925,Z1925⟩,(R u121 Z2957 121),(R (R (R Z4297 u26 26) u90 90) u117 117)⟩,⟨⟨Z1032,Z5966,Z1032,Z1032⟩,(R u121 Z2112 121),Z3357,(R Z4816 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5201 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u30 Z1453 30),Z6436,(R u30 Z1453 30),(R u30 Z1453 30)⟩,Z2402,Z3739⟩,⟨⟨Z473,(R (R Z5375 u26 26) u90 90),Z473,Z473⟩,⟨(R u100 Z1752 100),Z6866,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u116 Z2697 116),(R Z4014 u76 76)⟩,⟨⟨(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80),(R Z5551 u109 109),(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80)⟩,⟨Z1968,Z7627,Z1968,Z1968⟩,(R u63 (R u57 Z3029 57) 63),Z4346⟩,⟨⟨(R u30 Z1093 30),Z6056,(R u30 Z1093 30),(R u30 Z1093 30)⟩,Z2177,Z3415,(R (R Z4868 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4942 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1169 71),Z6172,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2237,Z3522⟩,⟨⟨Z270,(R (R Z5313 u26 26) u90 90),Z270,Z270⟩,⟨(R u63 Z1566 63),(R Z6554 u28 28),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u80 Z2487 80),Z3801⟩,⟨⟨Z548,(R (R Z5398 u26 26) u90 90),Z548,Z548⟩,⟨(R u100 Z1849 100),Z7089,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R (R Z2872 u117 117) u127 127),(R Z4166 u84 84)⟩,⟨⟨Z877,(R Z5743 u117 117),Z877,Z877⟩,⟨(R u71 Z2018 71),(R Z7850 u55 55),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z3157 121) 126),Z4698⟩⟩,⟨⟨⟨Z35,(R (R (R Z5073 u26 26) u84 84) u90 90),Z35,Z35⟩,⟨(R u121 Z1274 121),(R Z6256 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2263 u36 36),Z3645⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5332 u26 26) u90 90) u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z6632,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,(R u121 Z2542 121),Z3858⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z5423 u109 109),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1871,(R Z7249 u28 28),Z1871,Z1871⟩,(R u57 Z2939 57),(R (R Z4278 u26 26) u90 90)⟩,⟨⟨Z938,Z5796,Z938,Z938⟩,Z2064,Z3325,(R (R (R Z4785 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5107 u84 84) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1392,(R Z6400 u55 55),Z1392,Z1392⟩,(R (R Z2316 u46 46) u61 61),Z3716⟩,⟨⟨(R u65 Z427 65),(R (R Z5350 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1720,(R Z6738 u28 28),Z1720,Z1720⟩,(R u116 Z2642 116),Z3886⟩,⟨⟨Z696,Z5474,Z696,Z696⟩,⟨(R (R Z1948 u46 46) u54 54),Z7561,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2961 121),(R (R Z4303 u26 26) u90 90)⟩,⟨⟨Z1049,Z5984,Z1049,Z1049⟩,(R u121 Z2125 121),Z3375,(R Z4828 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5205 u26 26) u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1496 u94 94),(R Z6454 u28 28),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u63 Z2417 63),Z3756⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5379 u26 26) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1756,(R Z6900 u55 55),Z1756,Z1756⟩,(R u116 (R u100 Z2704 100) 116),(R Z4030 u76 76)⟩,⟨⟨(R u1 Z823 1),Z5606,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1973,(R Z7742 u28 28),Z1973,Z1973⟩,(R u57 Z3033 57),Z4362⟩,⟨⟨Z1108,Z6080,Z1108,Z1108⟩,Z2186,Z3427,(R Z4873 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4946 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1175 71),(R Z6196 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2241,Z3579⟩,⟨⟨Z293,(R (R Z5318 u26 26) u90 90),Z293,Z293⟩,⟨Z1584,(R (R Z6566 u28 28) u55 55),Z1584,Z1584⟩,(R u80 Z2498 80),Z3808⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z5403 u26 26) u90 90),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u100 Z1853 100),Z7103,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4190 u26 26) u90 90)⟩,⟨⟨Z909,(R Z5757 u117 117),Z909,Z909⟩,(R u71 Z2023 71),(R u126 Z3205 126),(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1280 121),Z6276,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2269,Z3663⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u1 Z1672 1),Z6656,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2560,Z3862⟩,⟨⟨Z652,Z5429,Z652,Z652⟩,⟨Z1893,(R Z7254 u28 28),Z1893,Z1893⟩,(R u121 Z2949 121),(R (R (R Z4284 u26 26) u90 90) u109 109)⟩,⟨⟨Z958,(R Z5817 u109 109),Z958,Z958⟩,(R u100 Z2073 100),Z3333,(R (R (R Z4790 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z88,(R Z5163 u84 84),Z88,Z88⟩,⟨(R (R Z1442 u84 84) u90 90),Z6416,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R Z2321 u61 61),Z3725⟩,⟨⟨Z444,(R (R Z5366 u26 26) u90 90),Z444,Z444⟩,⟨(R Z1735 u36 36),Z6803,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u116 Z2647 116),(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u7 Z720 7),Z5489,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1953,(R Z7589 u28 28),Z1953,Z1953⟩,(R u126 (R u121 Z2992 121) 126),Z4313⟩,⟨⟨(R Z1072 u117 117),Z6004,(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2151,Z3382,(R Z4859 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5239 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z6468,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R (R (R Z2450 u79 79) u109 109) u127 127),Z3761⟩,⟨⟨Z497,(R (R Z5384 u26 26) u90 90),Z497,Z497⟩,⟨(R Z1787 u36 36),(R Z6961 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z4042 u76 76)⟩,⟨⟨(R u65 Z840 65),Z5615,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,(R Z7751 u28 28),Z1977,Z1977⟩,(R u121 Z3048 121),Z4514⟩,⟨⟨(R u88 Z1118 88),(R Z6100 u55 55),(R u88 Z1118 88),(R u88 Z1118 88)⟩,Z2194,Z3443,(R Z4886 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4950 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1223 88),Z6216,(R u88 Z1223 88),(R u88 Z1223 88)⟩,Z2246,Z3613⟩,⟨⟨(R Z297 u72 72),(R (R Z5322 u26 26) u90 90),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1603 u79 79) u127 127),Z6584,(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,(R u57 Z2512 57),Z3828⟩,⟨⟨Z609,(R (R (R Z5408 u26 26) u90 90) u117 117),Z609,Z609⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z7134 u28 28),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R (R (R (R Z2902 u24 24) u54 54) u55 55) u64 64),(R (R Z4258 u26 26) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5769,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2044,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R (R Z4768 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1364 u28 28),(R Z6362 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2274,Z3690⟩,⟨⟨(R u1 Z389 1),(R (R Z5342 u26 26) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1695 65),Z6676,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3868⟩,⟨⟨(R u30 Z669 30),(R Z5435 u109 109),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z7289 u55 55),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u121 Z2953 121),(R (R Z4290 u26 26) u90 90)⟩,⟨⟨Z973,(R (R Z5832 u109 109) u117 117),Z973,Z973⟩,(R u57 Z2089 57),Z3351,(R (R (R Z4794 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5197 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6426,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u126 Z2391 126),Z3733⟩,⟨⟨Z458,(R (R Z5370 u26 26) u90 90),Z458,Z458⟩,⟨Z1743,(R Z6841 u28 28),Z1743,Z1743⟩,Z2665,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩,⟨⟨(R u80 Z800 80),Z5516,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1960,(R Z7593 u28 28),Z1960,Z1960⟩,(R u63 (R u57 Z3019 57) 63),Z4334⟩,⟨⟨Z1076,(R Z6028 u55 55),Z1076,Z1076⟩,(R (R Z2161 u46 46) u58 58),Z3388,(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5268,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z6492 u55 55),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2454,Z3776⟩,⟨⟨Z514,(R (R Z5388 u26 26) u90 90),Z514,Z514⟩,⟨Z1791,(R Z6997 u28 28),Z1791,Z1791⟩,(R u126 Z2809 126),Z4078⟩,⟨⟨(R u65 Z849 65),(R Z5625 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1990 7),(R (R Z7758 u28 28) u55 55),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3069 u127 127),Z4554⟩,⟨⟨(R u7 Z1141 7),(R Z6130 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2212,Z3449,(R (R Z4921 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4938 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 (R u71 Z1163 71) 88),Z6152,(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,Z2226,Z3510⟩,⟨⟨Z267,Z5283,Z267,Z267⟩,⟨(R u63 Z1560 63),(R Z6546 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3786⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R (R Z5394 u26 26) u90 90) u109 109),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u100 Z1846 100),Z7054,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u126 Z2818 126),(R Z4151 u84 84)⟩,⟨⟨Z859,(R Z5648 u117 117),Z859,Z859⟩,⟨(R u71 Z2012 71),(R (R Z7767 u28 28) u55 55),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4614⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5007,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,Z6244,Z1235,Z1235⟩,Z2255,Z3641⟩,⟨⟨(R u7 Z317 7),(R (R Z5329 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u88 Z1637 88),Z6620,(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u57 Z2522 57),Z3837⟩,⟨⟨Z623,(R (R Z5415 u26 26) u90 90),Z623,Z623⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z7217 u28 28),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u116 (R u88 Z2917 88) 116),(R (R Z4274 u26 26) u90 90)⟩,⟨⟨Z924,(R Z5791 u109 109),Z924,Z924⟩,(R u100 Z2057 100),Z3319,(R Z4777 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5088 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1389,Z6380,Z1389,Z1389⟩,(R u100 Z2285 100),Z3710⟩,⟨⟨(R u65 Z421 65),(R (R Z5347 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1704 65),(R Z6706 u55 55),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2613,Z3883⟩,⟨⟨(R u80 Z689 80),Z5440,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1928,(R Z7528 u28 28),Z1928,Z1928⟩,(R u121 Z2958 121),(R (R (R Z4298 u26 26) u90 90) u117 117)⟩,⟨⟨Z1044,Z5968,Z1044,Z1044⟩,(R u121 Z2117 121),Z3359,(R Z4817 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z5202 u26 26) u90 90),Z141,Z141⟩,⟨Z1461,Z6438,Z1461,Z1461⟩,(R u63 Z2404 63),Z3752⟩,⟨⟨Z484,(R (R Z5376 u26 26) u90 90),Z484,Z484⟩,⟨(R u100 Z1753 100),Z6878,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u116 (R u100 Z2698 100) 116),(R (R Z4018 u76 76) u109 109)⟩,⟨⟨Z811,(R Z5582 u117 117),Z811,Z811⟩,⟨Z1969,(R Z7734 u28 28),Z1969,Z1969⟩,(R u63 (R u57 Z3030 57) 63),Z4350⟩,⟨⟨(R u88 Z1103 88),(R Z6062 u28 28),(R u88 Z1103 88),(R u88 Z1103 88)⟩,Z2180,Z3422,(R Z4869 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4943 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1171 71),Z6184,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2238,Z3524⟩,⟨⟨Z290,(R (R Z5314 u26 26) u90 90),Z290,Z290⟩,⟨(R u63 Z1568 63),(R Z6556 u28 28),(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R u80 Z2489 80),Z3803⟩,⟨⟨Z550,(R (R (R Z5399 u26 26) u90 90) u117 117),Z550,Z550⟩,⟨(R u116 (R u100 Z1850 100) 116),Z7090,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R (R Z2873 u117 117) u127 127),(R Z4170 u84 84)⟩,⟨⟨Z880,(R Z5753 u109 109),Z880,Z880⟩,(R u71 Z2019 71),(R u126 Z3197 126),(R Z4714 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1276 121),Z6260,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2264 u36 36),Z3647⟩,⟨⟨(R u71 Z329 71),(R (R Z5333 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1659,Z6636,Z1659,Z1659⟩,(R u121 Z2547 121),Z3859⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z5426,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨Z1879,(R Z7250 u28 28),Z1879,Z1879⟩,(R u57 Z2940 57),(R (R Z4279 u26 26) u90 90)⟩,⟨⟨Z940,Z5799,Z940,Z940⟩,(R u100 Z2067 100),Z3326,(R (R (R Z4786 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5119 u84 84) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1393,Z6404,Z1393,Z1393⟩,(R (R Z2318 u46 46) u61 61),Z3718⟩,⟨⟨(R u65 Z428 65),(R (R Z5363 u26 26) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1729,Z6751,Z1729,Z1729⟩,(R u116 Z2643 116),(R Z3903 u84 84)⟩,⟨⟨(R Z703 u94 94),Z5476,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7563 u55 55),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2962 121),(R (R Z4304 u26 26) u90 90)⟩,⟨⟨Z1051,(R Z5990 u28 28),Z1051,Z1051⟩,(R Z2131 u109 109),Z3376,(R Z4829 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5206 u26 26) u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1497 u94 94),(R Z6456 u28 28),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2423,Z3758⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5380 u26 26) u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1757,(R Z6907 u28 28),Z1757,Z1757⟩,(R u116 (R u100 Z2706 100) 116),(R (R Z4034 u76 76) u117 117)⟩,⟨⟨(R u1 Z825 1),Z5608,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1974,(R Z7743 u28 28),Z1974,Z1974⟩,(R u57 Z3034 57),Z4380⟩,⟨⟨Z1109,Z6082,Z1109,Z1109⟩,Z2187,Z3430,(R Z4874 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4947 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1210 88),Z6200,(R u88 Z1210 88),(R u88 Z1210 88)⟩,Z2242,Z3603⟩,⟨⟨(R Z294 u72 72),(R (R (R Z5319 u26 26) u90 90) u109 109),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1590,(R (R Z6568 u28 28) u55 55),Z1590,Z1590⟩,(R Z2501 u128 128),Z3823⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R (R Z5404 u26 26) u90 90) u117 117),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z7106 u55 55),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,Z2878,(R (R Z4191 u26 26) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5758,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2024,(R u126 Z3207 126),(R Z4742 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5079 u26 26) u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1341,Z6280,Z1341,Z1341⟩,(R u100 Z2270 100),Z3675⟩,⟨⟨(R u7 Z338 7),(R (R Z5337 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1689 65),Z6664,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3863⟩,⟨⟨Z657,Z5432,Z657,Z657⟩,⟨Z1898,(R (R Z7256 u28 28) u55 55),Z1898,Z1898⟩,(R u121 Z2950 121),(R (R Z4286 u26 26) u90 90)⟩,⟨⟨(R Z964 u84 84),(R Z5820 u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,(R Z2080 u72 72),Z3335,(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5193 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6418,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u126 Z2386 126),Z3727⟩,⟨⟨Z447,(R (R Z5367 u26 26) u90 90),Z447,Z447⟩,⟨(R Z1736 u36 36),(R Z6808 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2651,(R (R (R Z3985 u26 26) u76 76) u90 90)⟩,⟨⟨(R u7 Z722 7),Z5501,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1954,(R Z7590 u28 28),Z1954,Z1954⟩,(R u126 (R u121 Z2996 121) 126),Z4316⟩,⟨⟨(R Z1073 u117 117),Z6008,(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R (R Z2157 u46 46) u58 58),Z3384,(R (R Z4860 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5260 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z6472,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R (R (R Z2451 u79 79) u109 109) u127 127),Z3762⟩,⟨⟨Z499,(R (R Z5385 u26 26) u90 90),Z499,Z499⟩,⟨(R Z1788 u36 36),(R Z6993 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R Z4058 u26 26) u90 90)⟩,⟨⟨(R u65 Z843 65),Z5619,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1981 7),(R (R Z7753 u28 28) u55 55),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3058 121),Z4518⟩,⟨⟨Z1121,Z6108,Z1121,Z1121⟩,Z2196,Z3445,(R Z4887 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4956,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),Z6224,(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,Z2248,Z3616⟩,⟨⟨Z298,(R (R (R Z5323 u26 26) u90 90) u117 117),Z298,Z298⟩,⟨(R (R Z1604 u79 79) u127 127),Z6592,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,(R u57 Z2515 57),Z3829⟩,⟨⟨Z615,(R (R Z5409 u26 26) u90 90),Z615,Z615⟩,⟨(R u100 Z1859 100),Z7167,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R Z4260 u26 26) u90 90)⟩,⟨⟨(R Z915 u90 90),Z5771,(R Z915 u90 90),(R Z915 u90 90)⟩,Z2050,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4769 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1372,(R Z6364 u28 28),Z1372,Z1372⟩,(R u100 Z2276 100),Z3691⟩,⟨⟨(R u1 Z392 1),(R (R Z5343 u26 26) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1698 65),Z6680,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 Z2590 116),Z3875⟩,⟨⟨(R u80 Z679 80),Z5436,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z7322 u28 28),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R u121 Z2954 121),(R (R Z4291 u26 26) u90 90)⟩,⟨⟨(R (R (R Z992 u24 24) u28 28) u52 52),Z5956,(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,(R u57 Z2091 57),Z3352,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5198 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1447,Z6428,Z1447,Z1447⟩,(R u126 Z2393 126),Z3735⟩,⟨⟨(R Z461 u26 26),(R (R Z5371 u26 26) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1744,(R Z6843 u28 28),Z1744,Z1744⟩,(R u116 Z2693 116),(R Z3990 u76 76)⟩,⟨⟨(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80),Z5519,(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80)⟩,⟨Z1962,(R Z7594 u28 28),Z1962,Z1962⟩,(R u57 Z3020 57),(R Z4338 u109 109)⟩,⟨⟨(R u30 Z1081 30),Z6040,(R u30 Z1081 30),(R u30 Z1081 30)⟩,Z2166,Z3390,(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5270,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u30 (R Z1521 u26 26) 30),(R Z6534 u28 28),(R u30 (R Z1521 u26 26) 30),(R u30 (R Z1521 u26 26) 30)⟩,Z2459,Z3778⟩,⟨⟨Z515,(R (R (R Z5390 u26 26) u90 90) u109 109),Z515,Z515⟩,⟨(R u100 Z1797 100),Z7023,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u126 Z2812 126),Z4086⟩,⟨⟨(R u65 Z851 65),(R Z5626 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1992 7),(R Z7759 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3071,Z4570⟩,⟨⟨(R u7 Z1143 7),(R Z6132 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2219,Z3489,Z4926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4939 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u88 (R u71 Z1165 71) 88),Z6154,(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,Z2233,Z3515⟩,⟨⟨Z268,Z5296,Z268,Z268⟩,⟨(R u63 Z1562 63),(R Z6548 u28 28),(R u63 Z1562 63),(R u63 Z1562 63)⟩,Z2481,Z3787⟩,⟨⟨(R Z543 u76 76),(R (R (R Z5395 u26 26) u90 90) u109 109),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z7087,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R Z2821 u117 117),(R Z4154 u84 84)⟩,⟨⟨Z864,(R Z5717 u109 109),Z864,Z864⟩,⟨(R u71 Z2013 71),Z7808,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u116 Z3117 116),Z4654⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5014,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1248 57),Z6248,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2258,Z3642⟩,⟨⟨(R u71 Z325 71),(R (R Z5330 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u80 Z1638 80),(R Z6626 u55 55),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u121 Z2535 121),Z3839⟩,⟨⟨Z625,Z5420,Z625,Z625⟩,⟨(R u116 (R u100 Z1864 100) 116),Z7224,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u88 Z2920 88),(R (R Z4275 u26 26) u90 90)⟩,⟨⟨Z926,(R Z5793 u109 109),Z926,Z926⟩,Z2059,Z3322,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5089 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1390,Z6382,Z1390,Z1390⟩,(R Z2291 u76 76),Z3712⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1712,(R Z6708 u55 55),Z1712,Z1712⟩,(R (R Z2634 u52 52) u55 55),Z3884⟩,⟨⟨(R u80 Z691 80),Z5441,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1931,Z7543,Z1931,Z1931⟩,(R u121 Z2959 121),(R (R (R Z4299 u26 26) u90 90) u117 117)⟩,⟨⟨Z1046,Z5976,Z1046,Z1046⟩,(R u121 Z2119 121),Z3372,(R (R Z4818 u76 76) u109 109)⟩⟩,⟨⟨⟨Z155,(R (R Z5203 u26 26) u90 90),Z155,Z155⟩,⟨Z1487,Z6440,Z1487,Z1487⟩,(R u63 Z2407 63),Z3753⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5377 u26 26) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u100 Z1754 100),(R Z6891 u28 28),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u116 (R u100 Z2700 100) 116),(R (R Z4020 u76 76) u109 109)⟩,⟨⟨(R u1 Z814 1),(R Z5600 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1971,(R Z7737 u28 28),Z1971,Z1971⟩,(R u63 (R u57 Z3031 57) 63),(R Z4356 u117 117)⟩,⟨⟨(R u88 Z1105 88),Z6068,(R u88 Z1105 88),(R u88 Z1105 88)⟩,Z2183,Z3424,(R Z4871 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4944 u26 26) u90 90) u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1172 71),Z6188,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2239,Z3572⟩,⟨⟨Z291,(R (R Z5316 u26 26) u90 90),Z291,Z291⟩,⟨Z1574,(R Z6558 u28 28),Z1574,Z1574⟩,(R u80 Z2493 80),Z3805⟩,⟨⟨Z555,(R (R Z5400 u26 26) u90 90),Z555,Z555⟩,⟨(R u100 Z1851 100),Z7092,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R Z2874 u117 117),(R Z4178 u84 84)⟩,⟨⟨Z887,Z5754,Z887,Z887⟩,(R u71 Z2021 71),(R u126 Z3198 126),(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1277 121),Z6268,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2266 u36 36),Z3649⟩,⟨⟨(R u71 Z332 71),(R (R Z5334 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u1 Z1663 1),Z6644,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2548 121),Z3860⟩,⟨⟨(R Z650 u109 109),(R Z5427 u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1885,(R Z7252 u28 28),Z1885,Z1885⟩,(R u57 Z2945 57),(R (R (R Z4282 u26 26) u90 90) u109 109)⟩,⟨⟨Z943,Z5800,Z943,Z943⟩,(R u100 Z2068 100),Z3327,(R (R (R Z4788 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5142 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1427,(R Z6410 u28 28),Z1427,Z1427⟩,(R (R Z2319 u46 46) u61 61),Z3719⟩,⟨⟨(R u65 Z431 65),(R (R Z5364 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1732,(R Z6754 u28 28),Z1732,Z1732⟩,(R u116 Z2645 116),(R (R Z3911 u26 26) u90 90)⟩,⟨⟨(R u7 Z716 7),Z5479,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1951,(R Z7568 u28 28),Z1951,Z1951⟩,(R u121 Z2963 121),(R (R Z4306 u26 26) u90 90)⟩,⟨⟨Z1054,(R Z5992 u28 28),Z1054,Z1054⟩,Z2136,Z3378,(R (R Z4834 u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z5212,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R Z1498 u94 94),Z6460,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2432,Z3759⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5382 u26 26) u90 90) u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1763,Z6951,Z1763,Z1763⟩,(R u116 (R u100 Z2709 100) 116),(R (R Z4036 u76 76) u117 117)⟩,⟨⟨(R u1 Z827 1),(R Z5613 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1975,(R Z7749 u28 28),Z1975,Z1975⟩,(R u121 Z3046 121),(R Z4392 u109 109)⟩,⟨⟨Z1112,Z6084,Z1112,Z1112⟩,Z2188,Z3437,(R (R Z4876 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1212 88),Z6208,(R u88 Z1212 88),(R u88 Z1212 88)⟩,Z2243,Z3610⟩,⟨⟨(R Z295 u72 72),(R (R Z5320 u26 26) u90 90),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1600 u79 79),Z6576,(R Z1600 u79 79),(R Z1600 u79 79)⟩,Z2507,Z3826⟩,⟨⟨Z599,(R (R Z5405 u26 26) u90 90),Z599,Z599⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z7132 u28 28),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R Z4192 u26 26) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5759,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2030,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z4743 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1358,Z6284,Z1358,Z1358⟩,Z2271,Z3677⟩,⟨⟨(R u7 Z341 7),(R (R Z5338 u26 26) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1692 65),(R Z6670 u55 55),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3864⟩,⟨⟨(R u30 Z658 30),Z5433,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1919 u109 109),Z7258,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u121 Z2951 121),(R (R Z4287 u26 26) u90 90)⟩,⟨⟨(R Z966 u84 84),(R Z5821 u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2083,Z3337,(R (R (R Z4792 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5194 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6422,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u126 Z2388 126),Z3729⟩,⟨⟨Z453,(R (R Z5368 u26 26) u90 90),Z453,Z453⟩,⟨(R u100 Z1740 100),(R Z6839 u28 28),(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2656,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩,⟨⟨(R u7 Z723 7),Z5512,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1957,(R Z7591 u28 28),Z1957,Z1957⟩,(R u126 (R u121 Z2997 121) 126),Z4328⟩,⟨⟨(R Z1074 u117 117),Z6012,(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R (R Z2159 u46 46) u58 58),Z3385,(R Z4861 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5261,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z6476,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R (R Z2452 u79 79) u127 127),Z3763⟩,⟨⟨Z500,(R (R (R Z5386 u26 26) u90 90) u117 117),Z500,Z500⟩,⟨(R Z1789 u36 36),(R Z6995 u28 28),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R Z4059 u26 26) u90 90)⟩,⟨⟨(R u65 Z845 65),Z5620,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1984 7),(R Z7754 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3059 121),(R Z4524 u109 109)⟩,⟨⟨(R Z1127 u94 94),Z6114,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2198,Z3446,(R Z4896 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4957,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R (R Z1231 u72 72) u84 84) 88),(R Z6230 u55 55),(R u88 (R (R Z1231 u72 72) u84 84) 88),(R u88 (R (R Z1231 u72 72) u84 84) 88)⟩,Z2249,Z3620⟩,⟨⟨(R u7 Z304 7),(R (R Z5324 u26 26) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z6600 u55 55),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,(R u57 Z2516 57),Z3830⟩,⟨⟨Z618,(R (R Z5410 u26 26) u90 90),Z618,Z618⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z7169 u55 55),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u116 Z2910 116),(R (R Z4262 u26 26) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5772,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R Z2052 u36 36),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z4771 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1373,Z6370,Z1373,Z1373⟩,(R u100 Z2279 100),Z3696⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5344 u26 26) u90 90) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1700 65),(R Z6688 u55 55),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 Z2602 116),Z3880⟩,⟨⟨(R u80 Z680 80),Z5437,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z7358 u28 28),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u121 Z2955 121),(R (R Z4294 u26 26) u90 90)⟩,⟨⟨(R (R (R Z995 u24 24) u28 28) u52 52),Z5962,(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,(R u57 Z2095 57),Z3353,(R (R (R Z4796 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5199 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u30 Z1449 30),Z6432,(R u30 Z1449 30),(R u30 Z1449 30)⟩,(R u126 Z2394 126),Z3737⟩,⟨⟨Z462,(R (R Z5373 u26 26) u90 90),Z462,Z462⟩,⟨(R u100 Z1749 100),(R Z6844 u28 28),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u116 Z2694 116),(R Z4006 u76 76)⟩,⟨⟨(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80),(R Z5538 u117 117),(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80)⟩,⟨Z1963,(R (R Z7596 u28 28) u55 55),Z1963,Z1963⟩,(R u57 Z3021 57),(R Z4340 u109 109)⟩,⟨⟨Z1082,Z6046,Z1082,Z1082⟩,Z2171,Z3412,(R Z4865 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5273 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1553,(R Z6536 u28 28),Z1553,Z1553⟩,(R (R Z2475 u46 46) u64 64),Z3780⟩,⟨⟨Z519,(R (R (R Z5391 u26 26) u90 90) u109 109),Z519,Z519⟩,⟨(R u100 Z1799 100),Z7039,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u126 Z2813 126),(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨(R u65 Z853 65),(R Z5627 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1995 7),(R Z7760 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4590 u109 109)⟩,⟨⟨(R u7 Z1146 7),Z6136,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2220,Z3495,Z4927⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25579 ok25579)
