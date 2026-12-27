import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s39686 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3195205) (lf 101166881308708) (lf 286725)) (node (lf 58827831861283) (lf 125354795368476) (lf 58827831861283) (lf 58827831861283)) (node (lf 99740291233317385855918090) (lf 1026926275271098432) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15504007363) (lf 1130511270421233712) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046286980775231620) (lf 3309935) (lf 882809992917844030) (lf 7527046286980775231620)) (node (lf 106114751766673) (lf 9150539918246993887276) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553901350691461298487312) (lf 9150611993433217990732) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7315497005) (lf 101165404733448) (lf 7315497005) (lf 7315497005))) (node (node (lf 153937533730836) (lf 12886040640) (lf 153937533730836) (lf 153937533730836)) (node (lf 35738356211759) (lf 8043735279319965663286) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332287348821) (lf 131956428636256) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147495) (lf 1071967769371164680) (lf 8121147495) (lf 8121147495))) (node (node (lf 14966579355) (lf 918820090991296540) (lf 14966579355) (lf 14966579355)) (node (lf 125907571876035) (lf 981902372551442490) (lf 125907571876035) (lf 125907571876035)) (node (lf 6241820749) (lf 1130525562193559572) (lf 6241820749) (lf 6241820749)) (node (lf 3383707) (lf 7969714097152671875092) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3457357) (lf 972886377069330468) (lf 1597603)) (node (lf 90673421238059478307651596) (lf 8486322023603420708908) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 7896161336625625464904) (lf 42336231399437) (lf 42336231399437)) (node (lf 65428391780423) (lf 1130512370872401982) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1140957193) (lf 3473785) (lf 891817185193279550) (lf 1140957193)) (node (lf 12416606357) (lf 8855446056262632734764) (lf 12416606357) (lf 12416606357)) (node (lf 14295916691) (lf 119860995244116) (lf 14295916691) (lf 14295916691)) (node (lf 132507192058063) (lf 972865486348091400) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 120407194820755) (lf 14362001419) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356162593) (lf 8486511180285328752694) (lf 35738356162593) (lf 35738356162593)) (node (lf 66526963769417) (lf 16845283336) (lf 66526963769417) (lf 66526963769417)) (node (lf 1693419988264583256) (lf 666609716033650700) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 106113677910173) (lf 8265006121918684200988) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412634141899923931268) (lf 15033172026) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332690034775) (lf 1130494776672829472) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522841) (lf 828755800259641370) (lf 3522841) (lf 3522841)))) (node (node (node (lf 319495) (lf 3424599) (lf 891813892429758502) (lf 319495)) (node (lf 7449485359) (lf 7379562415175108132908) (lf 7449485359) (lf 7449485359)) (node (lf 990904631520952460) (lf 8855464086054305038408) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175128805) (lf 1130525565817438282) (lf 16175128805) (lf 16175128805))) (node (node (lf 10403094675) (lf 1008892087766876188) (lf 10403094675) (lf 10403094675)) (node (lf 12819308727) (lf 918834384642457654) (lf 12819308727) (lf 12819308727)) (node (lf 121510599237829) (lf 131955623329876) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507192107185) (lf 909820588183601160) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 51129505521677) (lf 16107044875) (lf 51129505521677) (lf 51129505521677)) (node (lf 1153027620231053472) (lf 981890277923356730) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1117012018962530504) (lf 16845832200) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 1007709) (lf 720652911562194956) (lf 1007709) (lf 1007709))) (node (node (lf 6644129827) (lf 7822338307344378200092) (lf 6644129827) (lf 6644129827)) (node (lf 127008023044291) (lf 109964048269376) (lf 127008023044291) (lf 127008023044291)) (node (lf 1008928926440472734) (lf 138001863180324) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3408169) (lf 999887084515000352) (lf 3408169) (lf 3408169)))) (node (node (node (lf 42334217805837) (lf 3375461) (lf 8781505956480817807402) (lf 42334217805837)) (node (lf 16040583343) (lf 109962706092076) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 8855401037858544992332) (lf 13893198023) (lf 13893198023)) (node (lf 61030211084331) (lf 909804095508938760) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 10537312389) (lf 12214951990) (lf 10537312389) (lf 10537312389)) (node (lf 34638576115755) (lf 8412580088802280210486) (lf 34638576115755) (lf 34638576115755)) (node (lf 12618104422856315822150) (lf 1008926170412744794) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 111830139851395718072385586) (lf 882809985133166600) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 990879889489084556) (lf 9150359765465805717532) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161633475) (lf 13422362682) (lf 14161633475) (lf 14161633475)) (node (lf 122610245066907) (lf 1130507969470382092) (lf 122610245066907) (lf 122610245066907)) (node (lf 17248952545) (lf 101164465651724) (lf 17248952545) (lf 17248952545))) (node (node (lf 126455515504802) (lf 8043744272225569259548) (lf 126455515504802) (lf 126455515504802)) (node (lf 48933166948361) (lf 8265105220901695832128) (lf 48933166948361) (lf 48933166948361)) (node (lf 1013431976714764448) (lf 1130525563401519142) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3359035) (lf 7969849211738563002400) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 104465953177636) (lf 548883)) (node (lf 783720904639398026) (lf 1116978477548781596) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 120410282221763) (lf 1116998268758081600) (lf 120410282221763) (lf 120410282221763)) (node (lf 59930162520133) (lf 972874284790382640) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1187979) (lf 3441009) (lf 999903583229689918) (lf 1187979)) (node (lf 864788446912544912) (lf 8412679162496524402732) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839167571) (lf 1117004865827848268) (lf 5839167571) (lf 5839167571)) (node (lf 15906676941) (lf 909811792090447880) (lf 15906676941) (lf 15906676941))) (node (node (lf 1269787) (lf 13422362631) (lf 1269787) (lf 1269787)) (node (lf 11732417495893935505438) (lf 8855392018564662329398) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332287348809) (lf 1117018059967381604) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986798647) (lf 1071975465952673800) (lf 7986798647) (lf 7986798647))) (node (node (lf 1318945) (lf 1008892084880883740) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 1117010363385823290) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305051) (lf 1130494776270176282) (lf 15101305051) (lf 15101305051)) (node (lf 3260685) (lf 972878684514615316) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 1071967769371164708) (lf 2483101701)) (node (lf 130304007577771) (lf 864785690750566444) (lf 130304007577771) (lf 130304007577771)) (node (lf 51132727140365) (lf 116561655005256) (lf 51132727140365) (lf 51132727140365)) (node (lf 13208400238163494748198) (lf 1130525565012131902) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 3288473609) (lf 3219847) (lf 891820483728162884) (lf 3288473609)) (node (lf 1507476) (lf 8855464070661142249516) (lf 1507476) (lf 1507476)) (node (lf 14698569923) (lf 9150593983432754987092) (lf 14698569923) (lf 14698569923)) (node (lf 1080995317645164718) (lf 108856349065224) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 981870491076804746) (lf 1117012563684425818) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1441187618913386528) (lf 1026920777712959542) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123709622509781) (lf 138000118751274) (lf 123709622509781) (lf 123709622509781)) (node (lf 16712130777) (lf 693631310845132812) (lf 16712130777) (lf 16712130777))) (node (node (lf 123705863938193) (lf 8855301932278463594524) (lf 123705863938193) (lf 123705863938193)) (node (lf 1630279) (lf 126450951569466) (lf 1630279) (lf 1630279)) (node (lf 12913153249393756454942) (lf 1130511269347491872) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326235) (lf 7969759136447480545306) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4899086345) (lf 3473755) (lf 999900283486847014) (lf 4899086345)) (node (lf 4228243495) (lf 8043645201829859950636) (lf 4228243495) (lf 4228243495)) (node (lf 1062970472097415308) (lf 1117002666804592712) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175128777) (lf 138004682096720) (lf 16175128777) (lf 16175128777))) (node (node (lf 1466515) (lf 864785690750451719) (lf 1466515) (lf 1466515)) (node (lf 16577405111) (lf 1008906378532044854) (lf 16577405111) (lf 16577405111)) (node (lf 990910679573217476) (lf 9150566962934502342742) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16175177905) (lf 855780690384781320) (lf 16175177905) (lf 16175177905))) (node (node (lf 85837127663781805736230924) (lf 6715389547731715719196) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5033730115) (lf 105560230330426) (lf 5033730115) (lf 5033730115)) (node (lf 52233044189267) (lf 138002265882632) (lf 52233044189267) (lf 52233044189267)) (node (lf 761917) (lf 7453232280287582666764) (lf 761917) (lf 761917))) (node (node (lf 12013887651) (lf 8412634117704157593628) (lf 12013887651) (lf 12013887651)) (node (lf 1035945575462789314) (lf 8412634137495366893632) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 53332690018385) (lf 138003205521444) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195179) (lf 7969741125347505913888) (lf 3195179) (lf 3195179)))) (node (node (node (lf 81000834017453136398098442) (lf 3506533) (lf 972878686393663536) (lf 81000834017453136398098442)) (node (lf 62126769446959) (lf 8486421102795223040044) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040714439) (lf 8412697194487219961932) (lf 16040714439) (lf 16040714439)) (node (lf 109412288176133265261609002) (lf 720657306387382280) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 954848892909928580) (lf 9329000506) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550665770) (lf 7822320307239519846454) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610110881991) (lf 8855473103149164445786) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023603) (lf 1071961172301299720) (lf 2023603) (lf 2023603))) (node (node (lf 2214846491) (lf 7379517370382741323804) (lf 2214846491) (lf 2214846491)) (node (lf 55530236715075) (lf 112157300195386) (lf 55530236715075) (lf 55530236715075)) (node (lf 9224371956933029675162) (lf 137998105182220) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162371) (lf 693635708891643924) (lf 3162371) (lf 3162371))) (node (node (lf 3288653861) (lf 117658213859356) (lf 3288653861) (lf 3288653861)) (node (lf 12101460473106039078920) (lf 117660629778496) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1153045214430691488) (lf 1130507971483648042) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3522875) (lf 7969876233336327274528) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 130854232637476) (lf 1204357)) (node (lf 1417261) (lf 819749694074175532) (lf 1417261) (lf 1417261)) (node (lf 927853687049044106) (lf 136352327729216) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13134604253569890156580) (lf 104465953628222) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1302667) (lf 3359091) (lf 909835988728627270) (lf 1302667)) (node (lf 1080969475564863632) (lf 8265123224305089069100) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 6107619411) (lf 136353133035596) (lf 6107619411) (lf 6107619411)) (node (lf 62129856929895) (lf 87963346403336) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 50031738740763) (lf 1117004867103031372) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691372703) (lf 8412679167994082541622) (lf 106115691372703) (lf 106115691372703)) (node (lf 5973401673) (lf 136354743648356) (lf 5973401673) (lf 5973401673)) (node (lf 16712130743) (lf 6124985642184786214924) (lf 16712130743) (lf 16712130743))) (node (node (lf 4362346525) (lf 1080949679992553500) (lf 4362346525) (lf 4362346525)) (node (lf 117111478853765) (lf 119853881704506) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101305045) (lf 1130507970409906202) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 6125039693076896153626) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 1071978764487606308) (lf 4630618117)) (node (lf 129754184655018) (lf 963864884029112364) (lf 129754184655018) (lf 129754184655018)) (node (lf 100344827939107644646129676) (lf 8265123239698251857992) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577847527) (lf 1130522266879852612) (lf 16577847527) (lf 16577847527))) (node (node (lf 10805715085) (lf 3441021) (lf 972886377069412422) (lf 10805715085)) (node (lf 1396149973036711974) (lf 126455380754476) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 102762974726248130400632900) (lf 8855464092651374805076) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1974385) (lf 101166210138120) (lf 1974385) (lf 1974385))) (node (node (lf 18143888236557) (lf 15033171979) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691323553) (lf 1080963973644107830) (lf 106115691323553) (lf 106115691323553)) (node (lf 136904298930391) (lf 137998104625160) (lf 136904298930391) (lf 136904298930391)) (node (lf 16711884985) (lf 828747003226963980) (lf 16711884985) (lf 16711884985))) (node (node (lf 1008894837821505680) (lf 7822320292945868685340) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 98531217785703672605851654) (lf 1117024657037197370) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025195679) (lf 972865488697360416) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490077) (lf 972878684917268506) (lf 3490077) (lf 3490077)))) (node (node (node (lf 221195) (lf 3277151) (lf 7969876236634862157862) (lf 221195)) (node (lf 11879702695) (lf 864785693569187884) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 8043735291414593568844) (lf 6376005711) (lf 6376005711)) (node (lf 16711983305) (lf 1130534363252768862) (lf 16711983305) (lf 16711983305))) (node (node (lf 1220629) (lf 1035922479140667399) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1080963973643714614) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990910679573102740) (lf 9150593984532266614870) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 974947) (lf 972874282441244680) (lf 974947) (lf 974947))) (node (node (lf 86322065875085) (lf 7527046286976412385308) (lf 86322065875085) (lf 86322065875085)) (node (lf 6644359235) (lf 918844280247222330) (lf 6644359235) (lf 6644359235)) (node (lf 52232909905947) (lf 138004682096648) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056413) (lf 765688907835981836) (lf 2056413) (lf 2056413))) (node (node (lf 6778363941) (lf 7896161312436369653788) (lf 6778363941) (lf 6778363941)) (node (lf 44535120453701) (lf 112163071557696) (lf 44535120453701) (lf 44535120453701)) (node (lf 12986944728738600517664) (lf 1130500274633703462) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391789) (lf 7969786161343779700768) (lf 3391789) (lf 3391789)))) (node (node (node (lf 95118293049477) (lf 3424615) (lf 7305793455477668479024) (lf 95118293049477)) (node (lf 62126769446957) (lf 112161729380396) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434569) (lf 119860458373196) (lf 62127843434569) (lf 62127843434569)) (node (lf 7315742821) (lf 855765297221763080) (lf 7315742821) (lf 7315742821))) (node (node (lf 14362591378) (lf 900825483422728203) (lf 14362591378) (lf 14362591378)) (node (lf 4094124077) (lf 9150485880549023481910) (lf 4094124077) (lf 4094124077)) (node (lf 14564384967) (lf 131956025983066) (lf 14564384967) (lf 14564384967)) (node (lf 1859795) (lf 972885277557686280) (lf 1859795) (lf 1859795))) (node (node (lf 6375596059) (lf 8043600157037493141532) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 963886874261880890) (lf 55531042054213) (lf 55531042054213)) (node (lf 1810525) (lf 1130488178797658132) (lf 1810525) (lf 1810525)) (node (lf 3252619) (lf 7305604288900155785236) (lf 3252619) (lf 3252619))) (node (node (lf 162730942447652) (lf 9150566931048665137180) (lf 162730942447652) (lf 162730942447652)) (node (lf 14564270277) (lf 9150566950839874437184) (lf 14564270277) (lf 14564270277)) (node (lf 6778806339) (lf 138000118448170) (lf 6778806339) (lf 6778806339)) (node (lf 3375425) (lf 909815091028377632) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335435) (lf 3244363) (lf 972885277557686308) (lf 1335435)) (node (lf 33538393350181) (lf 7822239236948668891180) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679437) (lf 8486421118188385828936) (lf 1679437) (lf 1679437)) (node (lf 15906676933) (lf 16845832272) (lf 15906676933) (lf 15906676933))) (node (node (lf 1695903) (lf 3375481) (lf 130854232637520) (lf 1695903)) (node (lf 1466531) (lf 119858310889516) (lf 1466531) (lf 1466531)) (node (lf 102157552558725185994768402) (lf 8265123246295321624660) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 61030076833839) (lf 855771894291628040) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 85232590957989897477251082) (lf 981901276328181844) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864796144030826654) (lf 8412697182392592056374) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510288981) (lf 1117024657037197418) (lf 6510288981) (lf 6510288981)) (node (lf 1117028512710705334) (lf 7010429357724455305228) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6509830161) (lf 7527136358968959959068) (lf 6509830161) (lf 6509830161)) (node (lf 125907840311429) (lf 1026943867054456890) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832803997) (lf 137999044706330) (lf 14832803997) (lf 14832803997)) (node (lf 3326223) (lf 882790193923653658) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221601413) (lf 3490133) (lf 7305703377987562766374) (lf 13221601413)) (node (lf 1433647) (lf 94565114003500) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 119860189937736) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781927) (lf 138001997496390) (lf 16577781927) (lf 16577781927))) (node (node (lf 1204243) (lf 3383707) (lf 8781623065464292442182) (lf 1204243)) (node (lf 1396180759832092710) (lf 9150666019036560490540) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 102762974726248130400518164) (lf 126458065109076) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1657386792662171696) (lf 909818389160312840) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 18143888187405) (lf 15435874315) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197630113) (lf 900825483422728250) (lf 141300197630113) (lf 141300197630113)) (node (lf 136903762026697) (lf 16844619784) (lf 136903762026697) (lf 136903762026697)) (node (lf 1007707) (lf 693631313797922828) (lf 1007707) (lf 1007707))) (node (node (lf 1335331) (lf 8486403079600620503068) (lf 1335331) (lf 1335331)) (node (lf 127007083520195) (lf 7896107289032050409536) (lf 127007083520195) (lf 127007083520195)) (node (lf 122610245099679) (lf 138000118136868) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244321) (lf 747685501624156192) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1269899) (lf 3440993) (lf 8191327237512327004198) (lf 1269899)) (node (lf 12819226795) (lf 7527172396562072010796) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 8855392030659290234956) (lf 7449731147) (lf 7449731147)) (node (lf 131956832239816) (lf 765688905285599240) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 10182981046450943836164) (lf 11543863340) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136352328261814) (lf 7822284278442500816950) (lf 136352328261814) (lf 136352328261814)) (node (lf 65427317907527) (lf 14362165334) (lf 65427317907527) (lf 65427317907527)) (node (lf 1007699) (lf 12348686344) (lf 1007699) (lf 1007699))) (node (node (lf 121506840682637) (lf 8412490002516081475612) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235326147) (lf 1008916274136809530) (lf 15235326147) (lf 15235326147)) (node (lf 104576584825608357357961242) (lf 1130491476795719692) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140754267504860) (lf 7453277316283856453644) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 6912663591) (lf 954848890023739420) (lf 6912663591) (lf 6912663591)) (node (lf 44535120453641) (lf 954868681233039424) (lf 44535120453641) (lf 44535120453641)) (node (lf 123710025179297) (lf 1130512369261789222) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359031) (lf 891813892027105312) (lf 3359031) (lf 3359031)))) (node (node (node (lf 6346382602072256233604) (lf 3441003) (lf 7969903263730184568880) (lf 6346382602072256233604)) (node (lf 91882494649641645491191824) (lf 8412670155297269645356) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62128917192777) (lf 9150593979034708475980) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194637) (lf 972858889278226440) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214764553) (lf 1026926277485690944) (lf 2214764553) (lf 2214764553)) (node (lf 4094009373) (lf 8265060179407863906358) (lf 4094009373) (lf 4094009373)) (node (lf 135804653068487) (lf 9150621011627589025888) (lf 135804653068487) (lf 135804653068487)) (node (lf 991349) (lf 999907975236206600) (lf 991349) (lf 991349))) (node (node (lf 12819112095) (lf 9150404801462079504412) (lf 12819112095) (lf 12819112095)) (node (lf 97926681079912863791333380) (lf 116555346772026) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241869853) (lf 1130507970007253012) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 720657306655916052) (lf 3449251) (lf 3449251))) (node (node (lf 1400875) (lf 8855446047466539712540) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 1008911876761583680) (lf 58829979623499) (lf 58829979623499)) (node (lf 7181459491) (lf 101166881923120) (lf 7181459491) (lf 7181459491)) (node (lf 3506497) (lf 972868784883023908) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 548869) (lf 3227973) (lf 855780690384781348) (lf 548869)) (node (lf 90067113590792198824411146) (lf 9150620974244193681436) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385788735498) (lf 8855464081656258527296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15504007331) (lf 1130512369932877872) (lf 15504007331) (lf 15504007331))) (node (node (lf 253969) (lf 3342703) (lf 891817192172601406) (lf 253969)) (node (lf 132504104607917) (lf 116559775957036) (lf 132504104607917) (lf 132504104607917)) (node (lf 101553901350691461298454544) (lf 125358016593996) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175177957) (lf 855768595756695560) (lf 16175177957) (lf 16175177957))) (node (node (lf 153937533632520) (lf 918844280247222283) (lf 153937533632520) (lf 153937533632520)) (node (lf 35738356211743) (lf 8265096208204882935862) (lf 35738356211743) (lf 35738356211743)) (node (lf 48934106603593) (lf 136354475212896) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121147479) (lf 118753162035208) (lf 8121147479) (lf 8121147479))) (node (node (lf 1564831) (lf 954848888547131420) (lf 1564831) (lf 1564831)) (node (lf 117111747289283) (lf 1008923970718318650) (lf 117111747289283) (lf 117111747289283)) (node (lf 6241820701) (lf 1130534358286712852) (lf 6241820701) (lf 6241820701)) (node (lf 3178765) (lf 828753600833699860) (lf 3178765) (lf 3178765)))) (node (node (node (lf 873787397950750852) (lf 3490125) (lf 999907975236206628) (lf 873787397950750852)) (node (lf 90673421238057828838834188) (lf 819749697295401004) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132727140421) (lf 8043735289215570313288) (lf 51132727140421) (lf 51132727140421)) (node (lf 61029808136231) (lf 1130514569895690302) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 2214731789) (lf 3506553) (lf 7969885257028256448574) (lf 2214731789)) (node (lf 1507506) (lf 9150593961442522431532) (lf 1507506) (lf 1507506)) (node (lf 14698602707) (lf 8412724220483030745172) (lf 14698602707) (lf 14698602707)) (node (lf 132507192058031) (lf 999887084514967560) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 711654513434574986) (lf 1008926172627337306) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1441187619047702576) (lf 8855446061760190873654) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510288969) (lf 137999045009434) (lf 6510288969) (lf 6510288969)) (node (lf 1693419988264583256) (lf 7969660049559096819724) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 123705863954589) (lf 8412580074508629049372) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412670170696942895236) (lf 125351439925306) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 53332690034767) (lf 1130496975696117792) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162395) (lf 7231889373497756303386) (lf 3162395) (lf 3162395)))) (node (node (node (lf 581639) (lf 3359067) (lf 909828290939273254) (lf 581639)) (node (lf 3154468903) (lf 7527136367765052981292) (lf 3154468903) (lf 3154468903)) (node (lf 1062962225558880396) (lf 125357748158536) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16711999717) (lf 1130534361910591562) (lf 16711999717) (lf 16711999717))) (node (node (lf 12013707411) (lf 1116978478823964700) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 954863182198292534) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510599237781) (lf 136353669906516) (lf 121510599237781) (lf 121510599237781)) (node (lf 17248952559) (lf 972870983906312200) (lf 17248952559) (lf 17248952559))) (node (node (lf 85837127663781805736280084) (lf 16643981319) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027619828400288) (lf 1008911876090232890) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1117015867454570696) (lf 138001460477960) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1007677) (lf 7969714092754625363980) (lf 1007677) (lf 1007677))) (node (node (lf 11476983971) (lf 7896125283639350624284) (lf 11476983971) (lf 11476983971)) (node (lf 127008023109831) (lf 7822338327135587500096) (lf 127008023109831) (lf 127008023109831)) (node (lf 1004422578034032798) (lf 138001997414436) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3457321) (lf 1071944679626670112) (lf 3457321) (lf 3457321)))) (node (node (node (lf 80999653353768227677749252) (lf 3391845) (lf 855785096081817648) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 7822338316140471222316) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 9150548943038434689100) (lf 14966972619) (lf 14966972619)) (node (lf 61030076801067) (lf 76971182751752) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 117108525670533) (lf 112159514787898) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576115739) (lf 8855301946572114755638) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610110882003) (lf 9150593986731289870426) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056439) (lf 891817184522125320) (lf 2056439) (lf 2056439))) (node (node (lf 990878240020267148) (lf 94568469331996) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235375299) (lf 954875276826345530) (lf 15235375299) (lf 15235375299)) (node (lf 122610245001371) (lf 1130511268005314572) (lf 122610245001371) (lf 122610245001371)) (node (lf 17248952513) (lf 909804095912099852) (lf 17248952513) (lf 17248952513))) (node (node (lf 126456052375714) (lf 8265105201110486532124) (lf 126456052375714) (lf 126456052375714)) (node (lf 48933703852041) (lf 8412679173491640680512) (lf 48933703852041) (lf 48933703852041)) (node (lf 9445746397716005191840) (lf 1130534359494672422) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3391803) (lf 8191210140623480274976) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548899) (lf 3293511) (lf 108863999754276) (lf 548899)) (node (lf 95669055742090) (lf 10469851164) (lf 95669055742090) (lf 95669055742090)) (node (lf 120410416439491) (lf 12885770304) (lf 120410416439491) (lf 120410416439491)) (node (lf 59930162274341) (lf 1130525564072607792) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1302673) (lf 3457393) (lf 891820490707484740) (lf 1302673)) (node (lf 1080969475564880044) (lf 8855401020266358947884) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6107603027) (lf 13691076684) (lf 6107603027) (lf 6107603027)) (node (lf 15906676909) (lf 84667764260872) (lf 15906676909) (lf 15906676909))) (node (node (lf 32437673631771) (lf 954875280517398604) (lf 32437673631771) (lf 32437673631771)) (node (lf 11732417495893667069982) (lf 116560447045686) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66526963769431) (lf 15301689444) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 5682263784414951669772) (lf 7986667575) (lf 7986667575))) (node (node (lf 35736342749213) (lf 1026906483658801180) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907840344261) (lf 14362001466) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832853205) (lf 1130496975293464602) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 7969849205141493235732) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3293521) (lf 118753162035236) (lf 4630585349)) (node (lf 130303739125901) (lf 900814488306401324) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132458639373) (lf 8265105225299742343240) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911075) (lf 1130534361105285182) (lf 16040911075) (lf 16040911075))) (node (node (lf 5435957257) (lf 3375485) (lf 7969885260326791331908) (lf 5435957257)) (node (lf 1499191) (lf 9150611975841031946284) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 123159530176596) (lf 14698569875) (lf 14698569875)) (node (lf 131957436039342) (lf 5369004040) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 981871590588432522) (lf 14630469639) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691389105) (lf 8855464076158700388406) (lf 106115691389105) (lf 106115691389105)) (node (lf 119311441764553) (lf 138000521404464) (lf 119311441764553) (lf 119311441764553)) (node (lf 17249018073) (lf 6125012663782550487052) (lf 17249018073) (lf 17249018073))) (node (node (lf 123708011454621) (lf 9150449837458353291292) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687899719) (lf 15435874362) (lf 56630687899719) (lf 56630687899719)) (node (lf 12913148743045081579550) (lf 1130512368859136032) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375389) (lf 855785094605422618) (lf 3375389) (lf 3375389)))) (node (node (node (lf 598025) (lf 3490139) (lf 1071957877524906022) (lf 598025)) (node (lf 7449468967) (lf 8265006130714777223212) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 13422641224) (lf 1695823) (lf 1695823)) (node (lf 16711999689) (lf 1130525566756962392) (lf 16711999689) (lf 16711999689))) (node (node (lf 1728659) (lf 864785690750451723) (lf 1728659) (lf 1728659)) (node (lf 105015642841255) (lf 1026920777309962294) (lf 105015642841255) (lf 105015642841255)) (node (lf 990910679573217428) (lf 119861129461846) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 17248952497) (lf 882802288551657480) (lf 17248952497) (lf 17248952497))) (node (node (lf 88521223397525) (lf 774704901707366428) (lf 88521223397525) (lf 88521223397525)) (node (lf 5570601027) (lf 1080969471201902650) (lf 5570601027) (lf 5570601027)) (node (lf 52233044189211) (lf 16844980232) (lf 52233044189211) (lf 52233044189211)) (node (lf 14020074998952721350716) (lf 7231889365801174908940) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 15235113123) (lf 918820093004709916) (lf 15235113123) (lf 15235113123)) (node (lf 1035945575865450695) (lf 918839884214009920) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 53332690018337) (lf 138003608223780) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244331) (lf 8191102054232423186464) (lf 3244331) (lf 3244331)))) (node (node (node (lf 95118293082253) (lf 3539301) (lf 7305766433879904206896) (lf 95118293082253)) (node (lf 4362477613) (lf 918828889097732140) (lf 4362477613) (lf 4362477613)) (node (lf 16040845519) (lf 8486484170782192386124) (lf 16040845519) (lf 16040845519)) (node (lf 109412288167125515646877738) (lf 81366276538376) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 12282224787) (lf 136348770959418) (lf 12282224787) (lf 12282224787)) (node (lf 94905178124558541550665754) (lf 7896107283534492270646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135804653084887) (lf 126458467762266) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056419) (lf 891820483057057800) (lf 2056419) (lf 2056419))) (node (node (lf 4228128799) (lf 7527091322972686172188) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021443) (lf 1080976068271767610) (lf 55531042021443) (lf 55531042021443)) (node (lf 9224371956933029609626) (lf 1130525561656688652) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3187075) (lf 6125012668180596998164) (lf 3187075) (lf 3187075))) (node (node (lf 2617548809) (lf 8265123215508996046876) (lf 2617548809) (lf 2617548809)) (node (lf 119310502125765) (lf 8265123235300205346880) (lf 119310502125765) (lf 119310502125765)) (node (lf 1859683) (lf 1130511270018580522) (lf 1859683) (lf 1859683)) (node (lf 3211583) (lf 891800692518862880) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1335429) (lf 3490121) (lf 972881979022753828) (lf 1335429)) (node (lf 26941055131685) (lf 7084369473998944649260) (lf 26941055131685) (lf 26941055131685)) (node (lf 981897982156300426) (lf 7896125307828606435400) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 107598678076771388835266596) (lf 138001461477438) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1433739) (lf 3391859) (lf 108863999836230) (lf 1433739)) (node (lf 1466419) (lf 8486484153190006341676) (lf 1466419) (lf 1466419)) (node (lf 5839151123) (lf 8265105231896812109908) (lf 5839151123) (lf 5839151123)) (node (lf 62129856929871) (lf 747685501624123400) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 50031738707987) (lf 13690830855) (lf 50031738707987) (lf 50031738707987)) (node (lf 105565935550638) (lf 8486466144289054965814) (lf 105565935550638) (lf 105565935550638)) (node (lf 8120901719) (lf 15435907174) (lf 8120901719) (lf 8120901719)) (node (lf 16577781975) (lf 6272559594774731063308) (lf 16577781975) (lf 16577781975))) (node (node (lf 6509830173) (lf 1116978477548388380) (lf 6509830173) (lf 6509830173)) (node (lf 125907571875973) (lf 1080983764853276730) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101305037) (lf 1130511268944838682) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 7231844337501482516506) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 828755801064947750) (lf 4630683653)) (node (lf 1062946280693907596) (lf 981879282807029804) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100344827939109294114897932) (lf 8412697192288196706376) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911047) (lf 1130525565414785092) (lf 16040911047) (lf 16040911047))) (node (node (lf 11879456909) (lf 3473789) (lf 999907975236288582) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 1080958476085968940) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974726248130400632852) (lf 9150611997831264501844) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946257) (lf 855775192826560520) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 33537319477275) (lf 15301640199) (lf 33537319477275) (lf 33537319477275)) (node (lf 106115288670369) (lf 12214681654) (lf 106115288670369) (lf 106115288670369)) (node (lf 136903762043081) (lf 137998641561608) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153058410315055288) (lf 7010456379322219577356) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1008911880453079196) (lf 7896107269240841109532) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 98531217821735768226848774) (lf 16107044922) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025162959) (lf 1130525562998865952) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522845) (lf 891797393983979546) (lf 3522845) (lf 3522845)))) (node (node (node (lf 352267) (lf 3318163) (lf 891803991053746214) (lf 352267)) (node (lf 12819243183) (lf 8855301941074556616748) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 8265096220299510841420) (lf 7449747535) (lf 7449747535)) (node (lf 16712081609) (lf 666609712007053320) (lf 16712081609) (lf 16712081609))) (node (node (lf 5704425491) (lf 1116987274916986924) (lf 5704425491) (lf 5704425491)) (node (lf 12953526455) (lf 12214288438) (lf 12953526455) (lf 12953526455)) (node (lf 1761367) (lf 123159664394326) (lf 1761367) (lf 1761367)) (node (lf 974931) (lf 104465953177608) (lf 974931) (lf 974931))) (node (node (lf 121506572230797) (lf 7822194192156302082076) (lf 121506572230797) (lf 121506572230797)) (node (lf 13356277955) (lf 954873077803057210) (lf 13356277955) (lf 13356277955)) (node (lf 52232909840411) (lf 1130484879725854732) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105581) (lf 7969759128750899150860) (lf 2105581) (lf 2105581))) (node (node (lf 6778298373) (lf 8043735265026314502172) (lf 6778298373) (lf 6778298373)) (node (lf 48933166964805) (lf 8265096213702441074752) (lf 48933166964805) (lf 48933166964805)) (node (lf 12986944727638820388896) (lf 138001058676774) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3457325) (lf 8191147090228696973344) (lf 3457325) (lf 3457325)))) (node (node (node (lf 112710479093893) (lf 3457383) (lf 882802289357127728) (lf 112710479093893)) (node (lf 7583834161) (lf 7896161321232462676012) (lf 7583834161) (lf 7583834161)) (node (lf 53331750395977) (lf 8412724216084984234060) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315742797) (lf 882786895388639240) (lf 7315742797) (lf 7315742797))) (node (node (lf 14362787986) (lf 954868683447631936) (lf 14362787986) (lf 14362787986)) (node (lf 4094124061) (lf 109963377180726) (lf 4094124061) (lf 4094124061)) (node (lf 16577667287) (lf 136354072559706) (lf 16577667287) (lf 16577667287)) (node (lf 1859763) (lf 999906875724562440) (lf 1859763) (lf 1859763))) (node (node (lf 6375858207) (lf 8264961085922410414108) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 1008922871206674490) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510321755) (lf 1130491477332590612) (lf 6510321755) (lf 6510321755)) (node (lf 3318163) (lf 7453178241490100633620) (lf 3318163) (lf 3318163))) (node (node (lf 162730271342600) (lf 119857237147676) (lf 162730271342600) (lf 162730271342600)) (node (lf 118760746303684) (lf 119859653066816) (lf 118760746303684) (lf 118760746303684)) (node (lf 6778806307) (lf 1130522265135022122) (lf 6778806307) (lf 6778806307)) (node (lf 3408193) (lf 972865486348484640) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597579) (lf 3342667) (lf 999906875724562468) (lf 1597579)) (node (lf 26941055082509) (lf 8043600165833586163756) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 918844282260521032) (lf 44535388921925) (lf 44535388921925)) (node (lf 129757741859012) (lf 138003608961118) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 1695919) (lf 3408249) (lf 1071975470918910040) (lf 1695919)) (node (lf 1466515) (lf 8412724198492798189612) (lf 1466515) (lf 1466515)) (node (lf 14430150867) (lf 8412697198885266473044) (lf 14430150867) (lf 14430150867)) (node (lf 13503521126143666798638) (lf 882793492458504200) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 85232590957989897410068490) (lf 1008922874092453972) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015575691422) (lf 8855419040162426601526) (lf 105015575691422) (lf 105015575691422)) (node (lf 66526426865737) (lf 16107044970) (lf 66526426865737) (lf 66526426865737)) (node (lf 2039929) (lf 7231790286609372577804) (lf 2039929) (lf 2039929))) (node (node (lf 6510092321) (lf 7822284264148849655836) (lf 6510092321) (lf 6510092321)) (node (lf 125908377182341) (lf 1035951066443415610) (lf 125908377182341) (lf 125908377182341)) (node (lf 14832738461) (lf 1130525562596212762) (lf 14832738461) (lf 14832738461)) (node (lf 3227925) (lf 1071941381091786778) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221666949) (lf 3539285) (lf 7969786164642314584102) (lf 13221666949)) (node (lf 3288719403) (lf 1080958476085575724) (lf 3288719403) (lf 3288719403)) (node (lf 121509793800333) (lf 9150593976835685220424) (lf 121509793800333) (lf 121509793800333)) (node (lf 15503777959) (lf 1130525565549002822) (lf 15503777959) (lf 15503777959))) (node (node (lf 1812111379) (lf 918820095219302428) (lf 8781650096957661364312) (lf 1812111379)) (node (lf 101717107957927) (lf 131952938975276) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307530389) (lf 1080980466318524500) (lf 119311307530389) (lf 119311307530389)) (node (lf 1657386792661942320) (lf 91264834125832) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 33537319477269) (lf 136348770959466) (lf 33537319477269) (lf 33537319477269)) (node (lf 869299194036617376) (lf 918839882200645690) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 136904298930377) (lf 137999849668616) (lf 136904298930377) (lf 136904298930377)) (node (lf 1007675) (lf 7969687071156861091852) (lf 1007675) (lf 1007675))) (node (node (lf 2885984291) (lf 900805694495195164) (lf 2885984291) (lf 2885984291)) (node (lf 118211393167559) (lf 8043681241621995257920) (lf 118211393167559) (lf 118211393167559)) (node (lf 1008928926708973774) (lf 138000520839204) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3326241) (lf 792721498568949792) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1400971) (lf 3490145) (lf 828759099868315690) (lf 1400971)) (node (lf 16040452267) (lf 7822320301741961707564) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 9150539935839179931724) (lf 6375989319) (lf 6375989319)) (node (lf 136354878750920) (lf 792710503452475400) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 10537312403) (lf 100064886734902) (lf 10537312403) (lf 10537312403)) (node (lf 34638710399019) (lf 7896071254737473241142) (lf 34638710399019) (lf 34638710399019)) (node (lf 103367511432038939215151174) (lf 131955757547606) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 811091) (lf 118759604551688) (lf 811091) (lf 811091))) (node (node (lf 121506572181645) (lf 8486276978811053899804) (lf 121506572181645) (lf 121506572181645)) (node (lf 13624729795) (lf 1035937872303685690) (lf 13624729795) (lf 13624729795)) (node (lf 104576584825608357357895706) (lf 137998104821772) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018097) (lf 882806691430170636) (lf 17249018097) (lf 17249018097))) (node (node (lf 88859811120685952352403462) (lf 8855392004271011168284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 8855392024062220468288) (lf 48933166964745) (lf 48933166964745)) (node (lf 123709890961569) (lf 1130514568285077542) (lf 123709890961569) (lf 123709890961569)) (node (lf 3408183) (lf 101165807829024) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7526974222789667537028) (lf 3457387) (lf 972874282441506864) (lf 7526974222789667537028)) (node (lf 106114751783085) (lf 8486457131592242069548) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553901350691461298487368) (lf 123158993305676) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7584194605) (lf 720660604922314760) (lf 7584194605) (lf 7584194605))) (node (node (lf 5972959253) (lf 1035933476740448320) (lf 5972959253) (lf 5972959253)) (node (lf 1564735) (lf 8412634131997808754742) (lf 1564735) (lf 1564735)) (node (lf 14967038151) (lf 126458870415456) (lf 14967038151) (lf 14967038151)) (node (lf 958565) (lf 1071965570347876360) (lf 958565) (lf 958565))) (node (node (lf 14966595743) (lf 100066027552796) (lf 14966595743) (lf 14966595743)) (node (lf 97926681115941660810297348) (lf 1080980466318344250) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510321749) (lf 1130511268542185492) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 6125039689778361270292) (lf 3482023) (lf 3482023))) (node (node (lf 32438747504683) (lf 9150593952646429409308) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979607107) (lf 8855446067257749012544) (lf 58829979607107) (lf 58829979607107)) (node (lf 15504023779) (lf 138001058758704) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 792726996127137828) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 548871) (lf 3162439) (lf 891809487940616228) (lf 548871)) (node (lf 90068884532267570048622602) (lf 126454307012636) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 113813212455107) (lf 125357211287616) (lf 113813212455107) (lf 113813212455107)) (node (lf 1035953273856082082) (lf 1130514568956166192) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 647199) (lf 3375473) (lf 104465953325118) (lf 647199)) (node (lf 132503030833297) (lf 8043744281021662281772) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901350691461164236816) (lf 126457528238156) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175177933) (lf 882790193923571720) (lf 16175177933) (lf 16175177933))) (node (node (lf 153937533730824) (lf 954873077803057163) (lf 153937533730824) (lf 153937533730824)) (node (lf 34638576148527) (lf 8412670160794827784246) (lf 34638576148527) (lf 34638576148527)) (node (lf 66526426882133) (lf 126459138850916) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147447) (lf 122052099571720) (lf 8121147447) (lf 8121147447))) (node (node (lf 1826975) (lf 963856087936090140) (lf 1826975) (lf 1826975)) (node (lf 125907840311491) (lf 1026938369496236090) (lf 125907840311491) (lf 125907840311491)) (node (lf 6241755165) (lf 1130491477735243802) (lf 6241755165) (lf 6241755165)) (node (lf 3195149) (lf 7453250299084138692628) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3178833) (lf 1071965570347876388) (lf 872488965)) (node (lf 90673421238059478307602444) (lf 8855256905078282829868) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928820162629) (lf 8265096218100487585864) (lf 59928820162629) (lf 59928820162629)) (node (lf 13208400242012121219142) (lf 138001460625470) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 5435957261) (lf 3539321) (lf 972881979022901310) (lf 5435957261)) (node (lf 12349489300) (lf 123156845821996) (lf 12349489300) (lf 12349489300)) (node (lf 14430134467) (lf 8486511196778003169364) (lf 14430134467) (lf 14430134467)) (node (lf 131957436235982) (lf 12348325896) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 8043492070650799079562) (lf 119856096428122) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1441187619047702560) (lf 9150593966940080570422) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 8120967257) (lf 137999447662624) (lf 8120967257) (lf 8120967257)) (node (lf 206716307144792) (lf 8191020978444014092300) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 123708011454623) (lf 8486367050803601473564) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172895966150788) (lf 1080989262411497530) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 52232909938767) (lf 1130500274231050272) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195163) (lf 7453250302382673575962) (lf 3195163) (lf 3195163)))) (node (node (node (lf 73733) (lf 3391835) (lf 101166210482214) (lf 73733)) (node (lf 4228243499) (lf 7822284272944942678060) (lf 4228243499) (lf 4228243499)) (node (lf 1062970472097464460) (lf 126457259802696) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15504023753) (lf 138003205521488) (lf 15504023753) (lf 15504023753))) (node (node (lf 14161191059) (lf 10469212171) (lf 14161191059) (lf 14161191059)) (node (lf 12416639143) (lf 963870381587251254) (lf 12416639143) (lf 12416639143)) (node (lf 119311307415701) (lf 8265123247394833252438) (lf 119311307415701) (lf 119311307415701)) (node (lf 16175194289) (lf 1071950177184858120) (lf 16175194289) (lf 16175194289))) (node (node (lf 85837127663781805736280076) (lf 16643981323) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1597507) (lf 1026926274868150330) (lf 1597507) (lf 1597507)) (node (lf 1117015867454554312) (lf 138001863180296) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 893021) (lf 909804095509135372) (lf 893021) (lf 893021))) (node (node (lf 12013854883) (lf 8043699236229295472668) (lf 12013854883) (lf 12013854883)) (node (lf 963883583378350274) (lf 7896125303430559924288) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1843297) (lf 138002265882660) (lf 1843297) (lf 1843297)) (node (lf 3522857) (lf 6494001599448057430048) (lf 3522857) (lf 3522857)))) (node (node (node (lf 81000833945388945089052676) (lf 3424613) (lf 882806693846089776) (lf 81000833945388945089052676)) (node (lf 4362477615) (lf 8265060173910305767468) (lf 4362477615) (lf 4362477615)) (node (lf 16040714443) (lf 117661435084876) (lf 16040714443) (lf 16040714443)) (node (lf 61030076604459) (lf 972854491231649800) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14295474325) (lf 119856096297018) (lf 14295474325) (lf 14295474325)) (node (lf 34638576050203) (lf 105565330604086) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311441748167) (lf 123159932829786) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023651) (lf 104458973855752) (lf 2023651) (lf 2023651))) (node (node (lf 990879889489035404) (lf 819740897981153308) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8338874188302428700867) (lf 1026932871938015290) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 120410684874907) (lf 1130512367516958732) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248821441) (lf 7969903243938975268876) (lf 17248821441) (lf 17248821441))) (node (node (lf 126456052433063) (lf 8412679153700431380508) (lf 126456052433063) (lf 126456052433063)) (node (lf 12101460473106039095364) (lf 8855401031261475225664) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1153045214564941984) (lf 1130500274902138922) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440955) (lf 7305793446681575456800) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 12348686372) (lf 77978150488493595035746308)) (node (lf 94569476931722) (lf 131951865233436) (lf 94569476931722) (lf 94569476931722)) (node (lf 981897982156300482) (lf 9150666030031676768320) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 13134604257418382426180) (lf 1071953476190060592) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1433745) (lf 3482023) (lf 909834889216999492) (lf 1433745)) (node (lf 1080961229026328720) (lf 9150548925446248644652) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5704933443) (lf 9150666036628746534988) (lf 5704933443) (lf 5704933443)) (node (lf 15906480301) (lf 972862187813158920) (lf 15906480301) (lf 15906480301))) (node (node (lf 50029725442067) (lf 981896878281670732) (lf 50029725442067) (lf 50029725442067)) (node (lf 11732412989545260630046) (lf 8043744286519220420662) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510288983) (lf 9150666049822886068324) (lf 6510288983) (lf 6510288983)) (node (lf 16712130791) (lf 5903624713299868942348) (lf 16712130791) (lf 16712130791))) (node (node (lf 4362346527) (lf 1035913683047759900) (lf 4362346527) (lf 4362346527)) (node (lf 112713432342661) (lf 1008926169741606970) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832853197) (lf 1130500273828397082) (lf 14832853197) (lf 14832853197)) (node (lf 3326221) (lf 8781559987581718446100) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 130849266335780) (lf 1409392645)) (node (lf 130304007577741) (lf 918828887084318764) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947140) (lf 9150548940839411433544) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15504007367) (lf 1130512371275055172) (lf 15504007367) (lf 15504007367))) (node (node (lf 5436088337) (lf 3391869) (lf 972885277557784644) (lf 5436088337)) (node (lf 34638307680295) (lf 125355869110316) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 8486529211176512684116) (lf 1744981) (lf 1744981)) (node (lf 1080995317645164718) (lf 118753161674760) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1286173) (lf 14630469643) (lf 1286173) (lf 1286173)) (node (lf 106115691389089) (lf 125356540198966) (lf 106115691389089) (lf 106115691389089)) (node (lf 136903762043093) (lf 138001460928574) (lf 136903762043093) (lf 136903762043093)) (node (lf 17249018041) (lf 6272586616372495335436) (lf 17249018041) (lf 17249018041))) (node (node (lf 123708011454609) (lf 105563585773596) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630687883331) (lf 131948912394298) (lf 56630687883331) (lf 56630687883331)) (node (lf 123710025195735) (lf 1130514567882424352) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391773) (lf 909828290133966874) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1138699) (lf 3178845) (lf 7305793449980110340134) (lf 1138699)) (node (lf 7449600047) (lf 8412580083304722071596) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 131954818023496) (lf 5436465227) (lf 5436465227)) (node (lf 16712081637) (lf 1130534362850115672) (lf 16712081637) (lf 16712081637))) (node (node (lf 12013756563) (lf 864785695783780396) (lf 12013756563) (lf 12013756563)) (node (lf 12819292327) (lf 1035927976698921014) (lf 12819292327) (lf 12819292327)) (node (lf 972894631594852500) (lf 8412724221582542372950) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1153054011731837104) (lf 891809487940616200) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 88521223397517) (lf 7084324429206577840156) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 1116998268757737530) (lf 5033746499) (lf 5033746499)) (node (lf 51133398278171) (lf 138003205521416) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105595) (lf 7305676342096147333132) (lf 2105595) (lf 2105595))) (node (node (lf 1017911383730471075) (lf 9150503880653881835548) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 1035945575865442498) (lf 8855355995265201438784) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 53332689952801) (lf 138004682096676) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260715) (lf 7453250305681208459296) (lf 3260715) (lf 3260715)))) (node (node (node (lf 112710479126669) (lf 3359079) (lf 7969849220534656024624) (lf 112710479126669)) (node (lf 7583703085) (lf 8855355984270085161004) (lf 7583703085) (lf 7583703085)) (node (lf 1071978770998051014) (lf 8855419052257054507084) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1941613) (lf 765693303332175880) (lf 1941613) (lf 1941613))) (node (node (lf 14429905043) (lf 475147) (lf 14429905043) (lf 14429905043)) (node (lf 94905178115550791936065562) (lf 8043681236124437119030) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14967054551) (lf 1080983764853407834) (lf 14967054551) (lf 14967054551)) (node (lf 2056403) (lf 909834881834975240) (lf 2056403) (lf 2056403))) (node (node (lf 6375612447) (lf 7822239228152575868956) (lf 6375612447) (lf 6375612447)) (node (lf 46734412161093) (lf 1117004865827602490) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224362949183415074970) (lf 1130534357749841932) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195139) (lf 6272586620770541846548) (lf 3195139) (lf 3195139))) (node (node (lf 3288653833) (lf 8412697168098940895260) (lf 3288653833) (lf 3288653833)) (node (lf 13490512069) (lf 8412697187890150195264) (lf 13490512069) (lf 13490512069)) (node (lf 6913040483) (lf 1130512369530224682) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 7969885240535582031904) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 891820483057057828) (lf 1597573)) (node (lf 26941055131661) (lf 7379517379178834346028) (lf 26941055131661) (lf 26941055131661)) (node (lf 981896882577490058) (lf 8043699260418551283784) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13134604257418382180388) (lf 138001998348358) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 1695883) (lf 3473779) (lf 972886383511928902) (lf 1695883)) (node (lf 3959873587) (lf 981879283881033772) (lf 3959873587) (lf 3959873587)) (node (lf 6107586627) (lf 9150548947436481200212) (lf 6107586627) (lf 6107586627)) (node (lf 62129856929839) (lf 792721498568917000) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 85231410240267290920763402) (lf 13690830859) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565935550622) (lf 8855401025763917086774) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332287332425) (lf 131956831289446) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577781943) (lf 6493920523659648335884) (lf 16577781943) (lf 16577781943))) (node (node (lf 53330676293661) (lf 10469457948) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377247941) (lf 1117012562409111610) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101304989) (lf 1130512368456482842) (lf 15101304989) (lf 15101304989)) (node (lf 3260687) (lf 720660608143589402) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 8781415882289246978086) (lf 4630814725)) (node (lf 129753983303820) (lf 1026915279751823404) (lf 129753983303820) (lf 129753983303820)) (node (lf 130305886871749) (lf 8486484168583169130568) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911015) (lf 1130534361507938372) (lf 16040911015) (lf 16040911015))) (node (node (lf 11879587985) (lf 3506557) (lf 1071965570347958342) (lf 11879587985)) (node (lf 1396180759832092722) (lf 1116987273641803820) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 102762974708232082422267924) (lf 125358553464916) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129856716849) (lf 882796790993436680) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 51129505521691) (lf 15301640203) (lf 51129505521691) (lf 51129505521691)) (node (lf 141300197695665) (lf 131953610063926) (lf 141300197695665) (lf 141300197695665)) (node (lf 123709622493385) (lf 137999044263944) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056315) (lf 7231817308207136849932) (lf 2056315) (lf 2056315))) (node (node (lf 1008911880453079184) (lf 8043681221830785957916) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98531217821735768159698950) (lf 16643981370) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025162911) (lf 1130534359092019232) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178785) (lf 909811792493494298) (lf 3178785) (lf 3178785)))) (node (node (node (lf 614411) (lf 3342687) (lf 7969885243834116915238) (lf 614411)) (node (lf 16040468655) (lf 9150449846254446313516) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 8412670172889455689804) (lf 5302214727) (lf 5302214727)) (node (lf 1117024664420122824) (lf 693631310173929480) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 5704491029) (lf 11543085063) (lf 5704491029) (lf 5704491029)) (node (lf 16711622839) (lf 7379562420672666271798) (lf 16711622839) (lf 16711622839)) (node (lf 52232775721031) (lf 125358687682646) (lf 52232775721031) (lf 52232775721031)) (node (lf 974899) (lf 107764488110088) (lf 974899) (lf 974899))) (node (node (lf 88521223348365) (lf 7895981168451274506268) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713411) (lf 963880277192015930) (lf 13624713411) (lf 13624713411)) (node (lf 50033349713947) (lf 1130488178260787212) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105565) (lf 7231916387398939181068) (lf 2105565) (lf 2105565))) (node (node (lf 1368103) (lf 8265096193911231774748) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 8412670166292385923136) (lf 40136939708425) (lf 40136939708425)) (node (lf 123710025212121) (lf 1130507971215212582) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522861) (lf 855785095008075808) (lf 3522861) (lf 3522861)))) (node (node (node (lf 112711552835717) (lf 3359083) (lf 891809488611885104) (lf 112711552835717)) (node (lf 7583703057) (lf 8043735273822407524396) (lf 7583703057) (lf 7583703057)) (node (lf 62127843418185) (lf 1008918473831350348) (lf 62127843418185) (lf 62127843418185)) (node (lf 7315742765) (lf 891794094777597960) (lf 7315742765) (lf 7315742765))) (node (node (lf 14362787998) (lf 1026926274868150279) (lf 14362787998) (lf 14362787998)) (node (lf 4362575917) (lf 7822338321638029361206) (lf 4362575917) (lf 4362575917)) (node (lf 122609976631495) (lf 125359358771296) (lf 122609976631495) (lf 122609976631495)) (node (lf 1728691) (lf 108857020432392) (lf 1728691) (lf 1728691))) (node (node (lf 10805829787) (lf 8412535038512355262492) (lf 10805829787) (lf 10805829787)) (node (lf 55531042021381) (lf 1026937269984591930) (lf 55531042021381) (lf 55531042021381)) (node (lf 6241869909) (lf 137998641692692) (lf 6241869909) (lf 6241869909)) (node (lf 3326211) (lf 693635711844433940) (lf 3326211) (lf 3326211))) (node (node (lf 162730942447624) (lf 8412724189696705167388) (lf 162730942447624) (lf 162730942447624)) (node (lf 1663051) (lf 8412724209487914467392) (lf 1663051) (lf 1663051)) (node (lf 7181492323) (lf 1130525563669954602) (lf 7181492323) (lf 7181492323)) (node (lf 3440961) (lf 101166210138148) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335443) (lf 3375437) (lf 1071964470836232228) (lf 1335443)) (node (lf 33538124849165) (lf 8264961094718503436332) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535388921869) (lf 9150503904843137646664) (lf 44535388921869) (lf 44535388921869)) (node (lf 1892455) (lf 138004682702958) (lf 1892455) (lf 1892455))) (node (node (lf 927837191354318986) (lf 3424633) (lf 7305793463174249873470) (lf 927837191354318986)) (node (lf 12282388643) (lf 8486511174787770613804) (lf 12282388643) (lf 12282388643)) (node (lf 14698586323) (lf 981901274113589332) (lf 14698586323) (lf 14698586323)) (node (lf 13503521126143398363182) (lf 891800691847462920) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 120407194837147) (lf 14227767307) (lf 120407194837147) (lf 120407194837147)) (node (lf 1581121) (lf 119858981978166) (lf 1581121) (lf 1581121)) (node (lf 5973385289) (lf 16643981418) (lf 5973385289) (lf 5973385289)) (node (lf 1693419988264583256) (lf 7305577262904345001996) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 53330676293649) (lf 7896071240443822080028) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412670172896167502018) (lf 123152416636986) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8265136760400524181660) (lf 1130534358689366042) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3408153) (lf 828753601236353050) (lf 3408153) (lf 3408153)))) (node (node (node (lf 107762072780933) (lf 3359063) (lf 855785095410728998) (lf 107762072780933)) (node (lf 3288719399) (lf 1116987273641410604) (lf 3288719399) (lf 3288719399)) (node (lf 130305886822541) (lf 123158724870216) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407143297191) (lf 1130534361642156102) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5570256915) (lf 954848892238331932) (lf 5570256915) (lf 5570256915)) (node (lf 12416639155) (lf 136350985551916) (lf 12416639155) (lf 12416639155)) (node (lf 121510330785941) (lf 14227947604) (lf 121510330785941) (lf 121510330785941)) (node (lf 1657386792527724592) (lf 972868784883023880) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 51129505521685) (lf 868363) (lf 51129505521685) (lf 51129505521685)) (node (lf 1153027620231119024) (lf 954868679756480570) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1008925627905638600) (lf 138000118136840) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2056411) (lf 720652908609404940) (lf 2056411) (lf 2056411))) (node (node (lf 2886000675) (lf 9150485866255372320796) (lf 2886000675) (lf 2886000675)) (node (lf 127007486189767) (lf 8265042170506912530496) (lf 127007486189767) (lf 127007486189767)) (node (lf 1008928926708973726) (lf 16845832228) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3227943) (lf 101165807468576) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1663115) (lf 3514795) (lf 101166478917674) (lf 1663115)) (node (lf 12819226791) (lf 8412616112101741101100) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 116561923440716) (lf 7449731143) (lf 7449731143)) (node (lf 136355549855944) (lf 882782497342062600) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 117108525670547) (lf 864791193341919286) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638710399003) (lf 8043645207327418089526) (lf 34638710399003) (lf 34638710399003)) (node (lf 12618104422856315822162) (lf 136353804124246) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 811059) (lf 122058139484168) (lf 811059) (lf 811059))) (node (node (lf 720662262378037388) (lf 774704904928591900) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161600707) (lf 109958276907066) (lf 14161600707) (lf 14161600707)) (node (lf 104576584816600607743361050) (lf 1130494775330652172) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17249018081) (lf 891813890684928012) (lf 17249018081) (lf 17249018081))) (node (node (lf 127005875298467) (lf 9150539909450900865052) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852101) (lf 116561118134336) (lf 48933703852101) (lf 48933703852101)) (node (lf 141302345441441) (lf 137999850012710) (lf 141302345441441) (lf 141302345441441)) (node (lf 3424567) (lf 972878685319921696) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7527046280383705464964) (lf 3506539) (lf 8191327243009885143088) (lf 7527046280383705464964)) (node (lf 132503030849709) (lf 954857686116761644) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553310987325458780586000) (lf 1026932872340865100) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7315693645) (lf 747682203089190920) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972860937) (lf 1080969473014235200) (lf 5972860937) (lf 5972860937)) (node (lf 35738356244535) (lf 9150503894947532996662) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076798002144061571270) (lf 1080987063388291168) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958549) (lf 111056043720712) (lf 958549) (lf 958549))) (node (node (lf 1302683) (lf 864776894657544220) (lf 1302683) (lf 1302683)) (node (lf 112713432342723) (lf 1117009263874179130) (lf 112713432342723) (lf 112713432342723)) (node (lf 6510321741) (lf 1130514567077117972) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 7010483405318030360596) (lf 3514795) (lf 3514795))) (node (node (lf 58827831877675) (lf 123155772080156) (lf 58827831877675) (lf 58827831877675)) (node (lf 99739700883462732043010058) (lf 123158187999296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15369789635) (lf 855780694075883568) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 855777391849848868) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286739) (lf 3211591) (lf 972874282441244708) (lf 286739)) (node (lf 90068884532267569981440010) (lf 1080949679992946716) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410416455883) (lf 126456722931776) (lf 120410416455883) (lf 120410416455883)) (node (lf 1876069) (lf 138000521101360) (lf 1876069) (lf 1876069))) (node (node (lf 81605370723245044590002182) (lf 3408241) (lf 972881985465417790) (lf 81605370723245044590002182)) (node (lf 132504104607889) (lf 8265105209906579554348) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728595) (lf 1080976068272013388) (lf 1728595) (lf 1728595)) (node (lf 16175177901) (lf 891797393312530440) (lf 16175177901) (lf 16175177901))) (node (node (lf 1261056276323008520) (lf 1026930672914726923) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 96111964126363120197550110) (lf 8486457137089800208438) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 5973401685) (lf 1080989262411546724) (lf 5973401685) (lf 5973401685)) (node (lf 7986798679) (lf 130849266335752) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966841503) (lf 981870486714007580) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 1080981565829988410) (lf 125908377182403) (lf 125908377182403)) (node (lf 105180088500219139439820828) (lf 137999044345882) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3244301) (lf 828759098391920660) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3211601) (lf 972888576092618788) (lf 1409359877)) (node (lf 97318390292621) (lf 100067101294636) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 9150539933640156676168) (lf 44535388872717) (lf 44535388872717)) (node (lf 13208400242012121219110) (lf 1130522266477199422) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 2214731785) (lf 3187075) (lf 8781623061066245931070) (lf 2214731785)) (node (lf 1458324) (lf 1026915280154820652) (lf 1458324) (lf 1458324)) (node (lf 14430134419) (lf 8855446078252865290324) (lf 14430134419) (lf 14430134419)) (node (lf 131957436235950) (lf 107756703219720) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 981871590655615114) (lf 1080983766665396314) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1441187619047604256) (lf 123157516910646) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8120901705) (lf 137999850315814) (lf 8120901705) (lf 8120901705)) (node (lf 17249018103) (lf 8781316788803793485836) (lf 17249018103) (lf 17249018103))) (node (node (lf 106113677893777) (lf 864776897476165660) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412670172896167501956) (lf 15301640250) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 105784551419033653416149022) (lf 1130507970812559392) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277083) (lf 765696604417376282) (lf 3277083) (lf 3277083)))) (node (node (node (lf 139273) (lf 3440987) (lf 972878685722574886) (lf 139273)) (node (lf 7449468971) (lf 7896071249239915102252) (lf 7449468971) (lf 7449468971)) (node (lf 8707854107422429315212) (lf 1080973869248757832) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712081639) (lf 138003608223824) (lf 16712081639) (lf 16712081639))) (node (node (lf 1269907) (lf 819749693805658123) (lf 1269907) (lf 1269907)) (node (lf 135802102669479) (lf 981884780365168694) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 8855419057754612645974) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419363505) (lf 101166881308680) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 85837127663780156267462668) (lf 16644137080) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4765294659) (lf 1035933474257109050) (lf 4765294659) (lf 4765294659)) (node (lf 1794139) (lf 138001997414408) (lf 1794139) (lf 1794139)) (node (lf 892989) (lf 828753600296828940) (lf 892989) (lf 892989))) (node (node (lf 15235080355) (lf 8265060165114212745244) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177416278210) (lf 8265060184905422045248) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 53332690051153) (lf 16844980260) (lf 53332690051153) (lf 53332690051153)) (node (lf 3162411) (lf 828753601639006240) (lf 3162411) (lf 3162411)))) (node (node (node (lf 81000834017446539126980612) (lf 3457381) (lf 891813893100847152) (lf 81000834017446539126980612)) (node (lf 7583703087) (lf 8412634126500250615852) (lf 7583703087) (lf 7583703087)) (node (lf 14966972615) (lf 8265123241897275113548) (lf 14966972615) (lf 14966972615)) (node (lf 109412288176133265261609034) (lf 693635708220506120) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 14295408773) (lf 123154631229498) (lf 14295408773) (lf 14295408773)) (node (lf 32439015923739) (lf 7527172402059630149686) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384979) (lf 125358956118106) (lf 14564384979) (lf 14564384979)) (node (lf 2023635) (lf 972881979022753800) (lf 2023635) (lf 2023635))) (node (node (lf 1302559) (lf 7084369465202851627036) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 1035940071326974010) (lf 1613893) (lf 1613893)) (node (lf 9224371956933029675210) (lf 1130514566540247052) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1157561459784024256) (lf 8781650055176219508748) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1035927981531652258) (lf 963856089278496796) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12101460469257547055112) (lf 9150548936441364922432) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1153045214564909216) (lf 138001058709546) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3506491) (lf 882793493264105504) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3408201) (lf 118759604551716) (lf 1138821)) (node (lf 95668988559498) (lf 136349911810076) (lf 95668988559498) (lf 95668988559498)) (node (lf 8043708269824413548682) (lf 131954281152576) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13134604257418382426148) (lf 1130534360165761072) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1695889) (lf 3506545) (lf 107764488208452) (lf 1695889)) (node (lf 1080969475564880016) (lf 117659287601196) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 5704933395) (lf 131955086458956) (lf 5704933395) (lf 5704933395)) (node (lf 1957999) (lf 1071941381091704840) (lf 1957999) (lf 1957999))) (node (node (lf 50031738724379) (lf 1117004865827602439) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372719) (lf 8265105215404137693238) (lf 106115691372719) (lf 106115691372719)) (node (lf 66526426882121) (lf 131956697071716) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130775) (lf 666609713080860684) (lf 16712130775) (lf 16712130775))) (node (node (lf 6509830175) (lf 85769020981276) (lf 6509830175) (lf 6509830175)) (node (lf 125908377215173) (lf 1026940568519524410) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832853149) (lf 138001058578458) (lf 14832853149) (lf 14832853149)) (node (lf 3162383) (lf 720660605190799386) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3342675) (lf 999917870841004068) (lf 2483134469)) (node (lf 96768634470540) (lf 954857684640153644) (lf 96768634470540) (lf 96768634470540)) (node (lf 100344827939109294114947084) (lf 117661166649416) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15504007335) (lf 138001863278660) (lf 15504007335) (lf 15504007335))) (node (node (lf 5436219409) (lf 3416479) (lf 8781560015069509140550) (lf 5436219409)) (node (lf 65425170161703) (lf 1035922479409578028) (lf 65425170161703) (lf 65425170161703)) (node (lf 51132995625029) (lf 1026937270387376212) (lf 51132995625029) (lf 51132995625029)) (node (lf 131407076245678) (lf 765703198936973320) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 18143888236565) (lf 14630871130) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197744825) (lf 126456051843126) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709622509769) (lf 138002266234954) (lf 123709622509769) (lf 123709622509769)) (node (lf 141303956054201) (lf 6493947545257412608012) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 864779649745649808) (lf 7527172387765978988572) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98530627489893313900199942) (lf 868410) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025195727) (lf 137999447359520) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440925) (lf 101165405175834) (lf 3440925) (lf 3440925)))) (node (node (node (lf 106507) (lf 3162463) (lf 882796791798988838) (lf 106507)) (node (lf 11879702699) (lf 8486367059599694495788) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 136352864600136) (lf 5436465223) (lf 5436465223)) (node (lf 16175112393) (lf 1071978764957499486) (lf 16175112393) (lf 16175112393))) (node (node (lf 14161240211) (lf 900814488306286603) (lf 14161240211) (lf 14161240211)) (node (lf 16577454263) (lf 100062672142390) (lf 16577454263) (lf 16577454263)) (node (lf 990909030104334484) (lf 1008923971389489238) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1007735) (lf 96762392346632) (lf 1007735) (lf 1007735))) (node (node (lf 121506840682651) (lf 7379472334386467536924) (lf 121506840682651) (lf 121506840682651)) (node (lf 5570617411) (lf 12885426234) (lf 5570617411) (lf 5570617411)) (node (lf 51133398212635) (lf 138003608223752) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056429) (lf 7453250294686092181516) (lf 2056429) (lf 2056429))) (node (node (lf 6778298403) (lf 112160655638556) (lf 6778298403) (lf 6778298403)) (node (lf 1646665) (lf 9150503900445091135552) (lf 1646665) (lf 1646665)) (node (lf 12986944728738600517712) (lf 1130496976098770982) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309867) (lf 7969759139746015428640) (lf 3309867) (lf 3309867)))) (node (node (node (lf 112711552868493) (lf 3408231) (lf 8781505959779352690736) (lf 112711552868493)) (node (lf 35737416605713) (lf 9150503889449974857772) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412365) (lf 9150566957436944203852) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194667) (lf 101165002031112) (lf 7584194667) (lf 7584194667))) (node (node (lf 12215107730) (lf 1138746) (lf 12215107730) (lf 12215107730)) (node (lf 4362575931) (lf 8265042165009354391606) (lf 4362575931) (lf 4362575931)) (node (lf 135804250415303) (lf 14630600794) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056371) (lf 107757508788232) (lf 2056371) (lf 2056371))) (node (node (lf 4228112411) (lf 7896026204447548293148) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 13690830906) (lf 55530505183301) (lf 55530505183301)) (node (lf 9224371956382669815962) (lf 693635714730115092) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227907) (lf 828747003763834900) (lf 3227907) (lf 3227907))) (node (node (lf 3288637449) (lf 981870487788011548) (lf 3288637449) (lf 3288637449)) (node (lf 14564270279) (lf 8855419045659984740416) (lf 14564270279) (lf 14564270279)) (node (lf 7181475939) (lf 1130514568553513002) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 8781541979780278698016) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3195211) (lf 107757508788260) (lf 1204363)) (node (lf 24741897609229) (lf 7527091331768779194412) (lf 24741897609229) (lf 24741897609229)) (node (lf 981897982089117834) (lf 8265060189303468556360) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15369789637) (lf 138002266783818) (lf 15369789637) (lf 15369789637))) (node (node (lf 1433759) (lf 3252619) (lf 111063023091786) (lf 1433759)) (node (lf 1499315) (lf 8855419034664868462636) (lf 1499315) (lf 1499315)) (node (lf 6107586579) (lf 117661971955796) (lf 6107586579) (lf 6107586579)) (node (lf 61030076833871) (lf 101165807435784) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 85232590831888008332066826) (lf 13691347020) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935485086) (lf 117659958689846) (lf 105565935485086) (lf 105565935485086)) (node (lf 66526963769429) (lf 136354877866086) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577650871) (lf 828743704692031500) (lf 16577650871) (lf 16577650871))) (node (node (lf 4362346513) (lf 7379562406379015110684) (lf 4362346513) (lf 4362346513)) (node (lf 117111747289221) (lf 14630469690) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832804045) (lf 1130514567479771162) (lf 14832804045) (lf 14832804045)) (node (lf 3293455) (lf 7969714100451206758426) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000375941) (lf 3473749) (lf 828759099599880230) (lf 10000375941)) (node (lf 129754184654988) (lf 1035922479140782124) (lf 129754184654988) (lf 129754184654988)) (node (lf 112713566560397) (lf 9150566955237920948296) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781959) (lf 1130514570432561222) (lf 16577781959) (lf 16577781959))) (node (node (lf 96767761850508) (lf 3539325) (lf 8191327255104513048646) (lf 96767761850508)) (node (lf 1396180759362289702) (lf 11543593004) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 102762974726246480931749908) (lf 8855473099850629562452) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1657386792662171728) (lf 891803990382395400) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 15944730714125) (lf 15301959780) (lf 15944730714125) (lf 15944730714125)) (node (lf 141300197695649) (lf 136351656640566) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904298930389) (lf 137999446966280) (lf 136904298930389) (lf 136904298930389)) (node (lf 1007723) (lf 7453178237092054122508) (lf 1007723) (lf 1007723))) (node (node (lf 1008911880453062800) (lf 8265042150715703230492) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 118210990497987) (lf 7822320312737077985344) (lf 118210990497987) (lf 118210990497987)) (node (lf 122610245099727) (lf 137999849668644) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211553) (lf 7969903251635556663322) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1155211) (lf 3408225) (lf 972868784883367974) (lf 1155211)) (node (lf 11745452199) (lf 105564659515436) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 954875278302806092) (lf 6375989323) (lf 6375989323)) (node (lf 136355549855972) (lf 720652908340805640) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 5704425477) (lf 11543085067) (lf 5704425477) (lf 5704425477)) (node (lf 16711688377) (lf 7527136373262611120182) (lf 16711688377) (lf 16711688377)) (node (lf 52232641470535) (lf 126458199326806) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007715) (lf 108863999754248) (lf 1007715) (lf 1007715))) (node (node (lf 121506840682645) (lf 8264916049926136627228) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161584323) (lf 981894675969933370) (lf 14161584323) (lf 14161584323)) (node (lf 104576584825608357357961290) (lf 720652914447876108) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1941725) (lf 7305703363693911605260) (lf 1941725) (lf 1941725))) (node (node (lf 3691372583) (lf 8412670146501176623132) (lf 3691372583) (lf 3691372583)) (node (lf 48933703852103) (lf 8486457142587358347328) (lf 48933703852103) (lf 48933703852103)) (node (lf 123710025212065) (lf 1130511269750145062) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309873) (lf 882806692772347936) (lf 3309873) (lf 3309873)))) (node (node (node (lf 112711552966797) (lf 3391851) (lf 7969885249331675054128) (lf 112711552966797)) (node (lf 62126769446929) (lf 8265096202707324796972) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192781) (lf 8855446073854818779212) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194661) (lf 81369229328392) (lf 7584194661) (lf 7584194661))) (node (node (lf 117659959279762) (lf 1026926274868150283) (lf 117659959279762) (lf 117659959279762)) (node (lf 4362575901) (lf 7896125297933001785398) (lf 4362575901) (lf 4362575901)) (node (lf 14430134471) (lf 8855473106447699329120) (lf 14430134471) (lf 14430134471)) (node (lf 1126035161941164210) (lf 972886377069330440) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1319071) (lf 8855256896282189807644) (lf 1319071) (lf 1319071)) (node (lf 97926090784102505085681668) (lf 1035944469373550650) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241869901) (lf 1130496974890811412) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 7969687075554907602964) (lf 3350935) (lf 3350935))) (node (node (lf 162730942431240) (lf 1008892085552283676) (lf 162730942431240) (lf 162730942431240)) (node (lf 50032947060803) (lf 8486511185782886891584) (lf 50032947060803) (lf 50032947060803)) (node (lf 7181459523) (lf 1130534359763107882) (lf 7181459523) (lf 7181459523)) (node (lf 3473729) (lf 891803990382395428) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597587) (lf 3391821) (lf 108857020432420) (lf 1597587)) (node (lf 90673421238059478307651620) (lf 8412535047308448284716) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132458688581) (lf 112163608428616) (lf 51132458688581) (lf 51132458688581)) (node (lf 61029808365639) (lf 1130511271360757822) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1187857) (lf 3449251) (lf 882809985938522174) (lf 1187857)) (node (lf 12282388627) (lf 1008900881645305900) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 9150566961834990714964) (lf 14295916739) (lf 14295916739)) (node (lf 13503516619794991923246) (lf 87966299193352) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 120407060603027) (lf 14228217940) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356260897) (lf 8412724203990356328502) (lf 35738356260897) (lf 35738356260897)) (node (lf 8120901717) (lf 136355548954736) (lf 8120901717) (lf 8120901717)) (node (lf 206716307161204) (lf 7453151215494289850380) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 87046201075363972919820304) (lf 8043645193033766928412) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7822338331541218279556) (lf 1080987063388209210) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1826911) (lf 137999446999072) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 7231871359099246788634) (lf 3490073) (lf 3490073)))) (node (node (node (lf 73735) (lf 3408215) (lf 882806693175001126) (lf 73735)) (node (lf 4228259887) (lf 11543199788) (lf 4228259887) (lf 4228259887)) (node (lf 1062970472097464516) (lf 1026930673317609544) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9076870067985174806694) (lf 138002265931850) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1220755) (lf 981870490002604060) (lf 1220755) (lf 1220755)) (node (lf 105015777091751) (lf 864791188308705334) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112149942421) (lf 9150666041026793046100) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175194349) (lf 1071947978161569800) (lf 16175194349) (lf 16175194349))) (node (node (lf 33537319477261) (lf 1138794) (lf 33537319477261) (lf 33537319477261)) (node (lf 1153027620231119008) (lf 963875879145439290) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1117015867454570708) (lf 138000520839176) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1007725) (lf 6125039685380314759180) (lf 1007725) (lf 1007725))) (node (node (lf 3422904355) (lf 109961632350236) (lf 3422904355) (lf 3422904355)) (node (lf 127008023060679) (lf 8855337980866691924032) (lf 127008023060679) (lf 127008023060679)) (node (lf 1008928926708908190) (lf 138001460477988) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309863) (lf 972865486348124192) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155085) (lf 3539297) (lf 972878685991010346) (lf 1155085)) (node (lf 16040452263) (lf 900814490588217388) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 8265105227498765598796) (lf 7449862223) (lf 7449862223)) (node (lf 136355549839560) (lf 891789696731021320) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 14295408787) (lf 12214255627) (lf 14295408787) (lf 14295408787)) (node (lf 33539064422427) (lf 8265006136212335362102) (lf 33539064422427) (lf 33539064422427)) (node (lf 12618104419557713788998) (lf 8412724223781565628506) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 679987) (lf 130854232637448) (lf 679987) (lf 679987))) (node (node (lf 990879889489084564) (lf 8855211860285916020764) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15235342531) (lf 1117002666804314170) (lf 15235342531) (lf 15235342531)) (node (lf 122610245066955) (lf 1130496974353940492) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249018049) (lf 909828289194442764) (lf 17249018049) (lf 17249018049))) (node (node (lf 100067236438178) (lf 116558702215196) (lf 100067236438178) (lf 100067236438178)) (node (lf 44535120437257) (lf 8043744292016778559552) (lf 44535120437257) (lf 44535120437257)) (node (lf 1153045214564942040) (lf 1130522264866586662) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522871) (lf 855771895499833376) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7527046286980976582794) (lf 3285391) (lf 8781623053369664536624) (lf 7527046286980976582794)) (node (lf 132504104607919) (lf 8855392013067104190508) (lf 132504104607919) (lf 132504104607919)) (node (lf 101553901283135817486237712) (lf 8855464088253328293964) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7315693613) (lf 765696601867108360) (lf 7315693613) (lf 7315693613))) (node (node (lf 5972959241) (lf 12885426187) (lf 5972959241) (lf 5972959241)) (node (lf 35738356244527) (lf 112162400469046) (lf 35738356244527) (lf 35738356244527)) (node (lf 1777753) (lf 15033253984) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 972888576092618760) (lf 2023543) (lf 2023543))) (node (node (lf 12819095707) (lf 900805692213379100) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853827) (lf 14227767354) (lf 117111478853827) (lf 117111478853827)) (node (lf 6510321693) (lf 137998642053140) (lf 6510321693) (lf 6510321693)) (node (lf 3547567) (lf 720657309608706068) (lf 3547567) (lf 3547567))) (node (node (lf 58827831894059) (lf 8855464061865049227292) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291179273090748661770) (lf 8486529200181396406336) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15369789603) (lf 1130507971886301232) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 1071950177184858148) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p39686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16842ac52378b4233d291ac053040548ce8b080c102c948c617a826b065148be3a78237046a48b6127820e8fc722bc3f147cd90fe1f326c7d1731a6a489c90c82c51b1d48ae41692298fde1e32913cd8903d6361a912c7cf0f17214c3c55223913a1fd23bbc777105948860e18257041d487e12881dea43b1c7c90dc74b113622bc45647c3911a1f0a90cd21522e648628b7d16f033d486605f80ef01e605dc0c28d851b36486467f85cd1b3148663a8874d0bc614bc69a804b18951c8637c848b0a3e15d4390477d8efa20e290bc32b0625485637782a6a3c347846e852138c760792422c8af10891fc613983228fc31f8445c87f0913b227c44e52118f2e021a907d1731b21465e8c69196a41b45cc6c74833915e20ca904d209175d2eb635a8baca4172d24904cb3305fa302a3c0c3230f021f82903c47716d148160d58340a4030164900520382fe0c6a900c20d0416007404b9160a3ff05d48cd517382fa45ca8fec0590e7a03040a88128a34f02c48d351fb9b1619946cb45bd8b7a34d28fcc23b047a373a8efc45b08ae477a8f6c18323d947de0f78db6a3eb03048c14d73811602448b64d719ae635c46a9812f1aa935c609c81311ae135ce6b98d85026e35628bdc18322f547ce35386af0d62112c13c51eda3da0c6a8f8c1671b4605a48b98d8aa3d7098c8f551ef810e463c3e447c7914e1f1a8f6c2d3062d47ae8f291e0a3d31cf46f7911f1bd9479e0de862303b547960f481ed1a71478e39e8d49223e351a8f0d1a31b6e07bc69d51df9bb6447c6ec51dd88a637728edc8b90fc1476604c831aa3af1cf488f8e38a3ab04b408b51d39bb6188c71b51d191521e128e7c4f10bbd438e370874b21c622428e6ce392362391a8bfc6e122fe21828e5c1ab068546c623391b0a39305a4098808700ca471e3c788a70f05471601c807ca38720343bbc0870eee1e623b8c77123831e4c04351bf810e0ec43c991bd912e20228ddc041008637628dcc4630b8546de0aa81aea3631cf48d851b58c460ec28d9c01d041d46c627d85c2a35f1cf422c845d235b381488f8e02a35719941a6855308051f5e88f8e3a84f309e4043477383060c6a13cc79704f21dcc3eb51a980a2014c6c551a780ae05548b651a38306468a8d2c87f0f4d468e12e831b057e36f46fd81ef1a814686166831aa2c71d3404580b122c5467e19582bf062546766e68de303d635428cdc14d2311466645487a4a32f1d3c11b519583da378a87dc4190e7a447c21b8e3d1c6a3924021844f068e0f443b58e5108c616fc2e185c509a643ea8c9c8a710091dae227804302e2021c3c787930ed61dc4412880908fa16841d751918f4a463e4548790a31b05e4129918b86620c5a8b7c08722de1ed28c4c73d024f01640934d839b0604c402b8d6ca30f022c144518582f20cb418b518382fe45828c0c0bf01dd38760c191831c3a0b4c8c0831aa307060c18b918184ba094c6f18e0f03d237328bfc8b9112145e602d9178a2130174884517d8ee61efa43bc8af10ed45ee16080eea2f309641055177858245d61968312a2e71cf48b8c059018e04aa8b7c8a70f1d360e096812f0262360c6b6916d806e01e28b5c73d08b6115c8b4ce3d223e390a8b3c08b22cb023418d488b8d721dee3bd888aa2c70d0c18b51618e7a457e02c812a862b119c2e14313862a025c189515d84c21abc8adc099062d45661c487df8b2e13223bfc77f0fbd455e2968732a2ab07140e386f6a2a707541594721896620e4390877d8efa228a8a8c57f032617423f8c7f10649453e380871ca29b043c0a15133a2661f823bcc89d0ef21fd419144db8e0e0eac26d514b852e0a928a4c71105aa1cca8a3c7f906491e063c087f0a28b09cc5545143893614b489f51418936166489fc0e5099544f63f887d991721f6289dc5cf106622bc42b51398b1a1d6289bc7af106b227c41a4843908622e43d5479f8efa1e7a89ac8b9108544ce45c8898a26306ac2f4512f89b620c441ec8b9107944b6143827f013944ae35f8758a253007400f860484ef1c2c28684dc832f09dc0cb8328a24f095c10444978916125c1bb800d0ffe229c3b451258e3a173c42cc89d113e2162891c6fd0a06122425851218022007c1cf50f586b643d288fc05d08c20d6c20b511d8c5a1bda88dc75d0ec2197a88cc08f013206c288bc461222b0f1c889c62d0c6e1bda888c0950045443e3a58865113e22c2886c4610789442e02e8d4f2213118c20b51078e621512882c46b0139440e2c98444a2031134240484f914e213a87fc0bf01d106de2c98448836706dc04581b2a1fb02d4199828ea1f70ebc23e90f9900a43de45388248d5b095435650f580ba118420750f38e9a1d442f445bd9a92154c6a745bb8b7a02642dd50f18dea0a8a877c74b064622b445787f2a1db1c142928720a1d71a3437690e98b361d62873c55721cb1d2c42190e3917222aa870c25b0415437e37c871f0c1e437644d8863915e218a86dc21f21b31d2c3e9888d1165435e37690d58d1a434e2c98758a1a31ce42bb83f90ab9433e37c87030a261c82866c6f90e0a1c82865d0cb05de0bdc4c850cb93520bcc5a550c985ee0be452950c793520bd44af50c5893e128401150c38cf609c435e50c18e760a5417e82ef05d142fe2b987390b4212442ab50bd83b207c238ec6f90e39) (ReplayFast.packedGroup 6 0x26404b8091007e1d443a68185030605dc18f86ab0d6249fc6d28d891b4237546f091df00a2029c94883411ba20c8413c82110416373c2f28ddd05ca17345a15291a5220c7a6d2cda5063e06140f692911c154a663198e029b4b026404b831f0d561a3c0bb81ed1b4a4a44053929908a2381a94cd173063e499402881770d1e026404b86ab1b4a49fc0b3803f0eee4a62932d2911b1936969328da4a533026404b831f0d561ac435792910c66380c70385cd252b0f64241527f863e060c93f8249047a4a446ff527f863e060c6ea823f2522374218fc183063e499e933824b049a3752933cde3049238aa18fc31f236b378c0f58dcc863f061418f8dcb9b9637823ebc7d71c810c7e94c81770306059c01f873d0e9a117c93f8341063e4a5402880870f26225c40491b524ce36846ea8ddb1ba20c842a98bf2a52b45cc946431fa4fe45cc18f928d9b1207b46c6527fa2e6489c0bb927f251a368293fc45f2532059c01f8051010e1e4c44b8809063e46d43ca887f10a21e3c453878302ee45cc04b8091252a4a842a98def0416495c108927f1acd4a860bb81670b5217346f89173012e1d4439e925702c227cc098929f83d6356a94ac7510e7a376c6e7855324ae05846ae813113e546d604c8097012200fc39e83f5082e00841a28355041e37ac6e7927323d10c7e22f929902ce00fc02880870f2a21fc3f6817703061cf437586e3063e447c31f91b4a4e7188c93951b58122026439e818302ee117c0b3803f00a2021c3ca887f0fda0c7c20b8345223e1e4c44b8809252a36846d78dab07b246d294ac18502ee1d343a885e501221cf404c818308be059c01f8051010e1e5443f87ed063e104c20c911f0f1e229c412929505ca2eac5d085cd23ae4a763118ddca52b389471085cd07b211f218fc1670e7a4a5c15792951c450abe39e873505ca0c245cb830d175e0c7c2a985510a96198c3308ddb1a5e0ab615782ad21c54a5e39e92971b4d4a6e3328b90a53305dc92d52979b5a0b94332855317214a562a992938cca33ba948c099012e4942930d261010d4a3e3328de89127039426747bf915e224c370478b8f161efa6e5c1eb1b954a360f58d9ea51706f417282110405498e39e926305fa2e5a944c73d17e54a1e1088d72a50b07ac6de528389a617142dd527f804a49fa940c61d0d5d49fe0988062a4fb043c505527b848a08ec6ff52798132025c22a84591c76394431ec63d0d5d477e39e91dea4ef1abc31e8e38a4eb09346fb527387aa0ec2938c61d03c149be2e68482a4db0c2c358831d051d49ae04c809724d318d4357526783da36ee0f58dbaa2d7117c8b552658d8a36d2931c73d163949863ca925f90fe1fb292dc0a7015636ba924c1eb1b7d35d618e821105111c8e39181eb1aea36f28c7c00d010e463c3b647cf90a61f3a6efc6c50d4d35d639181eb03da35d41248ddf1b7535d639181eb03da36ec39181eb1aea377e6df8db78582485a6bac7231b6e07ac6ba80f91b3d37066ef8d9c9aeb1c8c6db81eb008e012c01f8d751b3e03fc6e04dc9882e37126e0cdc9017e47746e591731b0e367c0b5871b0ea21d346e085e51b8e1cf42e68ba119ca043c4fe4dc1817e47746e591731b0e01443a8874d01ca371c2f284510a7e151404384d309e20fc43c98dc31b82225c1a38809075d47760c284ed01e136de0f581ed008a011c025803f0dde36ec19980b522e605dc0d781b5025a17146db82a71b0e0554028816f1ab6477487e82890d8a08446e68dc700c6114c92751dd8e9e093c12a82351b9a0a443588dc708a649228bbc0d1054d377e1728df69b6f46346df4803912e200a391c045008e00fc6e9921522e6362492a8dd50e4601446ef80ff1b4205dc92d924d22ee477419980b5010e06bc3c7812d02aa229c6db8d5d0f06018c10882170512093c6e7525b8472093411f8de31ba21b1487e4723a42a374c92a80bf1baa1c8c126823f0472378c6e886c50d56023c04c828f05a603ba92ac0bf22f51c8e92a8d5d009e48548b98d891ba645dc0688045008e012c01f8dd5017e1c8c6d0925b23ba493292dc131017e013c6e99177010e47243c787930f2a1064453889710fe1e0c40487ed00c6084492d80f101e6024404b82ab0416373c92ec2e50619496e26984f11bb20ebc1a283471bae00ec26283f1073d1c8e27f86f9031205dc08080f10f42134c27884ed0ffa37646f088a508b61c8c04387010f320ecc923c7ef101945de8bb8dd502de491a8bbd1f51b1205a48bb8da0a4ab48546e991fd1b12496c92a816902de36848bb8dd4a4b7493411c80b324ae373c12282471baa378c19592598d8a0a3a92bc057044e082a92ad2150e3636dc8fe8d8900a200dc023804b007e07bc6e891dd010e1e3c3c988a7112e20944049255098a0fc42a285410b8a134c92b839f083211f46ee5257868a0d4c1d78dd8a4ab4774059803700ae1cf4375874f1bae186c92a86b11bba120c23f8419083601ec6ed81550826118c6d085cd1bc1495632f865707de18746ec83470761477622591dd1bc6494e12a92518d8a1aaa927d1c7010d49368fb8dd0a4971e44043519185ca021c8c88114a493021c24190f70f1d491e8b98d88a48b49046dc52439bca0b946ff524180b6488291fd223065148f637782a2804f009c6ba523b85ca080a91cc5730922)) (q (ReplayFast.packedGroup 6 0x1cf40008d791b2a447c31e92b09af305dc6bc4e45a526388a6dfc2e5023535e60c28d789b07114c8eb4d7984f249046bc9291012e026400091ab1c3a091c6df8d81a33e379a6bcd29104f200047228d8122e649048d48167007e021c0c1879510fe21443c888a9102e1f243d291a902ce1cf46bc8119022e00246c182e51c4238ac88f92ad1c45360e3ca887f10a2368c6fa85a90b9a37c26bcc1670116024439e812d24f2360c9438e211b4e447c09781311c4635e46b08665006e100420c807aa50f1cf46dac2e5172d360e6da8e2b1b060b94108811b000e080a93ccda31bea064c2d4520b8f32021a6c0c1771b01477e17292a89b0306146c05169a48237b431e9168a35746ac12282471c4218f471551aba48237a46f6863d24e945a68f484591bed35fe93a8d7e9b0309e40008e45248235c48b991a902ce00fc0c18da905ca09140438d810f2222a43d287c9022a001c101821122e609e492091a902ce00fc043879510fe1fb46df808b012e4ad41844e458132025c39e8e4522d638ec93c91de9c8b18f471d84511c7136060968279248200046b881831b52091417291732352059c01f873d010e1e443ca88a910fe1f243f692911c8a38ec7288db3223e04bc0988e411b0235ac3328d7304220812722cda9048a0b9439e85531b720c240c88dab223e4a5a6dcc73d22d136a639e8e211c52447c2a98e229ae347a42a98df4800345cc13c92412352059c01f9291254600046ce8d8b1ae2091c0434d7f9bd2091c715400180024a8c948917304f249048d48167007e060c9508de91c56091c04387911152205c6bf91ab1c4535fe8b98279248246a49518167007e00049488e2b1bd2091c0438099012e024439e8d7b882e4aac1aa8e1e80034a8c948917304f249048d48167007e49d40438d7102ee00026bac2ab061935c6951929104f245cc04c809701221cf4958841725560d546c94001a2e609e492091a92546059c01f929124ea021c3ca887f10a200046f88da31ae206146fa85cd0b510006000917304f249048d492a302ce00fc9489275010e1e5443f87ed0f2222a43e487a51b7e022c04b87510e9a0b946ba81150012001c101821125720f3c1ed83d91c8a38bc183828d030a191c2f28d77017635fa6bbc4c50a8935c68b98279248246a49518167007e4a4493a80870f1e229c412809901221cf46f88da307b206146fa85530b9a37bc23e80278832104a000d17304f249048d492a302ce00fc9489275010e1e4445487c90f4a36fc0458097012204b400080271ae2358c1728d750236001c05d82031af6084401c80789ac7368c0978d76804f0004096917304f249048d492a302ce00fc9489275010e1e4445487c90f4a022c048802705ca046c9058009000e358c101821100f24ae41ec8d68804f04b48b98279248246a49518167007e4a4493a80870f1e229c412808b012237c46d183d90262357c01b807b0832064c23e4001825a45cc13c924123524a8c0b3803f252249d4043879111521f24087920b1b52000401480271b72356c94382029b531d443a68da9030a179295ec41908f936a60c28da8a41704c46d18d9f0376085c1014da9a5224a8c8b98279248246a40b3803f24ea021c087810d025a1e4445487c90eda026404887510e7a1d3c3768da9025e04c496080bf1ac6482c95e90ff09920e0c20b8023088a06e46b9800d04220d341018deea58335fc6c092bf8b9a2e82905c2790132025c04887510e7a1bbc3a780bf1ac603a415184c5257a0b14905843ea57b026404580910e7a104c03d8d670aa635aa6b1c27924824a4493a92a31b7e45cc8d481670116025c01d80371abe35d46b14da984f24904948927505f64a8c6df91732352059c04c808b012e024439e8db51b4636cc6ba92971b520d5420b52bb89b2438a95cd17304f249048d492a302ce00fc9489275010e1e5443f87ed0f26225c4048dbf0116025c1d892b78c3a0c1e0f2828905560c741834d75807e021c3ca887f0fda1e4c44b88090f2222a43e483d5068e0ec430e81e103ca06e415582031aea0c1a95ac31d05114ace00981e0a56309e49209173255f363c8fd8d9ca55b19942015275848a49d2955c793112e20241a28021007e0f5493883b0a5474a44935c45d089e39228d7d19f1c3536fe13c8dbf235e468c6ff51af84f236fc95191af24d6383a954c665175d4a9617c90e287f7091417280090016046c1fd8206a54745cc13c9241235236fc6f2824502ce00fc043879510fe1fb48b98dbf1b1a09e40b38099012e024495181851c154a8e9208de5048a0b9439e8b97061a154c1558e052417105c01081de9b930b945a74dbfa2e609e46df91a32482372490592a302ee3612951c2e51b7e09e40bb92410e9e367c1188213147d49161c2861aa41705dc6d151dfa23e39026e4c1771b4d36fe9528273254609e404c80970d56468c3a6818906824a941369241063e45cc3a78dbf1b9236746fb823123bd372613c8099012e024439e81ef2552077c922920b004219946e452a9a2e609e492091a902ce00fc95480870f2a21fc3f682ab06154aa63498c0aa54f09ac60752a584f24a8c8d1874d03120d0460783211b7f07bc6df52a38e9a1d3c94886cca54306147145291a4d609e293fc78f010d477e1908da585ca28a218fd27b047e37a213cd17302ce) (q (ReplayFast.packedGroup 6 0x1fb43c788a7104a37dc3a6874f05c60c2c3668e011bc90c2e920927506120c745b0828f0c920c2a171d2411be20f648b5805102e200fc93a80870f2e214c440879510fe1fb43c9889710121e3c45388251bee34a439a874d0e9e0b8c16e8dcd0c3a187c31086e1112a223443d830b0d9a379435a8d1b08fe19cc335430b80ba1cf40f281e1055600841858415063a106414786b108fd373634f869d0cde0d42166c0a9014202ac6f88e0724ae35a2034c06d05f6499c371873d055a447c375863f00ba45ac0b88051007e1d343a780870f1e229c3c182cd1b9a082c10782110042105420c8069021e2ebc5d5869117661b3492b8e33239f009403340698832084401f80870f1e229c3c186e30dd618fc3a6874f00d238cc92b80770d9a43ee5068a0b0d222812719d29f1ab93736036916b00a205c417d9267007e021c3cb885311021e4c44b88090dc61cf4156911f0dd618fc2a585510e6a35c46948dcf0c46344c5d5869d05c60b743378df106a300fc1ec91c507660d4495d42cd80ba0144000873d1bee082c1078211004210546e6841921f600a40338d6c855f390c37586e3239d0ab6036855322d605c40288001007e38fc05582ad0472021c3ca887f0fda0b346f782af1c4609741298d66855f02342a98e3f1c861d343a782e5055e094471942af8aa6390c17286eb0dc60abc8e7c63f11cf474c5d542cd812648841278d66855b154c71f80ab00da390c2a5855122d605c40288001007e0b349488def048e021c3c88795115221fc3e487ed055a239c477d1a11c45239e71f8e430e9a1d3c17288ef013a239c05a8e338d9a3814700c6b51765239e71f87510e9a179495f8dac855b00046ed82ad1c4626ec18b42ad9bb606f41238d2f02e2014439a82e50406081c184830d0cea0bd433182ac859b154c71f80ab00da390c8b5817100a2000401f808f08da0ea41668def048e021c3ca887f0fda239c6d4831b062e26ec6ed82bf1c2d26ee0f68e1706563812473c5531c86091c0b882e5061a0aac90982af85ca05c4123830d05560c2418e85530ea21d341578dad01ea473c0da42cd812a154c93c406d8e7a239c036805d223e119420984171c7610641a283551c660f5472382cd089e02ac35586af0d62187423f90f9238901b6473806d059b095412f92c680db239c723800100da26ec6fa8e0102de05a47148db30636463416692c79c1607b46f04e018d5e18744738e4100024b24714831b1c024b1c8b1c44d007e0d348b152c98d5e187422680ab00a200fc12280870f221e4c45488970f4a1f2440483fb238a4b1e3198e3aa38b00fc8b1c3d9076126ee47389ba80db239c7208e4700da458c7144e1b8656386a700ce41089a02ac028803f1012225c3c9808704860b346f0406d91ce11a471d83d9069a023c04a844d015601b4028803f02de07fc6fa8245010e1e3c3c88793114e22a444b88250f9220241d8861d0d4e1ac423f841907f2106c20e82051c6635ac10891c48ee300fc22d8771007e20241d883d51bae07b470052b98826105c20c83450ed5239e473825f04aa08e404d80930aa61cf46b3911f0826105c20c834525714b160b88051007e02ac228876b010e38b43c783df114e4aae412847ea4b737746e5c1ed1c0d359e9558e0491cf359c03680010ea21cf43a7925b0d561abc473805d223e104c20b8355013a112405986491b962d841ec8e2f87aa38ba473d25b0d5e1aac0368d670aa600043a8874d1c4638fc18b92c5231a44b42f28dad0b9a239a962ce050c6a4aae0f68ddaa4b7359c2a984652555359e03680010ea21cf43a7925b048a359c02e911f08ca104c20b809d0d5e10641a28355089202cc31a92b9a5724b0e6ec92c183da380a95cc76b1b8f371c0f58ddc9acf154c0b88051007e38fc0558451010e1e3c3c988a7112e20944048d670d561abc358861d256a18cc71b52b588a202ac01f83d9090616841d94d6780a2154c71f80ab02e200fc22880870f26225c404879111521f243d28001012a023c2348e3707b245b41018d67022a4a8605c800924e30ebc26980f0a2db00fc0dc800b037a0ec49388dda9acf04b43a8874f0422359c03c807f007210fa6b3c7510e9e11146b3806116dd35f6096808f012a04bc0988d7d22da359a92dc553252e4ac495091e89b9736a48f58e0280db01b46e58e2904c2458e8f68e1a9b970b946fa89bb80b607fe9108dca80db496c0368da904c2000418b91ed0aa61d4439e874f255601742328413082e02743558355050e458c224406d8aa6496c95a873d255601742328413082e10641a2806d047209843b58e2480db1d3c2a992ab00ba1cf423284130ea2105c1aa8449068a106400086ab013a1abc059806d0c9207fc71291ed22c507fe08783d90ed607fc4dd52ab9c46098495552b580021d4439e874f256a017423284132562105c6f4835504c247b4224809d0166458a95acdef1c460964955d1ed1c2d496e2a982e5255635c402d922124b64ac602d825b041e008439e8465082d4aae17292a0a547096c6f852a18aa600043a8873d0e9e4a5c02e84650826105c20c8021068a0d5422492a10ed637c412d820e8ed7014405583d90ed54a8611c823f013a083c0598de4a52f37bc948c05b24f3488492dcddb1af307ac6e24279a48237c2000c17724b609e48b98099012e) (ReplayFast.packedGroup 6 0x1b40348e511c820b3405380a9014236cc7058d6b231a38a42a583f69a5b18fc3b8c6231751152e1279256859b01a472082cd1c52152c3b5cde1235e468a2a5c06906130c2400082531c360c5a166c06d00d23944166924107ef477c6fa42cd80da01a4728845900a205bc01f824d010e1e4445487c91bc20b346fa866505ca06f410342cd80d237840368e5108b201440b7803f049a021c166830983da382a166c05b0f2222a43b6878f114e1e0c0348051007e093c92b820b041e35ac10881b9004a0ab68e7806307ee0436086800c80d301b41568069059a0c242a580a70156389469591a28a9701a403682ad059a0c2444a824722d605c4028803f010e1e3c3c98797114e225c4298825101222042a591a31bfe36a4712869b8d6a154434d454b80da45ac028817100d20ab41668309112a091c01f80870f26225c404878f114e20942a58d290e7a447c3a8874d175e36ac2a8c05d007e1cf41ec85510d221dc22a8c3d900ba00fc39e92bc8a9701440b882470a96154408782e705be1dac694ce251a4b467c70c476b84a200fc043878f114e1ed439e911f000234a401f80870f1e229c4128793112e2024128805d0e7a0f643b586210c3e1acc3b8c48308fe168420c83af068a1052359c6e30e6a1d3434886b31896438c37c86fd1a5a347465e919f0a721cca3b5c3d9007e021c3c788a70f6a1e4c44b88090f2e214c44087350ed637341d9831d1a5a16840cf918d1a490c260b8805105ca1dc412892790ee20944122916b007e021c95a878f0f261e54453889710fe209440487ed06111dc6023824503f245ac01f80870f1e1e4c3ca88a7112e21fc41288090fda1dc495a830986124afc3a6874f0d9a49cc70352bf975e1cf488f805d22d600fc3a6874f0d9a2ecc34886b51c060f6495ed1c507660d142d092b9a57a105295ad16b048a00fc043879510fe1fb43a6874f1c1e1b34184927384e62eca3b8d16b007e021c3cb885311021e5443f87ed24e60c3418482ab063a1dc43a7869d0d620a3c0598235051549ce8b5803f010e1e5443f87ed0e7a447c71e8e49061a0c24155831d0ed61dc630e81e48ed700fc0438793112e20243c788a7104a017439e91c5256a0d14358841706a3023c14742cd80d20ab40368351059a1dac05480ab1c4a094c703476b80da0ab40348351059a225402e873d0136105c1aa83450472447c8b5817100a200fc0438793112e20243b5825325861dc431191e08ed701b444a803f1b5237549398e1e859b017439e809b082e0d541a28413083208e4371911f0dd618fc8b5817100a200fc17282cd010e02ac8eb8e49253a2eaa166c2390dc61bac31f81710f2a21fc3f682cd061a2eac5d78691258a07646ee42cd8f2a21fc3f686e30dd618fc1668de286a31dac1a890fb814e02a40558e251c0e34ae8c68dae86a301a4036876b112a091c371873d055a447c375863f22d605c4028803f010e1e4c44b87bd25724b0c87d916b00a205c444a8247007e021c3cb885311021e4c44b88090f1e229c412854b0aa21cd495f8623256a2eac34f81ed0cde0b9c16f8d2b06a14afe8f08dd4a57301b48b5805102e201a43b58895048e00fc0438793112e1ef43c788a7104a1b8c39e82ad223e1bac31f87510e9a4b2495c8bab175e1a449668dab9c4246346d585e5257d4b361ec862324de37548c68da0a57301440b88247007e021c2a58551021e0b9c16f92b925754b2e710831706563852964d0fb1c714ae63c788a70f6a000495c8d299c4234a48c685cd1b554aee0008e339baa38cc18b52b98f2e214c4408793112e1ef44048247000200fc39a81bd0c4637340ed8d2d253f0aac18d50fb848e000401f8ddd1c4a06f4311831b0556076a694ce21062e463418e819f1b551dae03686e30e7a0ab488f86eb0c7e01a40b8805105ca09143b58bab21f602ac69450fb975e1b8c39e911f0dd618fc5d5869117661d343a786cd22d600fc043878f0f2a229c43f88250fda0c34184831d0e7a017400087510e9e43ec2098417013a484e1aa80b3089143ee371873d223e1bac31f8bab22d6023c909862321f63772909c1d91bb143ee5d786910002188c1ec848324de17140da8da08ed71dac0558e488ed7378c12286e30e7a447c375863f22d600fc043879510fe1fb4166cbab03b20c32034c00100d20b349208de904ba4682166c0690ed60b3412c824f1c5737540f68dfe859b1dac0368069112a0ab400082cd1c56499c120824b062e3744719c32b1ba538ae39e805d041e008420a841904160844371911f0dd618fc8b5817100a200fc043878f114e1e0c8e78e33086e495c87d4d299bba188c71c48959c3a38aa3b5c0691bd222540368df71b9e092c6b882ad00ba1cf404d8413082e10641a2876a912b47b46f34069855a017439e8069013608e4209841708320d146949241112934a6156805d0e7a01a404d8417004234a41279213041949e605480ab1c0d484e03686e30e7a0ab488f86eb0c7e017420b83550826380487dc7510e9a1d3c22486cd00ee43ec0878baf17561a445d94e019bc607b47074d29855a017439e80690136105c1a28413083208e444acd710ed71dac6f84069855a01b41668069248235c4920927500ba152c2a885530e7a37c4171808f25710b8e9208df107b245ac0288171007e49d4043879510fe)))) (q (q (ReplayFast.packedGroup 6 0x1b8c1d48d2d0b7e38bc92982ad1c9218fc2098daf1bba10dc2ec86231ace0fcc5ad4e2f84a20272696c06908c634b2156d2531c7e392433282ac9b0735a42a58df09a5b06fc05580a1015201a492b8e3f1c0e35a42a591df1be10ab61d486eb0dc634b46ee41bf80d206fc1fa8463055a38bc6c191d71c63114c70d8db89b071cf40348463223e37646c192532581360e1fa8d829c5f0ab403481bf08c611742278e491c36118c929925a9acf0f6c1ea8e30855b1cf40348001037e118c2df85c50b86134c02e841706aa0d142098419223e0ab4122816f00a200fc043878f0f26229c44b88251012359c71691d71b570f7c23e4d7d80ba1cf420b835508261d3c128809d016606da6b3c03f1bae38bc1d741bf80d200040df8dab1afa359a31ec25f0c7935f603481bf1b5611342cf80012399349e1908b48837f0ab40348001037e349c8ef8d669a4f06fc0348001040a0d3c70d8d271acf46c471b434f80020d3a697c25124a1349e39e8069000208142df85c5055a0914028816f007e021c3c888a90f921e3c453882505ca167c92681bd040e0fe41a78d271a5e1a943589101239934be0f692989a4f0954102800124a20d3e8d88e3c840b119c2358e3c837f0ab4122805102de00fc0438793112e20243c888a905ca01a42cf80010e7a1cd46b391df1a5e06fc2e184d3055e08141d742af87b238fa102c7c90f4a0144004800b069e045410382030af20be433090e6837f0ab4122805102de00fc043879111521f246b391df037e1a3c3c9889710120b9404d8e3f07b245b41018211040a35d4702420587b2023c04d805102de00fc043879510fe1fb43c9889710121e4445487a50f1e229c4128205256e4712102c08f013601440048115025a35f41468dad0d6244640e0c5c5090506fe6b3868f07520ab4122805102de00fc04387911152205c3e487a505ca0abc34786e307521bac31f82e5048a05bc02887350aaa153c1fd866507fe081c5d482050d02001c0de81c1037e188408a8d272549359e0348d67236a390c935c46b1c3546d6156824500a205bc01f80870f26225c404879111521f243d2806900021cf41fd926b0136097c2e184d3236a0eba6b3d2731ace0ab4122805102de00fc0438793112e20243c888a90f921e943c788a7104a0b9403483fb24da496a939c2ad048a01440b7803f010e1e3c453882500d2000439e927304a249ac721846b0d5616fc3588e3f0b8a4a52935c2ad048a01440b7803f010e1e4c44b88090f2222a43e487a50f1e229c41282e500d2000439e83fb24d60f648b18dd7075e187420c83f9083a134c95988e9040a170c108808f08d601f46b6527380d249cc0368e42a4e70ab4122805102de00fc0438793112e20243c888a90f921e943c788a7104a0b9403483fb24da49ac12a8e48a4db000401f873d07b2375c1d783f909a6081c2e181bd08d6378a935c001007e1cf492b85c309a60ed430e86af1c91495e2358e489baf00fc39e83d9075e4a0c23e42ad82de01a402882ad07ea375c92b92b124d6360e6c18db8a4af0fd48f4844f1be1375e39e800108c6170c269805d082e0d541a28021223e0bec01f925724424ac41079267049e021c3c9889710123804961803f075e0ed41ea86231bad495e39e800108c616fc2e2805d082e0d541a2841308320fd48f48deb24da0f5440288a7104a11f46f842ada4ae0ab422984591c7d0ab692b824d02de01a40288001007e021c3c787930f2a229c44b887f104a20243f682ad248237bc9398dcba48200fc39e834d24da372c6f88de50d6a0f642419283075d49b6000803f0e7a170c26983af07b237c26e5c251069a4904126803f0e7a023c6f883d922c60ebc30e84d30b7617140f28483055649b2156d257049a05bc0349279021a0ab40348dcb249b00048d88dd89b9700048d892c0855b09340b781b99ace0144926803f010e1e4c44b88090c46458c6e5410d80b6014401f808700d20004127854b0416083c10881b9021a37141568e369b8b1d4439e874d08ce170c2df809d09d2356e05a85e8855b1e44454876d0f1e229c3c18051007e370c6b2802905590436028803f010e1e44454876d0f1e229c3c18d5b005207ac6ed8d5d069a04326adc79111521db43c788a70f06014401f8dc51ab60d34012810d821a018a93cc24d00a205bc01f80870f26225c40480011bde373c9349273a36237b2934c62322c637c292bc069059a46ba8dac3d91c9146be6fb805b244246d2166c46b059a386e12f9268859b11ac0368da9059a36cc1848dcd9b9e07b46f24db39b5638dc2268e389b5711542278e3e9b5308fc1248dd0859b0004036816f00a200fc0438793112e2024166876ba3624b0a184c25b0c661aba166c73d000211ac2e184d3007e4a5c1a683b5075e18741ec92a30d5d01b6235925280d301b403482cd1b520fdc71483090ed50fde6d5805102de0b941fb4dab8156391a1fbce5107ee382c7238d758e9a1d3c35a86cd17650fde39e911f07ee394471d845d048e00fc043878f114e1e4c44b88090f7a36ac3ca887f0fda20941288e471b66471430e8d7503c936ce128805d0e7a0d1420b808f061536ae72882471c761174000803f1bc206f431181db07660aac26980f49b5301a41668da91be90fde39e911f07ee38ea6d4c05d03fd0fde1ec8e46859b) (q (ReplayFast.packedGroup 6 0x436034873d0dd61b8c1d4810d24a618fc1d68dd50ed622521d6c10d24a6499c1ec844f00a2000401f873d02de021c3c988971012103426983ad00ba105c477c01f01e10eb63c9889710121e4445488170dc60ea4375863f089e01a402883ad238a23bc8e9862307fa24fe956841d1b9e152c6ae48ef889e01a437183a90dd618fc1d687911152205c1ec80510e7a394472191af09aa0ff41728e4d08362d5c1f88e34875b1cf41d68cea881b0ea41d783b3068a0d345d491d31c8504361d480690e7a1bac371810d1c5237540b8840d112a239e31f876b8c4633aa206c09b089e01a4028803f08ca388c1a6840d0382458a206c807101222a444b88170f260ff4043841d048635842a58de8821b0f6422783a900a2000401f816f081a499c23680870f1e1e4445388a9104a1e943b584d3021a025439e80f10f32007c2e292b8821b01a4000810c8ed71e4c44b88090f2222a43d2878f114e20940b7808f012a0f64227806900a2000401f873d075e0ecc1a28009082a046c08b841905ca04b423e91af0b8a064c31181b11b4110360b7809b012a113c0288001007e1dac269840d010e09141248dcf041e203600e80f08f33023c37786e301ea06d419982d08ed711940b7809b012a0f642278051007e1884043824504924a5c6e7834d0a96082c1d78d5d0422203420e9229239d188601f87910f2622a444b87a51012027c1d7440d88ca026c22787910f2622a444b87a51012027c8e281c18c3a377a086c0f102de026c04a8051003a02e405f820f0236045c1728d62813f05bc034805100120d3408d82e5252d01a604f90fb00d204348d1840c821b0004034825123421032034c1c100d20004086840d0ed61cf42df85c30ea21d348c684ed0bd110360e080690002027c173d1b11c410abe13086af0c66153c94c41c1813e0abc0e082e723463892173c1c1055e496a0e0c2af0e7a01a4000810d0b7e17142e184d3013e014401f844f07b2070492082e7112a468c6f48dff048e1ad4241882d0fde1e6404381111ae90b9e12f82e683830f6422782af0e7a01a4000810d0b7e17142e184d3013e014401f8555112a1e143108111010e070420646218dc60ea4375863f11cd15561ec803f05ce098471542af813e0abc2aa8d288c3f05a48d08da68aab0abc12880010e7a01a408685bf1afa027c477809f007e0434034873d0002170c26985bf0b8a0abc12883d905ce225422780510ea21d341a683af100a20244538897104a1e4c23e841d07f21554043811111d22d74717852f1ab5155692082471abe24fc0598e2e85cf113c35586af0d62187430f42af821a027c0348051007e494c44a845d05ce18841578809112e1e4c04381690aaa34ac6d34555a31a3892157c45d07521cf400085c309a600fc2aa8345069a2ea48e982af07652ea639e86b380ba105a310c24b1bb9155622e873d0002170c269803f253a0ed2173c09f021a494c44a845d0e7a01a400085bf0b8a170c2698051007e0f642aa840d05ce188c3108dd5048e463404381691b410b9e01f810d00d21cf400085c309a616fc2e2809f0752494c44a83d90aaa103422e86e30dd618fc02882e7175518861d4873d23a6188c02e84171b9e0084916461f876643e4241440d88ba0ea439e878f0f26229c44b8825101211f41d783b308320d1420691d28aab0f6404f810d24a6225422e873d00d200042df85c50b86134c028803f069a0ebc4028809114e225c412879308fa0fe45d782e78222021c11c824b2575043604f806908ce043471082e71c06468c2a7c1ed1bb10b9e000809b013e01a423392cb021b027c0868e2505ce381c8d181ed1bb90b9e000809b013e0434712831706563862086c09f00d211ac44a84630e9a1d3c08682e70d9a153c8d18e231bfe199435a8d1a8a9f01a423582e71a5907063c9889710121e3c453882507b200fc39e834d22c60ebc31184d31ba216ec35a81c085cf027c034846317520b9c711919f1c2d0b9e173809f00d211ac44a92a902190b9e5d4806908c6026c04f800111de112c028809f00d211ac44a810d048e00fc08880870f26225c404878f114e209416f82e717520f6439e85550a9e0d348b183af0c3e188426985bb0b8a1acc2414ba9813e01a40868463013600046ac8ba91c460c5c1958e16975301a423586e308ce1bac31f809f112a026c00086651752188c7194d59813e01a42358895021a091c231844b01360144000803f0222021c3c9889710121ef495d81bd0c46458c0ed929f1c45043604f810d1ab249048d18de89ab301a4235810d1a5b027c44a846308ce112c37586e30c7e06e408888e79756188c6ba8dd0837306e43c2c24104963742156c1ed1b9d043604f810d248236046f4410d813e01a4235889508c6119c2258051007e1bac371863f055a239c3c2810d0a9637a46e7918d049649a48f891c2821b027c6b0810d231a05a46ac47858ea21d3c02f841d088a2dba156c09f00d2112c04d80510002044408782ad037e04342a58de9062e0cac6f3410d813e01a4235889508c6112c6af810d1ab90ab604f806908d62254231844b1bde376c086c24b021906fe012834d083a01943c38785112e22a440488271bad027e0348001037e02ac04f859f2399027e03481bf014e02840558d6900ae02a47038d8305ca027c000873d0dd6) (ReplayFast.packedGroup 6 0x22a440b83f71bd2225471483070b7e35f471143f78f26225c40487911152205c3d2810d248201a40288001007e1cf41fb85c30b7e134c6be83af1a5a00246df43f780d201447288df507ee0c1c7204d2f9a5e04326aec2e3021a0944920806900a200fc39e8d5b1afe021c3c888a9102e35646f48895060e388c02e8d7a9ab30b8c086825100d2000439e8d590f2a21fc428810d248201a439e8b970b520b942e68da29ab7043412882e324a1356605a892f01390b8e0868251000246841714d2b88d23852183c34d25590b9e39e8b9685c70b8c173816f124a119c71042e785c6043492082e700d21cf418383bd9bd2388444a911f1c890c1e086924105ce35fc028803f010e1e5443f88510f2222a43d282e3011e01a4000873d060e36d46fa84671bd90c1e92080510e7a16ac5cb85a909a60b942e285cd1b4603c40d880b923a90b8e173810d00d20144000803f07b20b8c0b78925112a118c711834d077a206444b88091a550b8e086924105ce35fc0348051007e021c17187911152205c1838e29112a118c711834d07790c1e086924105ce35fc028803f010e1e5443f87ed0f26225c404879111521f243d282e3011e09440348d5905ca046c0048007238a080c30e8211060d35669208df508c634b63ca887f0fda1e4c44b88090f1e229c4129241235e372c6f742e387b20b9c0868051000200fc0438793112e20241718d2b9a56384a171c051007e021c1d4859f08da023c034873d1b6a1e5443f885107ea043412880690b5616a426b85c705c534ae12882c5243e079400e861d01ee134c1d942e7821a4904034873d08d611a449282e71a5338846da8dec924b05bc0b88e2885cf0b9c08692411bce384c473c069250d0b9e232846b011e0434128924100a200fc47382e7010e24941999258924b369c1228da291cf0434920806900a200fc3a8874d03121794173808711ce173471482451be9239e39e8ce485cf0434128809f0c3a0b140f2409f8f26225c404879111521e948b191c5013e388a086c10d04a6000418b832b05ce374a1d6c5cd19c90b9e000810d04a60c5c195928483ff1cf402d928f124904366e383ad03fe37540868069000234a4929889505ce1cf437586e30752239a694c06900a2119c23584631c4222547118623069a458c1de880716bb22a440b41ff83fe0eb6225844f08a611349298db883ff043400081ff24a6499c8d883ac927f016c127809c875b1cf400085c309a6494c028816f007e021c3c9889710120eb4696440d80ba104a1d6c03f07b210320ffc16f021a01a4028803f08ce11ac2319267010e1e3c3c88793114e22a444b8825102e20240ff8dd91bb6378c1a6893f1bad07fe028816f007e021c3c888a9102e1f243c788a70f06118c233809b012a01a40ff83d9040a38dc5ae840107fa19940018d2883ff11ac2338463075a01440b7803f010e1e4c44b88090f2222a43d28069000207fc17287d7a542046a0ffc05102de00fc0438793112e20248d7862322c635e2086c10d0f3207fc9248dd48f331cf4228844d0fad07fe0b781ff021a01a40288001007e1cf49299267010e1e5443f88511a561e646f08b97125e16a417285cd1b9e368412780b501391e66028816f007e021c025873d00d235646da873d223e1e5443f88510f2222a440b816f00d2014400087990b5230e42e48d5b049e4a445c083fd08ee33c26add1e91be60ff41f5841b1bd535663c888a90f4a05bc03480510002002408b81eb025a36f46ac80b51ab534ae39e86eb0dc638f431f8ceb172e33bc34882e519e237b41278b8180b6082c406c28501390fee05a81b083ff04340348051007e1cf404a809b089607fc7148e2102e2447c2348e2324ce2254043878f0f22229c4548783102e0ef400183fb252637a21fdc54b04163584108841d00cd0ef695683fd1bd210742a58d6083ff112c086806900a2000401f873d02de34ac93380870f221e54454887f102e2144696911f077a07fc1fd8db50ea21cf43a787990b5211cc1fe8c7123d2152c22247999c8237d41fe854b083a35aa1fdc10d007e01a4695844b00a205bc933808707f634b4000879111521e943ca887f10a21cf41de81ff07c60f3c3cb885311021e4c44b87bd0ea21d341a280090016046c172879909a60f2430e81db03d60bf46de92890d3a0ccc23c85e519c91e660b7844b013602542d58df51c96083c278880c87f71e4445487c90f4a05bc0288db9235e0fec5c043bd82de112c6f085ab0b52134c2e285cd0f3236820ffc73d0f1e229c412844b00d235740ff8b8119de30e41de8ceb0e0e17d43488cf108fe193c329867319ce33cc0f590de97031e4445488170f4a05bc225808f012a01a40288db9235e0ff417284190836107408c8e351ada04b401c807a83ff1cf488f879510fe21443c888a9102e01a40ff91af05ca2d5c1dd8b8083ff05bc225809500d201442d581ff1c824ab46fa4d5d8f2222a43d2816f011e01a402880010012045c0f5812d1b7a35646adc333035d35663a8873d0e9a17946cf819319c934b61d68dd89a5705bc225809b012a014423284691c6e376412480870f1e1e4445388a90f061e943e4881716ba0ff400183fb1a5337b42a5820b1aca08440334b5d8492023c04a80510832106c20e8e2d1aca152c01c8ded251601f21d6c1eb1b85))) (q (ReplayFast.packedGroup 6 0x28412a8d8b048a0702095c00708ca0ab4003846b037e112c04a825500021cf4171812b003a083c18482450492373a184c0a104aa0702171c00708d606fc22580a104aa362412481c18382042a166c007241d09e602c91890256030413c809c8143001c00080a7014202ac6d78d6923363662157d1731b290ab68b98d9684f302cc05a8164847b45cc6cc4203800e000439e8d951bda46cc09541bf82e645cc6cd410d80aa0f6401f810b010e18743c786a7114e1ac4955410b807e01548e19162800f011c003406986422d02013d2632511001e0858027000e468c034409fa23e18fa003c0071c4a239c0038279000e37740f68027800e042c703400782160004003844b089e11343cc8e31004e46c4227854e804f1cf48d640078216001c8d1802700d307b48f040278216001c8d1834e800f042c3a6874f013e1b34034810d0372027c0df92411afe014401f8069004e042c3a6874f0d9a0434101816f010e1e4445487c90f4a042400342038e7a22547108de90d6a447c10140079bee370400341bf821a01a404f810b0e9a1d3c36682cc821b042c03485c90216016c910834e813f009c000809f04c20c6c0868e1b057e34aa086c10b037e043415741bf9c0611a431e82ae813f009c034873d013e490470d84691a51027e013809f047a01a439e8db50216009c04f810d055a0c24961410d88d2153a04fc10b00d21cf4701846906121352013c10b00d21cf437586e30e9a1d3c1d4809f0d9a009c8d1919d0c7e06e43b58dd0804f042c3a6874f013e1b3403481bf24821724013816f03722252013c09f037e49046bf806902161d343a786cd0b9204341ec8051007e1cf4043878f0f22229c4548825102e0b8c44a8de90d6a0c1c493847f004e388a171c09f037e49046bf8051007e021c3c888a90f921e94034810b0e9a1d3c36685c905c60b9400342e38e7a0fda0dfc10b013e01a43a6874f0d9a06fc166d19503731ad40dc41bf87521b8c375863f0e7a37443b58e0e813f04341ec80690e7a027c13086ab0d5e046e3248c38813f042c0868e1b00021cf404f816f124a170c2df84d30b8a155204fc3d90216014401f809f24f6021c3c888a90f4a1f2408d81bf05ca08f60f68dd4837f01a439e8b57000e194c3918b948237014401f810b24f6021c3c9889710121e4445487a503f201a400092430fad027e085811b013e36a411e8dd4813f046c0868051007e021c15692b104b64a0404f411b821637fc6f292b104b60b340df8e0a821b042c034873d0e9a1d3c086924105c6468c36685c9023605bc49288951bd2118c35a82039c461994676411b80d2042c086924105c6468c3a6874f0d9a17246bf8051007e1cf4043879111521e943e48403000e0b941de8894800f01a4028873d02362e4c003826d0405172639e84d5a4862e5a201c74d0e9e1b3439e8de507ef37dc1dec6b519e10b8e086809b000211ac17191a112490b8e086809b00024684232846b021a023c04d809507b2042c0348051007e0ef493d80870f1e1e4404f88a71152187441287a50d4e4acc358848308fe10641718e411c5210741728d6b023204b403d42e387b201a439e85c911ce389c711841b05c6387a1dec46508d6043492083d9021601a4028803f0e7a37a46fa8de51bde08fc1a680870f22188445484d5102e37cc1fe841b1bd60b8e1f88c38821b042c034874d0e9e0b8c366810d02de22540dc86b5069d06e639e8cf0821b042c17183bd01360144000803f010e06e43c988970f7a043418d919d0556479c8f0410d82160b8c1de810d03710ef63c2919c8373042c04d809505c63734107802100a200fc043878f114e20941a783bd037246521dec3d90e7a105420c847f0d6a3802171c10b08d60b8c0b892c685c7042c1de81f905c647e41218dd085c70ef4000809b05c60c5c18e846502160fdc20189bb1bb5100e028803f010e1e4c44b88090f2222a440b8069069a458c201861d23e607f417343f7813647b46fd43bd85c6042c02883bd07ee08f48fb43f782160d3a1dec09b012a000418b831d1b9a082c1088465007e021c3c9889710120d3c8f9861d03da458c6ed434f9b763742171c46b02164b1c232809b0216043471581bf8d1e0f64085806900a200fc39e87351b524a5c043834d0f22027c31088a90c3a136426a88170d4e100c1fe85f50ce619a443a8c391172194c44c871d19e5043608588e71c55042e000810d24820944085844b037e0d3c8b4927722d60ef444a845905c50ef68b5806900021cf469682e51c7223946e2434f837e112c22a845b05c71cf47238e3f1afa16fa0dfc44b0e7a113c229844d0f3236e42df863d1afa38da085c10b021a34940df41ff810e2d743c841bf82163894034873d1b6a042c13c810c82170434128806900a2000439e82e303fe05bc30f918d016a249404e85c309f6015c02e88e51c423584711810b037d07fe0ff810d000209448d041ff85c60434128806900021cf41fb83bd1c360d3c44a8e291c42447c6e281ff1c450d3e128924100d2000439e8d2d0b8616fc1a78d7d1a5e0b945c888e50cca371471b4d2f89f637b2696c73d1c7637d4728911f05ca4a6c72043bd80a200fc171810d04a20fdc8d58087248201a439e8d5b1ab20ef21fbc2e3021a49040348051000200fc39e83d91aba34bc6bf80870f22) (q (ReplayFast.packedGroup 6 0x12663f784988f2f1fbc44147958fde21523c9c7ef10591e4642988808f1f21fc428473591521cd23c2c8a910011d2e45b874a8eeb22d43a54771915a1d2a3b7c8ab0e951db6459874a8ed722c43a546e191221b822c3c84d0b0d12664178498801b1dd400647698ede003239ac76d00191c8e3b4800c8d371ce491c46638b32450a330c70f22ad18f602d9126881f0174207408180ae020203ec05700f9104602e8410882b017420a420f80b6083a104c05b0411082e02d820a841b016c10645698e7a15a22b5c73d0ad515b639e856c8acf1cf42b3407b80ae01ea03cc05700f101fe02b807e824b0164092412380b2048a094c059025115be39e856e8c430fd4095461f80b648b22e4c00123c5171e1ad910c8b4b00046a74555800235322a8c0011a95153e0008d468a9700046a244d9800234ea26bc0011a7113560008d3289070004698441780023482209c1772301100e44687d287ef02c402b807b00f206c418f81ae877b1d9486943ad82ee03ba1a7c68d04610856029816f05ca085408a431f8eca4352185c68d087d0c262d2926106190b9e2ed85dd0eb1085610a820684f316fc2e084a30ad908563e687a6840b1cf4677927d175d07063f7881a825748f46db8068821b1e0c45387a280db007c1d24069a2e602a404181c105ca0814034806d2482000439e874f1a7e0854086812b168209ac1188a328257000493585bc821b01b40958013021908560008d3f1a921d343a78d510d9a09e2086d241021a02c402b80011a7e1cf43a7825f1a7208c410980791466068488285bc8257097c095410d800234fc6a487510e7a1d3c1198d31042a28e451984450219081610281c1000235248ef8d50840b081403642e382ee0272156c00106663502102c2510c6a377a0e0c06d2482001a034c0830e9a07041a0806d248201a47028dad1bde0c846e4406980da07043a683412482000469f806924d608120e0c083010a01b40e09241000235448ef8d3c838301b412881c108d649420e0c1c1055a388a170d1ef040d070603692410002070469e42cd80b64382157c25b0d5d0ab66d38e290aa61d343a8873d1c4a17941d64279800234f46a582e50cca2eb211ec0011a6d08160008d511a7a34dc33282e51a4d01b60368203837200048f28d3a8373000469f40878f2a021a034c0010e7a34f469f8d370b7a0b94034410d87f228b2036c06d0122025c0b3810d1b22365c6c48055008209240dc92af1b3a152c10584591b0e3554108802f040602840528d98840710746cc41b984c64992086c083000235240368177030a04342a58051000234ec6988d4f1a9634dc0148d390082092422b841d03710436036818502ee04341d4820303830b940e042038e9a1d442f2873d1be2368c6b883ad1be907063a687510bca000439e85bd1a9e352c69b85cd171906fe0008d50821b01b404c9253030a04320dcc02f239101b603680a9800234d2036c06d010700046a1406d80a201b4041805b049e082c108854b02de00046a480011aa2116469d80410151043637186eb0c7e000439e8d3b1aa2351c2de876a80db000469a8083021a11a4000806d1a8504361278b810d5501b6028806d0106016c127820b0422152c8dd8db300023524054c0011a76352c69c8d31049200bc20e80a50143493c033406d8142364403681be814301b44924083800e020c95780010e7a1bac3718d3b1a8635246a882e50cca2e442de91b10c7e1dc46a34083a4a6000469a846b000202140418d4e810b00046a44083800e154c00082e705ca350a014c0011a6e02b46a540079a7a00060e080290002097418d82bf000e4832014c007241e00a40038001007e1cf4050805d223e0814920810d040602a40418085037e118c2e18ba90826134c1a28355083245cc2768d8d1b2a36746b383af1b32201487b81b881531cf488f800701520aba0dcc3d90d6a11fa054c007000200fc8b98d8d23523674054845d010e1e3c3c98797114e225c4298825101222040dc8ba9003e0d141aa8d9307aa49c20dcc0071b3a11746c680a90e9a1d3c2318d990d9a366c34d81b88407119470d40a1814208149209173040502860508e1b040b00a48b98007251902860149173014104ae31a81e0821b49ec18f8de48143001c23581bf014211a4225808f01360254000803f1b1a365c6cc8d9b1b2a08fc02a810d02160f6404384190836107430e878f1b26355435388a7007201f435888250422120c93791f30b8a361418e81b48053001c907812b00021d4439e874f005207049208251040a080c02e8413082e484c71741c1a2e60702102c7510e7a09e2101c007255d00a60148007047900a60958007055a080c0df8205248249d40144205800e0ab410181bf0256499c0144203813602540038d8f000208146e284630406199471b4029a2e602ac225809b012a001c6c7803f0e7a36546ce911f23f6365c2a5820b00aa361c6aa8211010e00a420e91c700cd0ab6095917307b202ac225808f0136001c6c7803f0e6a348c6ce824d038249048d48d8b23f6198c3308463037e366c043878f0f261e54453889710fe209440487ed10a2154418585a90b560b6c17085c709b2135c87141c1800e489a095c2cd04aa494400381c1025608f20e0c00708d20aba095c00708ca0ab48b9812b2482001c23581bf0896) (ReplayFast.packedGroup 6 0x145c3ba876b0fda364a885c3f90ccd44161fc8556a203146487dc48b0965438602e80590b16438287cc6d3096543de38582b4a1cf122428384b2a1c7005c00780e8a1c312742b650c98eae0582315c62b0ded431e34382329117222c3b649018eda1e9430648e192022382835c23301260224147477f8e0a1dfa7a1c7e30fb5240617e89008eff0ad438e877f11493ce602e8059094615b2728c77d0965393638787329c97005c04880ee9c9304e40978f389c8f1dec3b64d9f9b3e1daa722cdcd0961390e37c871d1136390643187710dae183a71fc1371e8538f612b81c303c138ee01c807c9c731d340e5c1c903961bda5d6c353175938de31183b29c6b02d4719c179013938c605a817b013938b623483ca9c57093c1044e2986660cb48354e27803e381c86280e89c4b19dc6f84e23a1ba1c7a710c5950a52126c89f46138bde184a70dc6f91c33433417a921a9aab35b433447c78d720ae63bd88a085630ac436a82b88803009420e8064840f1e0c031400b84a60a22002c4590cca091c052841d00ca1e0c3e387fd07fe1004002800b1aaa04441034e1790021dd270ac25d03bd382e066915e9c0f1804702c7150ded380e30d86890d160202700c17d018e03da6ffc4670795375e2308dd6852308b4059807c85170a44046828a9bf70cfc0ab87589bef166c03b81649beb094c18d4df393060bdc59e4df18bda183a6f6c4890a0212ca6f5c75f0eb137a63ae8de78b221d626f2c5911ab9378e2c884c89bc3128c2b44ddf8182048a6eec6e30eb1376e24e91589bb312742644dd786b60f1a1d3c75b0eb10e761ce8015074d37563b6877b0d79374601c843706aa0e7a6e7c6f30c3537363f687749b971d743ac4dc98ae617426e3c58b093a132a6b8c6711ae1371641988630c1a1b6c2584dc3893a133a6e0c7450e92013c0298d7c9b7f0e3c6dec49b099936ee3b285de9b731d842f44db78eda1f343354db58936132a6d9c3950c3536be3b087589b5b20d43f24dab8eca06ac19f4da98f621dd26d3c8570b9d368e3f688a30e3936864238d9f906a12ca6cdc259062d36663b187589b27227425986d30e39364623b8679085d363e07184ce9b1b17fc2fe80229ad315fc6b44d878f461dba6c2c51709620d9c224480d84fa20326adc5751ab5360e91183249b0306a40d1809c9aff03941534d7d84e208826bdd1db0f5535e690d871c9aeb1ef44244d6b80aa013c6b54d7180aa014c6b04d6d913a21e26b5c477085d35a6028804f1acf0bdc6b2c1950289358e44e871c9ac317bc3354d5d8eca1d626adc48b0ab9356612c92029aab015422c88049aa3015c058809c9a9f16342b64d4d86a60fac1e24d4b807201ea6a4c40d0d660d540db4d478b2a05922dbc5b70946159a6a2c17d018e048a6a1c68d088d179e047808d0d5517862f387550bc1350606681229a7f05f40774d3d894616242d685669a7703040ba814b024522a61a984fb115134e60528031084e019a69bc177066206d269ac05702c534ce2cc875885930af41648d3186be0d7437b4d2f80a609148c842e180a6091417282e09a5b164c21f4d2b90aa0e7a694c3390eb1349e24d84c89a4b0cd43ac4d23852e0a8a690c28d0ec60cfa5d6c3ed078d2e463658758970306140774b41a27a0c8a4ddc4532495249e12a8288924b0954362828c91cf025c0d748e58d0a1d6245cc5970eb122de3438234916b1a1487448ab830e22aa459c0e901860a8a458c52b09364562457c0f1003e0f12456c855074522ae13091049153119c1e248a7884e019244fc5970995225e31983cc912b0234045831691230b4c18d488d80420e82441c80525552206045831a90ff11a443dc353078d217642e80ee90eb0d1c1d8487383064602438c7fb0e9521b633b877090cf0d4c1f683a290cb443c309485d81920a9242dc74b0ff60c9242ac35906ae1bda41cc1371071214e42080f090a3122c1b684b0909b13c41f783ca90971cc432e43f7806e05541fb48418e2e0b4241cc0bb0429028602780a0892f028c8e44495892a125a085c455021520be1ad9116842b091410a482d80a648ea411c0ab1b552086228926e860f015418345bd800216f240fd1a323c1206e39e910a8cd71cdc33546698e6e19a2333c7370ccd156e39c855a8aaf1ce42ab46118df61842309c6fb0c250456028811480cf013c033411780a2045a1d8c0430761018e027806287ff01541ff43af80860eba1dac04307690ece02183b28233014408c41db8082076a1fec05507f9100602a840080cb013c03244b58dfa12d225cc6fd097112de37e84b689671bf4259420780a6081a38fc6f90e3d0ba639d82e88abb1ce42ae45598e721562176c73b05d90bae39d82ea8e4b1be439244b18dfa12c240bd0c9218d185637d86148c1b1bec306460f8df6183a40ac89f10e1204e44f88408fbb227c3ee4811913e21923b8c8af0ee12026457881e8fa322bc3e847ad915e1eb23b4c8970ed11e6e44b879a900b229c93f4723914e1c8a3fec8a710291fee3fe87fa8fd31ff43f447d58ffa1f523e2c7fd0f891ece3fe87b28f431ff43d0480190ba216a3f7c85d10951fb642e88388faf217441147d390ba204a3d8c85d0f611f36446887a8f93223443947bd911a20823d3c88d10211e9644688668dc322e437047a3917221d23ccc8b910d9))))) (q (q (q (ReplayFast.packedGroup 6 0x44d46ad53399b4612e299bc51709714cd61408236a667025c0da533190b21c92997c69119714cb61b89122a65714ec2ef53299b4612c2993c38b0c354c966c190cca6470e6430d532182ea027298fc28325b536de39b8db6a63b19dc3a5531b8cde343298cc24f051d4c4e44d871ca5631bec95852f1832a050a616c5150a2e140461652b18e6e19c42f78db6a513346433b8d08a507096c35552038b0a480a926c525249934be0b78d2e85c305bc17043f78e9e0fda92ec24524b9042e055810aa4db19c4978514d85e6453269bc0b51a6d44062ba9100a44f19c49134e3788ba38da453c0a5114d38d61298e349ad719e46b5482d848a20b2410c0ad10410c1e22a8306a33f16448cf51f3889a49b22dfc1810b7d04960c081249bdb166c9444d9d8ec64a0a6cbc17701e1184e33886129b2b19bc8f94d8b8af637b269fc0c71a7d206e000881a9b13014439e80551b2e447c6ca80531b1649046c492b11b3a1bac3719312a62f1cf4094801f024e0264359817f00d143b637c90eca5a318bc96851b58eba46d298ac43904564c5403e8013002a082404d8410a62b0234047820900421042989c6230c7e24e2988c46709d23532987c4770b9d4c3639c892c8efb1df4867530b8a6a177a984c1ab2439241e29d8537120e0dcc48253078a561322982c53526094c0e98191f2a60b12746f1530390ee221c35c530183a219fc6f852ff84a2079297ec1d10cfe07cc6f887c190c61f0297dc6770c1935b66b6871ca5f31b7c25852f78d7a0ae439252d786664b5a92bc1bd24ad37ce6f982ef05e6266a97ac2ef05e62672979c9e905e62e2a7cbc5751f2d4bc61b98612a5df31fc97786790cee31f2977cc7f1a0e19f46434c7f8cde19cc3388c7ea57729f433d8cba9f2f160c2c089c49c7f4aec71f8f96a5db164426552eb8e2e1c541e452e9988a1a446254953988a0dbc642431589ea0c524a8c95112b20dcc4a952e78b124b9624e8568a5c706046ef52e1814a114c050514d8af2453296fc6f710aa4b763018022a5b71d8c366526d8692106c1fe50058c6649b231ec1c30c79033e067856522bd3fde7fb81ed200946de0bb80b1236d16fe23185bea5b30a24343828ea5af02d40d781b505120a3c96ac59525a71d8494f46a7817e0af407746a58d4a026c35352d18dca1bac378915504a20782967c03900f14b36283850d0a2632a2965c1b11aba06ba964c67d0c1948e638085ed24721c7a963c59b02c94b1616c92c3852e0a9a960c597099d3c161e88f04a57f15d424584b0a57b226c2ba848b25793a4e0f48e928ef31de43924e179c2e174a092c56302494af641984b0a57704e40978f3aa57307a419452b78d1243a295ac27105ea0ca2802c1eb20090436019810ca5671bc426752af8cea35e2956c71d0fa71f4c1f352ab8b2e126c26752a99d363a7c1e88e9c9d6b3adc75a83d11d751dde450872489031ddc24052a583fa4302951c77d0e4946168c28068a54307a4767529f8d0e1d6294ec6870cbd3bf677e84211cc54a6e2ba90faa53307a47664fe59fca0f647f3500d83d6403294bc71d0dc2226294ac5ef0ce2183a3e9c7d311454a4e32f865d0bf6186a24bc051092d4a462f6860ca51f40ac0f59056a51b165c6da528b87aa423a2dfc5630b7d4a263468077089107fe0ff83fc912716644494e7b8b161d6272bce571cd2394c0988e669caf4a2472b81371cf54a2609c812f1ca94a1e8458ed6a50b15ec2e851d58cfe475226dc48909b54a0e1418342a1170f641ef908aa5031a2c3ac527f891212c281cc27306513fde7fb81ef207149f60f481eb1da149ee2c78758a4f30394154527783da07ac80052758d1649ce6e782a2a4cb1bc437a81cc821b02940b881370aa6229c0869264a4e3163c0b2481987fa0ddc4018818a4df44441e3526d88d20f1a935c099011e06d2934c08f011a1aba207c355081d499605d8137022d498e8aa81dea4c302c40a68078a4b70d8c37b52578486076a929c1511bbd49461cd861aa49b066c925cd830e494926060915e9b03360490e52438eda1f3433348498f9a212291dc1e10032027291cc89b10c61832421c843028948b624d92298e2e1bda90dc67d2435489e1b892218bde183290ec5950bc9486e1b7860c9c3b387413086a6a4270dc46e2520385f2480a907c757241b05840af803700f9480e340806123f71db43de8432a3f31c5c27e51f78536037c15351f38d2217d433351f18d1a01dc11951ef87020e4c011406d802201b28f4c67f05ea07441358224a3cf00e404051e39d6240fc1ea9040a3c340cc82186652095477e41e84dca1cf160c06a90e6a3af0dc40258ed4a3ab074430a51d381a212ca8e7c5331c99473602e80590b1e15aa8e4c28d0685471e37a82a4a38b06c419f51c39c2e17428dac5311c9946ae2c991aaa367226c38f51b18fda12c28d7c6830eb146b62cd8444a3571a1489f51a98b0a15e448651a380ae016c11a51a180ae016c3458234a33f14d4264519d80ae016c14190c6a3371d5c119519580ae01642cc80e502c5443602b805922194646382871ea31316442948db4a2db11648b5c69d0f2248428b4cf7902623c3a8abc0950122017402c8f390b8215aa8a1c705227944fe02e8057088944f637c921ca24f17bc3075117913a1c7a886c595035605826c9c57b0df2) (q (ReplayFast.packedGroup 6 0x5246678869b19b5523e2bd8a74a91b1a141d3548b8bde19a2a44c737221e4882111c22310bf1f5443547a18f42217aa43c273156552162fa87090d22520e0ec86269027204c26e525b88ca496c35948499092199a9d1c4b726ae488263ed3a318f952060e88a48a8ff34c41e6547d86e64f82a3dc27325ed51e606580f2a8ef09cc520547587ea51ce25283b706c9369e2b98da70aad51c617a819b27661d2aa37c463081951b613686b8a8d7129437b546988ee519e13692f6a8cb20cc8bb84b2a8c70fd421f546187ea0d9c21f545f85aa452aa2ed1350ab1470e0cd91c2a8b70384153513b86da11cc28a913b257d223e400888ea89f513c01c816284ef12442d08276a76b11cc9da545984e61ae2442c2710d711e663cc888498ef160463b54578d2233eaa2ac7371a39514e2318410a46b1c0c6d191228f971cdc3b8476983761da43e59234a83b066c19453c9a7925072a28c48b07f214541b68473096210b43dec7bd106d513e0af8163016201f2a26c48b21a1512e0098021073d5076a0e857d0ae63142a0ecc530aee3262702c5fb1c094ca639b941c94cb4ca4339867514c94ca663a8681153d35566aa871ea5774aec337867514fd1b5636f86d52651327639c87371939512688f84fca88b32ac2908c28a66f149465552a3a54612d2654c675279d30b613583229857118c2e04c21985630b46109444987715ec99b4c2b995230ac61d4ca9992632a42878c249857141428d8c2a987730ec2818cd0a88f411c76d81ed20d1511664a8509184d510e3828701165d51062fa86910cd150fe0728599287b133ca1dc6f5054d50e60bc815e951b143454654378a26149c6154d3580b234d2a1ac7050e062b6aa19c1b502c150c604d808f051950be9b5840ca85b057c0b180b1036950ae3b7913521a15066a0c86730cea29c2a0ccab70d02322a9add4190cea19bc55d4a6da6b619cc33a866f14d94ed629193b4956b2ad4339867514dd2ad655a8681191150a633a866f1449509e34183a6a84b17fc2fd926ea847121c2645421893614b4264541f82121572a0ec73919dd4f3e39c93cea8371dc43f98328a833346c33d8ab6a6b74d6c64386811565505e2bf857d139550561aa8414a6b719e433d8a6a908f126c9ad48139026211a683cd070cf619dc55354138e0a2cca683cd070cfe2acaa08c03700f127be2bf857313dd4bc62bf92f0a81f12442ab535b8a5a4d6aa06c7150c061bdaa05c037281302cc03c4ce3a812338c2bc89faa81315cc2bf89f0a80f012c08354038de21b9ca01540588e6173a4cfc99f0ae62682a01c1dd0c7d500637c8d78a7ff0d9c71153fda1ba1c729fdc03b07414fe60308d64a7ef1c0464253f586ce184a9f9c7130ded4fc6338867512b14f1633893c4a28f1ec48a34c7998f227342be89fa98f316142bf8c7898e731cc2be857f13914fbe9f78bc70b0a26829f7c57d0afe2662639cc730b0a27d29f6d3ed18f616144fe53ed8afa15fc4e753eb99ea15f464153e9994215dc62e53e7a7b2082253aca750ae629da98fc687263d4f969f285730af227529f2cc990afe274a711c6711c4648829f1c67f0ee14f868d89220a7bf0dc491391b1a36221a2664c48919914f5e2c193d6a6ef4ddc38e53dd8aea160463453dba73e10329ecc5ff0c35391633e83731c894f5e2ba857b13d54f562ba858118e14f4e40887f4a7a31c046bc53cf891639129e6c3731b894f2e0e890dea79315d42c0857b18cd4f1e0588078a78b19d452653c38b26177a9e0c1f91ac14e1e9c38868a77f16043b653b98756143c9dc53bd8af625ca9dcd3b90e394eee3cc8898a77322843e48624a76f17b438090dea76b066c70b53b38ff648c29d8c4a323f14ebe05a88e70511391637e8e44a75b017c0a4483b90761e8408353ab90761e8408053a98e260efc27e53a7832248c29d2c7010e3d496e1b0925aa74719c49d1539f8136023c9cf4c7d98fa19fc33e8a6a98fb2a9c3408c7ca74719d43398a66a743121c259539f85124e0a9cec4650c7d4e6e86c8222a733186c327839ea72f4e5c9cc89c10afa27529ccc57f0b0a314a9cbc5810af6160c4e3539593ba161462d5393978616144cd5391832a216a9c7c26304614e36339867118e54e2e339867119014e26339867113914e1e3f684b8a70b0d8c302538388ca1b329c0c05f046d4dfe33e92389b9b373425c537d86b6118420850bf97e642fc5f451b3891646ca9bdd10f0c1d4de613086cca4871cdc2f7867124854dde44d8845217d4dd6386863ea6a702340479352a6e71c4c31f53718326268a18cc09906314dbe2e8885990b21c726c7c597072e363a69dcd3b0bc54db617e9324a6d702640775369803a007c107809b0d654d9e04b809926a5369e4228da6a6cb19dc9a75363871637b29b0c4a5004548fe91f871c9ac319c46b0535f86c61aca6c2c59b113620cc6c251b38e6e17d438087bf23654d76298935b8e1e13f29acc4b726af1fb4434535588ca096c9a950e5a1ca356a9a9c20f00421aca6b6c7011ada3652093c17d024d4d4623286aaa69f1dc49a6c89b0e494d2e3f684b6a69311e470b534790ee221c35b40a1814a0282610c50b0a4230829a2c4a70ded42de6798d17189e33741d585a1216d4d0e6e2889aa447488c38f53418ce22fd299fc0d50e414cf63b085e4a677) (ReplayFast.packedGroup 6 0x51142aa82d9258a03440a8856d04f2528c36a907ca05f015c01c913b0a8938665a781fd181532a617a8e1919520baa70cc6f9042250645d78ad317421cdca9b8e1899530bf40fe8b328ad7015c01c913b288a3744610821106ce38f4106802105320e7c15182a70b3635dc06881510aaa0b64105809701360f1c13c856b205e528c8a782f50daa330c68e8ca919e51b5699494a32a92121c36991f90da94ed62be93b4a4ef54a475292771fe950de2929436aa931be439295491135528ea4f94a2aa9320cc25887710cea32f282fc0cb0ded403e834900f0426417a6d2cd1d03fa2ed2610cc2100723694059807d086e04ac34186cb21d1551e38b9344aa8b28fc55e8ab715062a645588a2723670a5437c91b2aa7f0a9c859c0db0045369601c80571b4a44ec6e84da5aa7e185c610803900ae1a0c89d8da50b360e14aa086cd0e9a1d8485994d52a6b0a6414d8022a16700e41b38057052e348c9628a5b01a2036c01181cd058e455424392bc9b4b00e471d839f011a022c04780b124d20d4c18b86cd0eaa1d84aa290b31b4944ee1c3913a9b4b0e7c89083572a2e457c16c854514b63692859ce3b011a022c18b8069258a0544072856b2a421c5ca9a90b2aa8b01a413c81512589550e51f8aa5157a295ca0c873b05de54dc37c94431af154f614e953caa831b0c8ae8758857b0af437b508781320f1a7d8c4f309ce1bda6d2cfb10642417c6d29086aa7f185c61080390d06082c046825b00fa36cc36687610072082c046807d0b360964034809b175a025c10681c90c7a0d9c15182a701a205446bb82790ad60b6452d902f257a121c8fc9534a57b2af49518a8294b7296c95e5535954a2a642d08a8ea1672a945308a8f14e22ac423990b2aa5354d4a94553d853e008a8aed15d00d147ee68e8c4f28aa330c8fd8bb4984300e402b8c211ba20d5489d553b833654c62be90b698433084a96c3870072015c89dc0e520b142de23985d2984300e403b95310d060e7c010952d216e08c4610820f1b5e096403450b78d9604ac3ac4c21aa5a00e403b839f004208c43668e3d041e1d3404b809b0a8a00e403b839f06ae0d4c8908367227630842e0902f288e545c16c93c9258a548406886ff184242dc36ac6f90e3a1b5444d8833097232842d08c96a2771514962815104f247e4077507da88a44ea82cd1f7054e0a64011502fa05e41f40f49058aa730bbca0051fb8ce61bf4177847323f554de2bd857d18b91b5667f8cab19f6339468186d5236551463399450aa6b07bc0f48eb0aa670bf41779324aa631a0ca9886c5046154c6341825b055e083c04c84650042366c034839f0d8634caa97c717094e0a7c37b4daf8b2a36baa22d2bd0a3e5112a84d509174154b60ad92c5a58a0aa285bd0b71a055256627836d198550165e08bd106da2f7289dd4050e4a313c6798cc3192244ec68154059136228c4198801292a4afc6148c5d280a32aaa4acce518e252542e7552b8a2e2b0a95ecc4f19861454681514f9822301c5ee8bf3257a453a190d08720d20c847ee5529a06e49dc7635527a08e3b6c0f5900eaa4300eca90839eaa4b05643ac552380ee46b2a90c29710a9547e17782eca2472d845c5912316fd54763889518aa3716546e540c38186031437b5519853e0b426a1c59b1a85545e2c78566aa132d845b7950916fd545659a82fd176542ce1d590b2aa1311cca844cf983b233e2a89c4ab0ad1544633c9400aa1f1c7ca86c7030e02335aa85c679227954261b685152159541e03b8234aa0b0d5430d55038b2a3572a80c51d18714fa69ea93e8a263165427f8765226153fe0c485e8880b101488154fd888a10166a484052211296e28f852714b553ee28f8a82a9f3149c28f8c28a9ef0dc4a4454e99bb653a2a7ac48b0aea5172a79c51d189d309e613851d0a0e30ba613cc950a22309aa78cb8109f953be2f7921aa9db1c0c66d54eb8e0a2cd2a74c59507124564268849f29d21d4c224843f02aa44242f054e98b2a17a42ef815522121102a73c1f907ea19aaa72c3530791538e2f78666a9431194a5054e1a8861c72a6fc737197913762cf848909b94d9637d9364a9bb0d9c91c54db8a5e17a2a6cc52f1b71529ea5392bea9af16542f4545da8ba1dba409c57509121c2c40984dd021220fc0af91d39066474a42fc85f0449535616c82a2a9a70b5c19f54d196ba209aa67c75d0a7617a2a66c08f0b85532ea6585750aee316aa65cc9f0b0231baa64c48b09223252a63c599099553162898ccca9871d8c8968342a8571cdc2bb942aa9831c4c37b92dd8c024b72a5fc685071210faa5ed40d0045508e1b39422a9770e0c26754b98e264b7a3ddc7930f754f2e2f7867127951dde3bb860ea3bf477c44c51278ce2449aa5bc52b1b6945de8bb8720a96b1a1422454b3894a18049f954b186e64e1c936522ba45611f2a57c7fd0f051dde3d28776a1bb074486e8724a95b19fc3388a7ca24f1c7486ed0dd224d52ae16c82a490271c2c40954a98fda4afa409c8130ab142f643587c52179529e9ab86128b4f021c3c785a6a94b0b5415154a399ca15d465552c780e64b1aa50c05d013938964088e24a8af515c680549f8af615cc650549d8212057aa4dc52d1b6952662cd948ca92f0dc462e549588e630e2a49c2711a0f0bd4a0e4aa99a0e19bc33a86711551))) (q (ReplayFast.packedGroup 6 0x8d471e922f0d0608dc2cd8419046a19041088e07235a0074a8986cb0d8a375c04c844b080e118c874915f1b36169426b92672376120c2a880a902e200bc050522f80fa21448d094332a9a44ec917554d80fa2144a1986830b32185c6548e06aa8710540345333811a4ccaaa0c17522bd54e679c952d00455426aa68c10aa0b40f40f58ed2a9fb1034034522fa8661a0c11a805b046e185c3658ca9245e1d62a61c5ff195151ae2528364a8671a0c11a82370c3609f42ff820ea2471c5ca35500fa4d21b32703c235046e09f410748518c82214269ac16502c2036c8074b91852e381a428cd35172213fc428807d0d06448ca1987611b5e1cf4a7e85dea247214410d868328661d848915433a88a2e42629c52518a54f6e0fe821ea73f16b46f04a8d951a2a8a5c8c6410d062e443b0821b00fa4f6c0db9103070a4e7c5d490e8a7b71a0c5c8876110a2086c891cdaf0e7a4f6c89153b380960f9a891c6830ec2550489186cca68b0e5422452bd8e761cdc5d74b91972234d6341885101ca34d489d84cf0de2186a89dc39b2275453e1c3849f099d448e365800b00d21d625c8c21b172230446618d030dfa15ec55e8d0328aa347433a9470a16f1c4c9a2500f80b2008a654c68329852e46654885100fa1a0c222821b0e4a19045c8885100fa448c14c8297041a550c85b818902ca0a842a2900ea16f228c40093b3216d448e71d9419043632a4392889b106619045c886f90d06516c2a282a70546036c16c95552246186ca8485fd0bfe1cec0118771229e0bd446c512381a238ec1b395212ad612e437f8b7f29be54e2883c089012250ca71dd5371956160463d4ca9843619046eb87251146200444d88330fc6214403e86831c760a4c379829905360a5c30d955d073200ecaa1910702c605940848189195242da71dc21b00ba1c9444d88330fc6214403e868328b6151415382a301a2036c16c85552a0a11241b3861706aa5574ab79569224655ac1778e3b090e1b7c37b82c7039a07e410582ed011a025c08494329c7738ec95e556b97fa30ec5ee5505aa0a17f42ff956aaadf1acc04c926b2adb457c0b0556b882a104408f9110a20f0d541b3839f0076516c154816302ca1bd414986e9021216fc0c4910709fa42dca8f9122aabb0174aae55058d0654149cc55698e7a55a2891cb7f174215ec8915569aa7a48a2aaad55503714ece9d988a4aacf15ec2e950b797fa2f045e89537216d2e46428821b00fa1a0c00590752a2601a45c842898112024c144555f816a06d208fc0db023e058aa89c6830d961d6439e8ba9081a0e142245495823e544a919c24f041548a62519228a3f31d649198160a0eb026caaf48518b321654a2288510436166c2cc858f0ae219048fc48518c82086c2b8858f0b32166c99486f90e4a226c419907528322144177934ea3f341d4a4a91f8aacb05f4078556384d607da8c3c097230d55861778a3e801722540054927a4d2249a8fccabd1922330c8fc8cf2aabf023c144421b80fa1a0c3b1821b0b2a06acaaf421b80fa086c3b186830b321d64ab0955e914f00c445355618e7a1bac6d9955700d20cc48f5d1eb0371557e3ac86eb23ea186a52dc04b1de11dce0bf915e84371d8c03e868325b61dcc3ac85450aaa120c26b8a5b0436085c0dc800704fe082a8fac16102ca01648c180c123ea00ec034955d86aa008a3b9c77302ae51461538d7985360a5c1d6477380fa1d8c6bc8d23067e0d0c13f87729af30b4c341858f0b3615c496d8641288a514437c8d78aaaf10542fe9504a8a3330ca288d02a987004c0109398a5b70a0c11b407d8d06015c03e87632aba555c0d58daf261243cc2a085b50b6644b4a61834125b60b4c130831aaabb1a0c2cc80e5242a1d62aabc07d0d06555c2cd815b054e1bd437486f305360a5c30d854500720e7c1a994f101e55256a4a8c90aab7076462254519a3a313c648945119e5556693492daaa8b09641074d79a8324ca4a21871d113620cc428954505e235e2aabc6830ec61d64375923d0c363744034832b03723744aaad1eb00d121465bf8b9716c221445b751838042007439e915f23060264aa9cba900d15546168818301e10c863658320985b0bd461654cd81165332615cc2b0ad9553e6eb945309f936966d28abcaa9b2ed417e8b36aa53457c0af407d8d0601f430d85ff0de654a402b953fa8b654faaa5c6f9269d501614b9228a7a3102421f514f94ae302c5ee8c11169e301c17886750dfa4f4283ad405229d41ce767907307aa41d2a96c58f0956047ca969549a8a615b2a96c58f2a2e15a4208811f22213326a648cc9193d54a603e8683255f17f430d51fb823a15a28fcc2f50d024f3a03ec64100f941f617882f5169d308638a953d0ded09e617e8bae80fb308410880390d0609e405986cb00fa10dc09590e884f31a0ca968dd104f216543b095410d9940be1a9926e8ad70d4ca9a427980ae00e489d9445184209e45ee8c11180e2d3c5fe8c0b0dfa15ec380873b05e24aba13cc057007244eca228c210ad640bc2aa900f0c2e0d9c3418279070a54d415380d101b6008c16c81cd058e45542438e3b189e36940258ec29c771c9495188a519561fec36ac19b246109e6a22900f1ba2084401c836700be38ec1cf808b011e49a41a983570d9a1d5413c8d03192254dc8fd427985ea) (q (ReplayFast.packedGroup 6 0x1cf42c48758a4871bec92151698d1a43a2863c06108653e3e02b805b218d3de614b94a49ed345a47b44f3d9e7a3e3c09b8f78abf7024c0488316a83715fc179873b032a506a79fc1371e7d57e68d082889d7f16242b64eaf9d5e199475f55f7898a0e8aafad2471ce90e9e34383a6a567165c1ca92b31b65573e39b86730b0a1dc24c1d5cf131215ec4c155cf8afe160c5b94d4f803e12a46a795cf0acd2f4e5e9857f13354ff69fe9220971b57d45c6857f130d57d62bc857313112fae4f9857f19c9267e4cf857f0af22faaaf9c57d0b0a2622928c68b24a1338611a80b300f527be4f789f70af23382af8c7370cde5002af7c2f90afe1dc2af6c373244157ae33b86b8abd314bcaf3c5ad0bbd178e0d585e28933126400655e5a2fe18328c9d1930ffd578e2f68900a91319c4a444d838e0a360a652c525194957860fe82ecabbf4dcc1df865ea9071c24a414d558bea1a446aa538f85de0bf4860832303f24e3aaeec2732bb70bf4877c73b05de43baaecc0c929e1575e12e81c583be071415155d583a24a52ae9c25d24c5157e1b0855f0d654b8e6a792e30acd4f6e17893daaba30efca7855c99b8a4c4a165c6f70c7e455416555819d560f6c80f488d80262232165c25d0596077a988c2f506450afe12e82bf24c54c1e90f927f85320a8a933c0d1258947462cb8395099138c69338022901f11ac71843e587ca203c95f512f83b25602812d12f204a114c80f512f889e11748164e7b8e7a39ea882c7030b4244927c0d55306aa01a27bdd2270a364ff27bbd1890b2214a47b7c03b09913dae93f8489225d3a1e24891048f6b11ac3da4e838b32133a73ec49b260d39de09c812f1e552d5e204836496a307f45a883f916ad39d60b580ad241539b612d820e9cd71c240ec95748f03430417e87809ccf165c2684d6f8dbe137a41cc6fd0b061dc23dbc7b71e211ee67918f7702623e023dbcf6b02623dea0dec1bd10710ae615c86bc8f6b0984355479b8b2217a20fdc1e503c20b1c8aa413f80360e8206cc18901b21d942c884c50bd104560e5820881b306243b285910bd20454051813f005a12b42e2831d03f6462402787b526225594ae691dd01721edc0b4819f0f721e6c06c47b79d0e3a047458043089e0b041628e831cfa05ac124916e8f6b06243b285910bc907ee07c8115831204fc3b285910bd214d46b7804b0b2204fc8c481890eca17a429a8d6f0bca171473b93111cea113c02180a3009e0c74ab291dd1cce007405c8169033e1edc3da919923a2201408a81fb00c600bc73541fb847208440fd8e6c9adf017c2db89be881f118c20744d5a62e02a209fc1890eca16442f485350a6e04fc62781890eca16442f485e526221314294813102725594733413f827206243b285910bd2131426a875903121d942c885e9098a14a409c813f028204c47b78d6f0eca16442f485292b921c1438182d3162d572633687650b2217a427f94009ee30044ae44d6faaca35ba733cf711eea0f6473342eb852a0baa7b7d5651edd39b61048e6cab9f060409155cd830a03d2ae5c05300a23cb2ae4c01f0741571e3ae85e884af070c12b81deab8b562c0f280cb012e03baa16d42d2b8705dc0af5565818e5592ae0c46106b60f32adfd5bf17fa064c4d655bf833606444fe55bd84aa0d4435655bba5a2186a425c3f11095514e1aa9452ab73117c22985ceab6f010415b55b58d6e47cca5f55b38ea608c2ad8c687046156be05f80f2ab5b097c0f255ab8b5e177aad4c51f2afd569e13186bc9b9316846e455a58b221d8498555a38b06035425c4e438cee1bec72186d10d9e4deaad0c0e52295567e39e858f074d20ee41d84b8954703946e34a81950214645514a778a4a147c53b559d8b2e1122acdc31106755666169914aab2f0bcc3b8559585a6348aac9c2832b231d8c1a04d65852a15fc1798d6505fa1eac8ed82eaa2731cf489c534f8df2161417b934ea68f4d1c3335449a212512270bc2f31c2d3426684867d1911563e0ba8122ab1b1a14346828aa31705e48c5558ba2aa078a22ac455069a0eba092c0c702494b962c592e4901f20cc407558985fe0c8aac3c57d0ee156160fe866aa61f15f49875583821e1a6aac0c2950565443e88792c885730ae438f557f8b065002abeceb10c463b5aabdc0ab015a0412abcc2930dc155de2448e519ca21c72abac29505fa0acaab9c6f709760a9aa71c1cb041d4bc617b92f0a657164c995525d82de497208fc58f023d350e03b8d42a99f164ca6754bf8ce2538aa45c67129154f962cb94bea6131d9498453d7a7ae4f92991c68d2645488633892209b671a246d94d6b8afa35aa9cfc589273d52562c794949bb3162c6ec516d817e365a713c0211c4d110e02a916c8883110c3ab8440a7c71bec9f14e418df63902ab8c28104f60272ab7c5770ed555ae01d912101d155360c89136aa8f09cc877553980760e7a6c1cd830e3d44de2bc848b01aa12cc89b914c9c6309547185517832a15fc2e84d19aa2e346433c8c88aa2f19bc3398c8caa2708dc11a827b041d4cd60359334a867025c04c86aaa20f016402b9106a79f015c02e8446a4cf54f4aa3522f85fa0c8a486c5750b022432050c58f014146ee2ba93ce90a3163ca9c45b78356351a10dc48b096d0286a8b856d0b6e060404e407d8d0601f410d88510c82) (ReplayFast.packedGroup 6 0x33ac3208cf118721c1458e870319961c6c949862b0cda1a2463884752b2a51ec5f9462b8a3618ac24d8ca08c5713fc28d8de31941046e6728705163a0a5c497870119d61c0c66586ff0c5633c435186a119de3c5478b8ca10a3e1c9444d88630c82339c913811a9e2f14a424d91891eee378c06f92df23da3e0278ac7051a462c72315c6b10e0a2c7414b870319961a3c37c85e719de19bc3158c391e2a0b4c5f982730d72221c444889d0e4a147c65088b11c4231c44f989872b9d3c563808ceb0c6a1bfc3818ccb0e0a2c743808ceb125e14bc1df86d105a222ac27e85e10936328432292590a3e339c823906903d21dda315c5270cde1c046758705163a1c0c665868f0e4a22843bd86b90c560b4c1398bf28c57098c14b8635288e48f43154f1386aa1aca4c3c2f705de261a42cc58310b1369e13893108c57139c3154cd18b0626d242cc0d51b3d173e2b98da70b9e1b4c42c4c93a59a334428f85251925329628f8ca49e231d4c19e4cd1a59a3344966851919293c3e67a86771a013c360c0915e9e170a0c19e4e85a15a0f7c77b4e678e9e186a729c49b23a138ce1c3839b098e4162717c29b01b60a9a6d0c2f90d0201842c2939a9aa719bca204d4d8712399a474c68b0c35213624483730b0212c2415c2f527c5208607382a690171d4c21f47cf8e721bf4a7a47a98d1a548a3c8c6f30dca0b423c4ce851f3e07ac7cc46a988a205cc402469d84c238ca279c4372829000e22880a5083a154c08b87a9234a07043c483fd00060192183c75502c90aee18394031aa6353478896110e260aec79184e722aa487c6a6961485770aec2798e52860f0c1c78a44f389e63c3a31cc35307890aee15d83078f22394a15dcf1505763534788863b2c210aee15d8e530d520c1c789805b1c5e2132183cf1d2c52394c79086391e3e458c405917d060e3c44121925702160aac8ba43079e3a58a47298f210c723c7c8b1880716ba0aec354923b1c5e3c9c02c82470cca0c1c785810b022223a231cc2bb0d520174717962485773c746a987cf0eae1a746a68f1125a23684410863928760aec37b482184ae08d234ed629013624941468f271e421ac483a96210d521a747888f17058a03ba34ece5307b2112c1258f1706660cac7868f1902d6042c78f84631e4a208434e882a8f9f026c6a987cf051a41d4364962a8f9f112c04d8e53007e588435482112c5a1b2496c82291e263c3c02981bb1e2e43f41958f0d02ca3c64053816b048a48443e7882d2c3158b604d8d530eb21b2c147962b9a4a3c5ab14d6250c3a5842b13c56322bd500eb10940290eb113c1e88874ac23584497f44f381fe3c340f780b51e290af607880ef09ce13cc15e523b84be18d491d560d86a6583215dc2bb1e2d58966a68f10ac471e3c2d5562181920a9ab0dc6b3082216342b454038d5203c2973c29d2806503278dc453049a4702354c6a91ca538de3c9847c8d531aa4426c84d1e213536729884d83d63c3a3c0c2ef0f011aa6729884d1e4e3c3c0f786a91e2921364268f2301fe3532426c84d1a9b05dc786484d812e354c78b884d1e220b140f2962103be18e42739154909b0264b0d8f170e62353478e80a702ce00fc0c18f19049a05f47858051010e1e3c8e091bd030a213471b84d325ce0f3c1f88f1b076138de0258e36a5cf3c9478581670132150c2a085c525ce16a42a98f1f0d6610341aa849f258135361f784f11a9a0f142a1854106ba1644267484d8c3a188c4268f1c8d53026404b86c50c6a1aa207bc18301ed58860ef801d01e50ffe226834907fd4966130833124b1587e130900508d2006c04e561d8192417ab0dc4531e4158660918f0aac2f014c12291c0ac2b3c5c1628f10ac2706140784f1b868e3c6ab08c2c51e2d157e231855ea2eb45d478b479183de3c3a34ec7910d3945d6b088f0d075a031c785816f22ea3c62b08c1691a7e3c2a318c623068e11741da462b8c6218aab07c6450d164a4ab06c3ed200942b6b068ef107b242b2b06c3d107aa3c0ab05c9c918d231545e4954d16c958265008cb5174e44dc6734ca38a3e149465151fb980e2eac17e8b2e89df2cb460282fd174d139627784e50ded400e52b8ffd944e0bf451f46298bda18a2540ca7715013fee2c791fa9953166c21f423b84763fec11f8ffc847708ec1229002874b00840e38ca90749581e31f865a9b4338f411a49d18de60a8414c829b06ca00f40114557891636842ab49b3ac0e274428e89b2ac0f144428389b0ac0b2c2c5bf82fd17b9580e5c58b1705fa2fa2b00cbc105ee0bbc4bf55ff8e762d820a0c14123d150ae14a8b60a3530bd417b894ea267004c01083a2a18319cca154ec189364fca71fc4030441379e23b85d29a6b122428284b292471a24aff491b8916242e06a84b291c3433489990c09183017402b805b00b201847a78f2d07f2043c47448bf8ec2379a45ec0f91d811ee671f87b89177015c00d800f003215c445e89231a6a22fc2bb8573117522f602b805921c223840ae88bd0b0616142bf890b2356246a45ec8bd0b0215ec45dc8bb23562302491c57f0af246a48d589229b7314d46dc55ff8b2e0e549e755fd871e39f245bc05700b622da48cc53525d9243648689190aee242a470d0e100ae006c00b800f003203a42c78d3490930fe433988490aad236e47088daa94b)))) (q (q (ReplayFast.packedGroup 6 0x217a8b0c58106e64e1c78a41818302118c8b0801f17514b3e22292cf087d2aaeb3e8c810d022aaab3ec67f0cfa29ba90dc5ed24354d869b0863ea3a347443788db2acf7064c28c9136acf31bec33b923aa9130bf45a08e6a9e8759947a18e6a9b3f1beca4447cf8a5a394a2e5c48b021e1cec3e78d9f0b963ed23f0c2fd0fc25992a03c523280d59de23b86bca28f451c8a6413f8a2e4a6a007c00f027d4de665d867318b1094e18b825326f159d633c867719055986b3089acace7126c6f156718c5a2eb2b37c5291a7646229c8c57f272159b617e885aacd71cecaa556699a3e09cc6085667851e08bab32c2fd05d5598e4ef857f1955598617e897a97a72f4c2c1857b1341597e660857b1a01597662b866f18b1314e28f8c52acb719c46455341a6822fe2b2cc19b03222622b2bc3ed0c352cc668d86711a1d2cae59586711661595612482452065592eb258bf9032227dab29ced3201207bc0f5906325fe40f2b28c997033626daac7d39f0b5a563c2f255cb89da35166a28de09a774e7c2d68d3aab631ba437786f529c5048e091856c819b033409455ab8e0a2c5a472c59711c954b63818cca910b19ec44253cd8cfa4f3248dc5751235155e2ba85569a9f10246a753db8cea4f6a743c5771d0d54462c495aaa84b0074a1254e98a6a53a26b3c57f1acd0ffe20d83fe8bc71d942f150d38ec6434aa6dc5c5023552ee3469138a963165ca5d4d2d8d0a34b2a47c2832b6136fe2958dbea5b71a1c96d532b8eba4caa7e2c1551f8951f602795ca9eef126c7bb517182fa45c2713c01b1c4d204e2838812a0bf1c04a8840a18946028214fc29f20bd381e3438e06a8d319c4a3e54678d0251a29ccc68327314f8633893e0a7f30bd49fc53b98e064ee2a12c0112a5950362c094b0a7a319eca3352298b1a4f428b5c73d2451309ea7c8c26a15b164ca6d4d918afa3642855c5c5291d42a62fe94249ddf0a74a06445788ae106c2e691f329a2208a405c593101617a2775c03906aa10dc1d04e8582e645aa1e9ce85215a0f6c1eb83d31ddd3a167428eeb07c20f7477a4eeba1520f8c7754e859d0a42aa943d2872125593e2c98689071610fa9e1c7612785548e3af9522ac9b09740f2564b8326066c4d355c98afa0dcc28b95c8a2a314949989150a6874d0c3924de78afa379ab24c52d09fa1982699c6871a65591e17e963aac8b1dbc8ed82eaa25f1c2489756438b3239f26e4c69b0266372205bc1d903e901ae03580b6ac8314e46ed563f8e623f6a9e9d30127a648c278fc6791e3d4a160cd8519250958f614987beac770a5487b56398dfa367ab1bc53701e202fca6bc0cb25d952763b294d6a3bf477c38e545d8af2043ca2e47c78f8e1c7a2acc48b21f61564068949ca79b16049e648598dfa2162b1ac0d51ca1178e2ca85e2ab4f1d1cad38342a90717b4a41563385f219ec3b5554785ee551ab18c2f70ed558be3438d5cac5b160c06a877d8efa34d2858c7610b261792742ce8521613c2e3b18f0aac5733c40878a0cac53345c68f86911a39589642980eeac4319c433f8a509ff716e47fd50d985f201842c290d904495866301820eac2b193c03e56118a3e325aafbc03b2bed565e6a2939eab2302fca78557784a60a340458df4aa470b5c6da4d7b821e0bcc0c882fd229a35ec1754db585461ba439946a78bda3c5227ec49b1b6a132401d83a1003e0d641aa835309fa06148bd80ef0d4e01a491654f78e760a543df54f591122054a4151cf8ebe0b5c8e754d3807e0412a5ed12d2b2152e62769564a91b2dbc23a8b608d8f12243818e50839b07740e646c18d8e1b043ac544189da5732a1dc67129ed500e3af94d2a74718d4ad6494ba7462534177894aa7470bd4178897ca7370be417b8a4aa6ef0be41798a3c9e27118c7894dcd8dfa3732091c123025206042b34eed9dde10747764031804a00bc0188ea6a6c334c41e252d98026007407448e7811a239a966c0e101b64b7292cc03b1159495e058807ea4771cecacb50f5a1ea0fca908c2fd1781354e0fe8d52a3db1dac36b860ca34b0dcc9d1517d818a4d828bac29722c72e44a5e50fd8cfa19cc68550d38d0e39ea7f8cd8d11d13ed61798da922993d8e7f88fb502623d8a7e2c0b11f7700dc03d4fb9854a3e7e14d80f29f334d3c5e04e338eae38cc6e7cdcf054d3c9eadf81b31fb93c962d88ffa9e4700841064e958a161c0c9bb4e938a2e5002748ce911d263a540f58fc49d2707bc7494e919f763a440f68fb890bf217c3074f218e760bcca004f1f88ee1ada78ec36308293c662cb948c9b071a143b090d28e170bf40c88d828a0b1c2c28295769e2f54d41534f1586e64b221cbc39725811f4e36b90de8dff1d5422446a18322492a315c6d30d9e160c6cf411b823633943158ce70e0233ac3828b1d0e06332c37f86d1052e56545f981f715320a9c06886a113e6064415182c501a20a5c49780ed0eee13fc293851f187232841df849b1bc6039c31f86eb29711dde39281010f3e228a350c70319961b4c7108ca10a3e4a8c1b983671bda31c20fbc1d10cfe09ac307877710d61fec3e2923101fe07da315c70119d61c1458e862b03aa19043228cf11872149c025872511421f0c0fa82732b2a2fca315c70119d617ec3818ccb0dfe18fc1d483bf187218ac1b3852700961f4c392462b8e02) (q (ReplayFast.packedGroup 6 0x371ab51d6a316c14c4e5b08c430e0a14a461796a31872434c530931310c6575462556a38e0a1be4248931329ee17bc6254147a312577cb39966f01a20bac61c87e70af21ec406cc14301b2051a9c8c9bf18861c143b186f91852160c9c894450e3a3c8444d866d0cfa20cc60f9139187218262458608a72330a4621851f137e30a438293130b0620cc48d80d5187212e439e83731b06307a3f0c77f0cbe484457996010df257fc5b08c43137e2f043f08c3d272244c63388c4a8fc32f044df87052bfe44c427f87e103125af460f867d2d451f8619287e10fea577c44e90cf185d5af63b09324abbf0424087939f18714c962c985e8a26326fc9928bc08eff1dfcaef96bd0df22d846218af318961c142f7871d113653dc243859901ca133c1b393fc916b0bc49f1477f916a197c5798b611886312cb7782fb22621dfab77c1ab211e564c1318a612ddb074408955df916a197c579870516c2310c61482950a3e1d8c37c95ff189617bc38e96cd1136307c3df8685091644e461c48b5a4222bccaef88b4a8730394a1c92ecabbf2d845e095df187a1494b75c2ef03364db2aefcb610efe144caef477f852a1dfaaefce21185d22d657992110cbe1c14aff8b61188630a45e082ef116a511461e90cd26da15ec44d818928021f8c9f1867d05d6298460f8109293b01dc2cd8160916b1d8417795ff189619c48a185750b0230e460f873d1169507ea1c84caa40b1d9c874508f8eca4812668c68f2bbd311e5b082f3137d308e0d5949c976f166ca0f49b199a2308c4d84b5396a60bbc5db4c41988e423c6204c238b0615e46115211add62b54b75921116715bae5b082fd15e55ba60e5820cadcf1bec48050bda17a4c02b72c57f2279210e421855cad73126ca6050d1821e434260ac5790b0a30524d7c577135d423e623866f187d42360bb80f49ec3023c04c81ae9ebf059401c8290894316646e384cb09425ae27adcf611dfb3bf420e841b1eb53bf684684271ebd3bb67768efd0836109c7304f619ec2425c210908ead735ae40b156e389fe5aae2cc96aaadc315dca0056df8a26304a882c57322095b760fe8780ad8b421c8c054ab81660a3a515d6c516720bd4515542d9a7e50b2a1cc0e529554d8637886f526c1360604880971b0105fe0bf9438a9571bd4a5556dba5b20a9ab6cc70322795b5e059807e90bf018442f56d583a24c0413590bcada706449e956d185ee06441944c478ce219dc62351a9a352265c17c8a409b0302646c056cf83f2098c8f855c9852a0bf43bf52c98d1a37aa8d8c58106e6572436886d323624b22b66d3cd26255b2e1b38deca69b147c9a6541f80ee350c0b183f5283d5b2633f867114bd33462ba8cd0aa0f147c42c4dad821e246c6d682eaa31f0a4c151411382264a52304d4f70c124afa019c03302211f56346950682271f5443541118222044c8c7534da79a4d32b63c2f10ed55b1617882ef14815b0e380913cad830bc489e505f85e6417a040c08123ce00dc26756bf8a2630bab5ec52518795aee9e68886909b3c549ab884c911f223c78f56b9aa820592912c685036d20b601782170376018c912882ca16703848594f3d80ee5a4413e82850b3637dc0b18f3d0f52101c703801d2a814c6605a9318ac3b58740784eed9dda3972827c3d5209d390e2bf8e42ad6f0d1c1bb56b58a261ddab59c6cf0db23942b58c6890779426e84a90470c46426ab57c67d2add472e3b291caa21719cc885413f81a204fab56c48929ed5aae0728d7f0dea132ab54c763235d3b7674b8edd0b9a3b62b53c1730efd0c16197875885671a146cc41d7852a075c18282b2ad3b5a7415356a58a3e03548b056a38b0a44f2b50c0e9054d204e2cf8812ad3f0f547f5569d8dea4bb2b4dc2732bd5370e2c58dc2ad331d5436656978d222212b4ac44f075d4c960c893248a9b06343f544998a9a12627b4c0e51ed15a4e380866f0d221f1aab7c7392add5a4603b868d046d5a3e345951aab9319f4ae4510f8cfa17b488751c785de59922acc5750ab1404607291c71d05402e805862320215a363b086cca6171644985568b8b22177a9edc57924754c860f78ebc9b7316446dc4f7f85e20bcc4b0479994220be44b246b7a90a1e6435c44718d2611c435b4f698b321342212c691084a1ada69ac58301aa34d209cc1391ed13d067a0813702623dfa7a0c2bb025e3d021f2c47906e20f9279ec059264104e679e8139025e3ca23eac7d527b5464e1a3887523260de279bc04f00aa3cdab44d2a715751176a6685e0876711741d943ff8cca0ffab43c26b04e62ae2659c6fb0dfa32caad5c7032b554976029804f00aa3d3a8dfc5350b221342891ccdb04e62fa23f5c3470fd538c68918e308fd7010c22e91be823305bc92e82e50fd6466408c45cb85e6172ab42c7530bd15a0e39e86f7172312ac254802286c30d845c856818d1a06da857c44f08a61134857446b88d6170ab3fc5890eba579ab3ec5e902f6177ab30c75d0a62177a6a5c43b1a9535563808d5485a318f48bc82d09a8305fc6a045b9acc22652212c4250836199a090c1210b7237829cad3950b0616044e65271998614646814d21812e022c0c181771a42461a0aed27102b94e1e0ae81650b1e1dca978c37d245149c693891709e9b014c0278f4c9b534bc42bf8da890bf0bd433f826b03a2) (ReplayFast.packedGroup 6 0x127cb395789a6723302bc3cbb305e22aeabc2c1ab0b2a16dc0608160a6731d2499c57838a6a4f725dbc367176d5e06bc0898b05f228d2bc0c2f105e62562bbdd77b13160bdc5a2577fa86603ba9d0d3a10ded27265e482f713915df64fa82f717e95dee17782f3134518ae37c862b2b515de62c89762a98b1494a62576f8b325dba5abc14b0bc118066418585140112a630083b906fa12a45ab53a98a5e4ea2906c08b24195dde65e8b7f17ba4a945415775852a5782636c57518d95dce1c7943eae9f14d46119438ae73007c07957318b5a5252630cc610971572696682a6aa23323c2c08cc098c312d42c0848918c1535e2d68d3d152210429eec0f32b5e535a9d6c49b0a561c4c1df95d92b220a92663c5351bb2376ca888a5f06fe1042503ccc71bb631824bbc71d247e226c13187ad275a08da4afc977140e257c4d492a5132131a6b9c858518d14ea625185ad2751315e5918517161131460688dc293b315e462849c78ae6271a4e5cc5713b216044e54c578b06161462b4f918a262c4258ac5131629329e0c985d293f327e44ed857f194d27e62bd858313f12e7e5918bfb2b922e7a79fc52b1b7939de96a82d91c252d1e5a382f505de28da3dbc7b71cee3cfc7c84c9ba7ba31542bb8c9a96332c645824b6596ea16045b2552fae6254ba657cbf50af62f524ebd74f13ad29e65828caf14f24a945ea522fa77a2f4c917898296271c0458957718a4a2a72bb7c0e5296d5db628f8cb4ae27147c65c49d7ae26275ab9bc52519e95c56b8a973713455dae502883919712c1e5908517160d5da617c8a3ead43007c00a96a0aecf039480882a52ecb0e441bf9534aec71c4c1df852b09365644a5b576195fe1604585575f97a20bf45b7575d8b022b5abadcc830b0232d270cce1914ad2bd657a8af90b022c0a57ac57d0af62bd2baccbfd0af62f72a4acffb292a03bababc4a529e1576637a95d8aeab2c9c28b8b0aaac30a8c15480e12a6952f683e956114ad284e046808b011e069c18d94bc9423284c17a82ef1421284e55f82f1142525ae4b5857f0b0a2be2ba9d75313be16044e757538b06161462e5393a726160c2c08998aea3259c2c18ad8a77b4ef4581857f12d95d3e2c1858113915d365b781fd19155d2e17a8962ae9319c455b572fa19a22943fd889b257a0c8cb97882b20053a1622f8e84ac43588450f86711445588633a867f16513006b1093c518015d1e33a8d0aadb70a64b6d496b92d615f44b95745a82e27daba1c37317a152b6a568a790cea32baba0d74115ea16144b657418b0616044b54b138e061c1458947bd8f7a10c23bfc5ad0efd0abe157823094bf048c6e34a59ae8229643398a5eae8319d43408c1aae7f26fc2c28c1ead9315fc4df4c3fabfe30f44df95ef14c12976b648a5d0cea30fa45cc68d11715b865e696e117dd58aeb158bb2ae7b0e1c14c9672ae7716d43bf573993da15dc4e4573785f22932634c57918d15cd6b9a82ef05ea28eab9aca5305e22d2a568ca2505e22b4267ed43306352a8667e8bfb16462a84b098b9eae67160c2bd89fca77b160c9de573185de0bd451a572f980a342c5568ba72c2707f44704b198aea2c62855c0bf2c252a467b085e094eb42ac53a857515215c7671e971cacbb030c0745379acba19e49bc572da18a1322428d16b0bfe2142b95c68b1ab95ca669e937d276131de63b8ca70afa316263bc57b18ed5c9e39b8d1aae4b147c2928ca698db160463657238a5e34f4a888410ad0b1d5cb4257218d1608dab8bc5fd2e2d5c7e04b808b05195c760f08251046131ae50285790b0a31aab80d70100d15c6eae08440ae331c5c24d970c929f59444cb9231129d3e2676d8f8901f23f72b8bc5ff2ce55c5617a82f712b154be52682f116892d1e52782f1168d44a6894952eab0f19f4ac356f3885208824a5c94b2de60bcc17c8a28ae27161462a571195620bc45d5570fa5ca118c091520d8342163c08e920c9ff7128c7fd4123893a162c09180c10ad95c3637b875109955c2e2cb9709871250f2b83c2f713095c1638d92c4ae071cf424e86f6ae0304ac8f550c1821e4302b7fc2f72b9d5bf687e8c82adf3004cb7c56fb849a090483656f9854e5bde01b8e069c4f005471356f58de21804b3984ca96ab144c2938b54ace7039cb3956f385ee252a315c2f70c55274eae7956f13a53dbe7b784caade3149c61756118a265842b77c5130a4a334a315c0d50c555a8e0608128ab430b4cad048b58e7622d29d8c5ad2761436634090d8ace7037c011566f89122162b1ac5af2611577e5c89174a7e71cdc6855391853e5542188c31101394c4e17b8838a2fb45f49f94c15894a53024d7cc15135e26d2693c5991a4d459628f9634a26343dc17d908e9ac703646274c4782f245940d8477f8b221dfa5a8c3670fc314a4b39477f8a52177a2adc73d0b1235720a3c2f927c5036657987050cbe1f843bf95ff16c2310c4df8c472722036461e857f226244f206ccb61052a311c4df87630b22358c27f814705f6144c61791892bbe59ccb3780d10bbe30e42cf85b30af23e0406c87ab226a476c2ad82ed253e360c5308b511895051e27f8591188e26fc5b087630a26051c6174d638b22311c4df8b610e0a1d8c98996a32312577cb39966f01a230e42bc80d91ac61ebab51d313188630bcb518c392b5e))) (q (ReplayFast.packedGroup 6 0x294a550c66f2c6128ee5d996131575110e39b870515422fbc7498675088628ea6aac73714a62a8433a8e929aa729145ed8bd71aa62cf25e2c66f0ce62f32589cb3d03fa291254dc68519520fd470c8d60951354bc89e49ff85de0bd451649c994860bc459d49c5a19a228c400889b25de27144ff89c91bce5df2470d0cd0933226c3f197768403450ca6b8c68817b433444c87d911361f8c38286f9052a471c470820129ee56dc05e849893cb584c17e924d1535271e3488f1e938b31cc977914292cb1ba4aec83b72a69213e338884e92b70aa493a80d106ce4ce2427c5ef27fa1a5e1b385f08b5303d470095af2b85161e07a95af02ee3e222a4c2f705de2592270c2f705ea252226fca89254a2e12221c2fd2499051e9e28737148e26745f197cd2bde051cae78be10af22f1429a8ddb17bd0da66aa96cf2d250c066d989232e2e4aca137c9c7138904d614a8a43178a07f409a96b483ff036426f81ff0e162e9a0ffcb130e3a226c451879f114a1fec26f86f905ee573c39b887710c64a5433883690ee215e46b882f703221a8419494d306060c040ff900284270bdc0c886a10652534c181830104de084c6b084432915137e4d68b130e3a226c4ad80d927e21c7444c883d0fb2226c43184ad09be486c4f244dfae9617d439b85c50fc61be43b8936d130a0eac9dc8d6f09c2137c34b83030a9216a4427858692b71f8c4ad92a5131907fe13782131ac2522c22c81fea7bf4f7c4b349e593ca268cb23898aa6834d040a44b2ba3ee2cac47486f310414dc6b83819126e22fd21cbc6f5072d036638d80d89e870bbc7a151b18a2e46c2b3fc5312cfd1f4e36787d2a20b142c8824d558cde3552562cac5287d5d9e8ca97669a9f16346a75425803e50928fac75123e93cde0288f3699671be465954b1893e52c2b24c74f2c1f08dc30fc61f046956d633b95b49b0b15ec6c2545d8e7651728f6c6fb23d93ed639d8fb493a31bd44e854e78e1e59228d2c67d23491c2e177870a9d2715ec74954698c82583a9a3c66f268d1f4e39f87d2874b004c1d2400382e2000a424c57710914b8e2c692e2a7f31604a344ff18afe4fe26a1d1a11c652cae8d08ff096532cac33b866f165117c63ea94e71a850da61b485f10c194d06b2586712e0e06449b89340ae0f268c0cd89f4a7bf066c4b94fb9807622ca7bdc71b0c0e3dec06c498fab5e3ee24aec95d05f20bc44c752f585e625224aeca3905e62572628d2f52e0e31427bdc7491ef61b4c9ef57cfaf9e29141788b3caf9f0bd41778a2ea557149c3a482f705de59644c489650e4a1c1445193fd0f3e20041b3836f0ba626641ef92ab01a2041abe4d7c90a265f329cdd39b13415f3652382f913392d262f78b48ad5b0bbc3a48747173a5edc8d88dc52d962da2abccabf05e6259a5a1c9a105e62d0a628d2f5167d261e17b82ef131225944c282772cb2261c62896b4a277064cb5a4ac5a32a44ea518cac50e3a22643ec889b1422252c3a487430df24ff42f78367287e28c4abc82f1167a2d2459f55798df229cc52396ad145128c64a58ac527fa0d9ca1f85ef0e3a22643ec889b14221d243a186f905ea0bbc5398a3116931224abc946494a35f2c52882f116915f2e17a82ef14715f2617a82f70a2625525b8c51f0a262dc2a1ac2f705de144c4c24ac58e061c14a1a82ef158937ce4cc96cd1be55f1e5e582ef16d15ede5bc82ef17b12666bdb8b3b05e62662be2d7b916920bcc4d357c396f60bbc5ed57c185de2dba909c2ef16fd2f0e38e889b10c61d243a393fd242653bcbd382ef17855efe60297bd85de2e9abddc6e726c15ee617b82ef131d5ede17b82ef13015ed634388beaf671a3403a803b08913276aa596b319395e7e38986f32f3e54d2bd8ca0b1666302c3858baeaf2b1bd41509794ae1f50bc0344ddf8246104404c8ddf2e1d505ea0b954aaf5f01c401e57ada652552abd5c713077e126c29594f0af531bdc42a84bf2a715e9e1b8836f16c55e9657f858512f55e6e194979b064553ae4d6858517a122ee0448091036a22ea5cfc57f173d33b637c85ef1c4612bc3704cbba9d644f209ac13505d932c65ed95a9135127fe6018cb1262627fa5f7cbdb161232ec53f961316f52c6e6768bef16362e4cb098a96af474654bd0d43f2eca35fabcfc3c10c7d3ce639e8f3909465302976c71b09fe50dc9768c26af3b32d42c18a00af3706442dc579999fe15ec65e5165996a15ec67a4beb8ad65302580c6d90e6e537c8b28a0a93db2fac2b9857913f925c62b9857f13d925b64b685830aea25c24b6cb010af225b2bcbc6f52f2b52c41cb5793960a15ec58f5791a2862c7ababc01f07825d5abc5c2990ae20e5cb3984cf06ce5e2a1cbc2992ce60e5ca9a578f89fe17a4649549384f20c8a581cb0315b2524c50c4a73948a28bcb238a72ae8b32f441c8a0aaccb500436987051616541c4bd4d6f9ade43daa0bc73b0d9e1b6439b898f22ca2de263ad2bd22852c461b38389162225ac63987051c46505cba2858518e924661c8837f2ce6431448c563bab5644f2588c6f90ed644f440886d10e061c143068b10a6db584cb3282fd26da04d4b1d8954af171c9444d88632f1625ac63993ef2442505cba2870b17395e2e392889b10c6227437c954b23da4fca268c4c92f161342bc6c3bf0e26126cac88dbcaf17) (q (ReplayFast.packedGroup 6 0x2c6c53a8a33193a0b6c13990ee91f31c6c07182850e160b6447c89590b36441c6f6837d2ac1256639b8c7f12b251ec641847719e9256663b954b05de2e9247cc71b01c61c1438e88990fb2226c43b88630e6e1be433885ef252a48846b8884f03a6535414987bf069623e4139947b12b25b3467697c12801256637c895905fa591c05e90ee92b32d8c23b8b7291f331dcaa588f785de5f0cb668b6a8e171c6c071865f0e360b6438280e30e6e5d9c3858aa9095232bc54444a9aece1c1438e88a10f92226c43186f90bde4a549e594d314a623345228a292ac25214a7b8a4f091612a4a40470b980a1c6c16c97670e0a1c7444d8877109e4f145ee412397b65b345e640e38e360b6409180e303fe1c2c47b82f70e0a1c7445287fb03221a849188ffc91ef1c1438e889b0fc623dc952899491ef1c6c0ff89628e171c1438e889b1066228c3cf871b05b2048c07181ff0e1623dc4d688f912b219d439b894b0e0a55fc5ee495994822914025858301aa246c69a84b9020e2924523836d031216b48588a4291f31c6c16c812301c61c2c0ff88f70d06493247bc7050e3a22843e1871b05b206cc47b85451fba190447c8193177a25460258eda91f31c1439b89a1129a265c4cd89a50cea012c0ec80b71d2608640f948f7935a1c1438e88a310021cdc47a867505f20c049f7954a91eb292c52081932a620c04521470b8c9e048a0ffd1a1258a49d4151973d03fd056e1c39534826b3ef413181e90462095c7e340e382461c6cb0a40dd81c603746c641238e0a048c38e88a50ff604d40ad8c050e16262cb0989588e171c2c0c892311469056e09a871b02461cdc16c868702b61d84926977b11ea15c42c48593228619ccb0548f58d0e1d6418984ef1c2507fe96296db2dee22ca0adc123026a056c382871d114a1fec9b8977b09de0c920adc6870e0a1c6c38e889b10660b644d1815b0ec249345ea891b17da1cf42c4929e82b723d447b88f913461c1438d871d114620043cf88990fb2226c35882d90df24dc45fa91510afe174c228977b168a573c14a81d717925a9c0ad80d101aa0a94bcb8bd482b7041ca0380ab110504d6382871b02461c7444d87e305b204d40ad92790daa07fca9787371b5e360c336914316ca584c53c858114cd1b56382871d114a1feca9789e5146a1b545cc415b8e36056c470c1ff25a9056e091813506421c1438d871d114a1fec4518801113620cc3f1815a917707b4831415b8d0e5354962938f053203445ba8b991c0e4a6c9428d8b02a2056c5c7859f1bc22e121e6cded2aba1ea2190c71b050b0b6493c42139b5e07fe37794d4826b3014091c7050e6e19c41908285024643349fe9127113622941b388770ff6252c8a1813503fe1d8410986851a5a0fd4a5f868f0d9a098cbcd421383a22544989934f14c507fe5188982826b0c8438d82d90e0a4ff41b388bb0fc2084c06c813503fd084e3f085351b72467c1f98f61093e19241e641ff86420a143828123224e252c86688990fb2226c3f187370ce2450c9fe836711761f849b688a50ff6228c3cf887710c61ac406c81ff29de18744c08213145922ee39b867102460c84142871b0e0a449c4a59143117628c45c688e11a9e0e5ca6a4a31a19a22943fd88990fb21c1417e957503d20c8a470d5f303a228b2091c285064219c438287370e3a226c4318877252a48841b3894b145e4ee4470812329a634b41fa8d6110722c4a09acd2d0b8e4a1c1e883d51db1048e382871d1136218c9108367252a1cdc338894b145e4ee447087e10ec221dc3f186f92a96573c2bc94811b86048c06880e707ea52fc34781350d0a4894a0486cc826b04d459d4a2f83a22532470c1d114950a1619086710e6e1c6c16c868711c2433444d88a50fc61fec96282a3271e1bbc14c829b050a381c7dd8057006e360c0118d4f171a450c17b899491c31a1c19086710e0a1cdc38d82d90e3a226c44c88a310c61f643cf922106ce4b1415180d10dea1bbc14982990536381c02b8037004622cc45f828500f6353c3ef899f227a2d0c47088b101b20ad4a0381930b7123865a188450e36150c9f283f5217d0a16343808d050a56c411848b7a19a22643ec8705224e19c439b8a31228633b40e88a7286431c6c3828a9b29aa0c849fe90cd11361cdc14992c501a20a6c16c8367202220cc44c867101e6134c205859b0d0a4f3cab088e119da4a6c70d914305de48a4519440b8e0a4ff4866889b0df21cdc2f787bf06962264338840b2d9a33b44ff91428817433444d88771ae21c149fe9127006a17bc33887372f9e450c05e81d1145d0c8638d87051536535414d82990de61bbc96282d927fa0d9c80890cd114a1fec44d88770fc61a1c427938f116e4b5470397a72ac205540ad8d630eb20c4c190853f076e51ac1fa942f081635847fd81f9101a08c254dc7050e360b6438e93f11136218c43b929524f22a6ca69c1d1148a5b345214a9ba4420d9c54d53f18e360b6438292790bde19c438e889b10c621dc910836729aa17c414987050e3a22643ec82b52c0a4f16b668bd0a77315fcaa5533983de5b422c3c71b05b2161a926d23d117d25b6ba094bb12d92c0e39288a1114a1dec3fd8b030af62874591969716412c0e5818b089f1317c456b4e0181aa160cb59883898eb5e6463a4d6fad5a2e8a5f7c6750cde) (ReplayFast.packedGroup 6 0x74e02380e30246205c02287050e3a228c3cf889b0fc61cdc4d48bef14a64ee45fd8cb1031a2efc0258103020a04bcbba8b4a831b164429a95fd27b9048e02380450e360b640c6871b024506369628fb924e9048e8d092c524ea5cf415140d3854600eca9a83871165011e02280e30e0a1c7445287fb11421dec3e4889b0fa21cdc38d82d903a60d2c2e280d3024619bc1bd828b04e65214a3d86b920d21a54349818d008e191418182f5256a30b470d8dc1032e035c4848c291cea160471b430381ae2982023c65d12720f3c1f783f11d8e419c83280470fd50636181818d064d0dee06981230cde0114382871d114a1fec44d87e30e360b64345947b234249d4ab0938f07020e14a46412381a6038c0918a3a86f356bc7c3412381a60d2c0e9804501c61c1438e88a50ff6226c41987e30e360b6434591a1258a49d4ab0938f01a20d9c1c28b7b09723184b988c6c81a70d2c0e9804501c61c1438e88a10ef61f2444d871b05b2048c1458bef181e52141bc837b0cba034c205c26d1782035e0258ec681a7134c39b871b05b21be44648a4511962334520956108e2012c00f8015068a0f04b98923d1dae292460a83b509161c84149880701ae034c3df85f90e690dee297864520d209b452743798e360de432285410b0d0de647d97392ac1048e02287050e3a22843d3871b05b20de48d092752ac20d9c1c2838102450de638d80e3008a0d2c0e987050e3a226c419873705b22f6c47e92c524ea55844ad80d106ce0e145e296e12e6231821a5c1d3008a038c382871d114a1fec450877b0f921c6c16c834b06f20a2c1bd866f04e6521435c90690d2a15141f78645079e0fc4205906712724194221c1970a9a0ca21bdc0e32e6a110a1a5c1d3008a038c382871d11421f2438d82d906f20deca42834b081657c42b891072ac243c400f8c070e261914254c3c109271514a78440b85b22d1c322854512a228aa1bdcbdb2e6a35521bcc71b05b20d2c8d092752ac20a8c1c0835306ef1ba42a295d886971c6c29f8586850b5a4498c87d483a7011438d82d90179048e5e08bd1009611d41f440bda02246541c39560808b038c09180bd008a1c1438e88a50ff60a14382873713462f5460185830cde5dec89e4045817a048c02280e303a61c1438e88a50ff60a1668782732da228020e9c7050e3a22843e481d3180652145ff40bd850a1c1438e8123008a038c45287fb0e360b641bb80bd06f60d2a05ec6710e6e432c8a1918f01790dde14287050e3a226c43192950246011438d82d906ee07441bd95f10ae24e4c1bc8a2f0b0629121bcc71b06f24b121bdc71b129637cc962859306f35ecc4594377850a19c409180e30e6e2f6c4d48583219632ea1a5c2732f350a1602287050e3a226c431922106ce038c3f0871b0509048e1a581230e0a1c7445287fb06ee5efc13984ef06450dde1a580e31a1d0d2e382871d11361c6c16c82a3052649e4091804501c621dc1a5827306ee213c14588b720d214bc32f43778246038c33887050e3a226c431871b05b249e41518293069651ec1399221114a1fec44c873706ee450c1918ced08460bf45b1437782461c1438d82d924f20bbc90996cd16dd0d2e33887050e3a226c43b8737017a5004b9a884f11ed02f6382871d1136218c91086f90e6e17bc3df834b252a00d443b8d7111321f646768b7b2c8e02f2091c1231809074e38d81d3050b5e0c32f41d3aef2197a091c7050e3a226c33880e311321cdc38d82d90df249e4151829302461dc46768bdc82471c1438e889b10c64a5438d82d924f20a8c14988a10f920744091948505321bcc37486f5258a48841b385ef0ce221dc0e985f109523decbe741d38e0a1c7444d88990fb2218c910836710ee2f0c06c93c511e62cf45eb90b307720d941fa94bf1ac21a3c16d91530c7d048e38e889b10c648841b385ef0ce221dc09185f114a50406243919e808b1c6c16c80e3050a06cc39b81d302024dc47ee865f0cae0fbc1f883cf0c3a3a5c7ed8fd91fae011443a8347100e1e141bc837b083212b44e241018e361c1438e88a50ff6228c3cf87370ce20ddc2058273020248bc8a1410185de4b14b2c80d10201102e86589f922850dde38d82d90e0a1c7444d8863252a48841b38671114a1fec44c883d11421f2439b837704e65214b68840b14625964194440b85de261c4c692ab275a03621bbd0cb228628c45cf899083a71c6c16c80e3050a06cc382871d1146200445087c903a6300c5fa9371134652147ee8de70afe197c1f783f10ba60f3c74b8fd91fae01148c941d38e360b6414287050e6e19c40e98bd3227a252c6f992c52db61a3445980372c1d074e38d82d901c60a14382871d0e6e19c444d8863252a102c0e981cf10ee35c491085ef09260ddc32f44938e3619c439b86f90ee24fbc4cf90e1093a353cbc594d486ef0f3c25687050e3a228c3cf88990fb222843bd889b0e6e1c6c37c8b43258a0a8c06882932b6e1efc1a586d513320ddc45887ff18a2124c39146d588ee1af424ac1ef0205102e5fd90cb277226a2142c0e30e36197c38d80e3050a1c2c382871d11321f6444d887710c61cdc16c86f9079e23e455486d50bde4a549108d712796073c0e9836729aa4b1437a82930de60344adb88b70f7e134c20584190b3612548839561076e0d941fa84091ac2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11e38d81d30e0a011a0e9c71b008a13fc09a8705028e1c7c44d85250a4e144c07186f903a6080452e8c3e84031cdc4588c7d04025c54639979084031c1438f889b0e6e388c1b38e7d0ae220ac8a182f712ad074e39b804509fe2a1ca1b94c513c65f2433a882b0af22c446ec8cc4828f011429285270a26038c38284ff0e361be438f889b10c6074c09a81470fc20d9c9108c04828f051c5dc41d3977a2f844589141178e4e6cae789a081c701140e9812301c607fe28f8b7e83a7038c09e804481c707fc02284ff0e36038c8d0969d16565cf4a6a40e3808a149c06c870501c61c7c44d886303fe1be40e982f72b9e08043f088b106ce48846414201808a144c66a81ff0e0a1c6c023c047052653520e9c70501c61c7c44d8863008a048c0ff851303a61cdc27f82b5130a1f84458836706fe4e249108200856b1c1438f889b10c607fc0e982b501c601140e9943481c7011429380e304262f02071c0450a4e036438281d3008a144c0ff80e30e3e226c43186f90646573c19387e111620d9c9108bc8864f07fc02285130e0a2f8c0238295167d0c8e071871f1136218c1798b3f056b1f841b392212ef5038e4ce80e3134507fe02281ff04f3147c99b41ff808a1494293851303a61c1437c81ff02461c7c44d82790602084c60b96ff136d09e661e87050e6e09e45c188b1271a450c2b88c7327fe39f213cc2f7131107fe02285250a4e144c0e9870517c207fc5de4213871e2caa0ffc8b127de2f1c3398737168644f20e9c1d3008a048c28f871b09fe04d45bf41d38e36011427f8135027b147c5ee41358b320394a0f41238e0a1c7c44c87d9052a0bf415a410197c257f45de40e396a2388a023c71f11361cdc37c85ef1c461efc1b38100808b01140238b3281af1cf42c492d2808f035c02380452f725ec206bc7050e3a22943fd80450e360b6402380e302465f2c09e80d7026904f6382871d114a1fec09e9231185a066c17e8b9c827b28e4b758a9e8247038c02387050e3a22943fd80452f96048c09ac279185a521c19141238e360b6402287050e3a226c45287fb008e038c09192792f961a1418981351b5e31d43a2972f04d62ada09ad2091c25048e93c8123026a2a9c61682fd174504d69e68a6b16d20bf4616412394fa30b417e8b7881c7011c382871d114a1fec44d88330fc6011438d82d901c61a2c8d080bd258a49d4ab0938f01a20d9c1c28b7916d2160425c40e3808a011c07181230e0a1c7445287fb1a3609cca494123808a011c382871d0e360b64177927902462e8c02297b700ee1a3417787490e8e226c6e28367036e35ba091c71b05b2011493c804705de2e8c02287050e3a226c09193cd2f8d048e02297b681c70114023871b05b2038c67f819b2a662eba071d2d524120c4c70940d78d0648f46d74047981601160918725114a1fec06b804504d630b4b6885b8808b011402380d7024613844a490030d41035e02380450e6e1c6c16c81230e4a22943fd813528520a2c09e80bd03a60bd41359231185a552c83480e303fe035c90841ff8a5e3b1c07c837881c71c6c0718b0283a7289413996931442191406b8a14827b04d439288a50ff649e409e8c2d01a613ba09ec28b0e4a22943fd88a10ef6226c431871b118e289450f8a1904e6488491395eb2d2641a432f83ef14221a542219066826b1c6c09a96152c4104d638d96150e6e49e451382f501a6552cbc98b19160a1cf42c08d8315f5048e0228ae481a719d486e40478e360b640238123258a49d48d080d28247048c0238045026a1c9445287fb12f65b441398b34826b011402381230a921cdc09a813d2a9619c44ba8b050322063606a8776827b4ef43b0896c826b1a1c0918725114a1fec02380450e360b6492681b3027a152409a8328827b06449ef4123808e011439b871b05b21be446e896702462b8c392866f11360a8cabc8abf2a96573c9ed8ad715ba353c1cb97508247011402387370e360b6434381ff15c219c40918761249a25b4abc96648247011438d82d9008e07fc570867112ce1cdc56f95792771011e022871b05b2011c392889b1066048cb0a80bd23424b1493a956101a20d9c1c2813d0e8a12e49bc413da4ea0d9c392889b2ec220cc39b86f90972484c3b8413ba6c601f2091c047008a1c6c16c8123165249e45968725113621dc43187370bde48841b385f115fe1be49e68b09158651ec17784230ee1048e38d82d90d0e084c93c81230ce22cb2091c73702465e4caa582ef1595048e392889b10ee218c39b85ef24420d9c2f88af52a960bbc56193cd1581011e022871b05b22374392804711362b8441980bd258a49d4ab08ad901a20d9c1c2975d0971011e2f786710e360b64392889b10c621dc96292792442034456c836722c23e22022c0470e0a1c7445287fb03a60114091827312965e6a071c6450a8901160e9866f008e011407187050e3a226c3f181230276252c4d68e012eed04ee14587050e3a228c3cf871b05b20c9c0c689ad08161c14520804b0206041409d813d2be10c9e33787050e3a22943fd88a3100222843e4889b0e6e1be4a428327069623d4af78bfc8697253c4a689a108f24f42193c3270c8a0d2a1bdc19314950d2e5fb95ef149d0c9e32289a483a7074c02380e302461c1438e88a50ff6226c3f1895f2d125b42181c5fb1d81) (ReplayFast.packedGroup 6 0x29f607391f7144a126c1a082a113020b5c53cd1eb298229ca53ac25d03f529ce32e865b235e131c3db4973ab2a0c6a183c307270e0d021c1c1871b01038e0729195070625cc0714a6b8b32166c1ce4a679ac60f4c527865a94cb193403e4a63945e27040ef47b794b21eda52ed1670681296634193d8949f18ec51647b78d06186c37985fd149d04e609c81eb0f6d294e37a849f149f59cc1534a4b9dc60f447724a498d7e581a523d3072ba60cf251aca351d6129164c2834294830a0c3438d9d1e1605e4aac81b094771d7c9ba82cb243e0cf251ad04107b24112519cef31e0a3be2518c2d70ebe0d0a517d21f1c2a0d02516ca2d24fa3ab40f69006945b40ec9908ff8945700ecb2e4a299d5a40ac1ec9020944b56544f2d5af13c9287e94781eb07be406250cc03b0745285675e905107be415a10bcff51e8e085c8194a1194223aec1eb8eb694230f6c1f19052940f076460c49eb9d7a41541ec90568487090c125824920c126664cc8eb493cb3e7c153495d92ba5eb24f1c4490819278600f801501d1276645982a893a71d942f449c58e8a12e495d49c381a20a849d049c1811a025c0d849a98c660f4a4d2c0b5134706c404b828c93433aa475583d11d4d267e1308cfc8b971bf42e54457a0523f0c80e902d1f3640c42a9845693370cc4465499993320f7c1ec904c9333413c82949979cba398c1e88e5e931b3b0c78486651dfd262e76583d11d9926267578eb8930f00ec1544985988e0cf24c1c32d0bd126061698e4a92eb15442a583d10a9d253e943894f25163b62071c4c50706038a4b9c2d31c9641624b7d099212e199482e49678136259a4b6d2e9189925aeaca8df492cf023c88c91c892bf02d44adc17703610d96379836492b309b4b7649559a06064c50749518b0615d44f8494fa1160f4476a494981364762484c7b5059523f637d943a91f70bcc6d648f987aa3eca47bcf5b183523d6087921883a749d426281d291e749d446ecfb905511e8623c819300960354ab387a1020d2336025810291970d0cabb833e840b35741029218919353d478f48c78b2214ec24d94b70e1e50841f69590916f03542f6916090eb1cf42c79280909f3634a9e922c86470c8c6388579139d20ae69686b322123d8485843238aee16144f9426f84de15f42bb858513d509be3a28749064609bc9dc857918cd11c63a4847113b2270240cc9df0af2328240bc5930ec24f0c696967d23711ffe2c88de30ec2569418ac3f32cfa0c523f5c51319a91e168c4939f0b5a2d5cacb477790c621dc9109461297d101620293c2808f127402383550ad91166b4887d5049e538a1a4cd6129160d2422c88188ed3106c2138f648e472c2c2c1897a8e17074413581128dab1c7c44d889d10c647b2350c7d322791a5e02d805720d5182641986088d2b1cec8a1467390c620cc30686db096d161e28b95668a9b4a6c95f80d1176d152634682a70a921bcc9224549a3420a9c78b86f32645143e94d92bf01a20d9c6e744e18df21c7444d85ef0e6e58f4a3244df89361f7a24cc5ef0d2e388a238c67313a5110e69f939e8847162cafe440b8de60a6c14c861b070a0e6401143799ae252fc6b082470ed10d2e8a7943d07364162193ccdf0af227d2191c3230a42143c62f43239826142c60b420f811a083a190d1a124ea0a8c1c083932a690ad6ae083f2854b1cdc2f7860d28461b82100c7370bde57920e9cd4323422cac153914f073654d20a3c3852a6904d634492928247468471782a70de60a64080d1ef11d1038e1cb82a4808f1274aa492e4808b011c022851f197a038c02285250a4e011c67f8c4b0fc20d9c2c888b12ef257f46458d1326fe342a071c0450a263364023c047008a147c5858101008a14942938513008e13fc0718123026a051c2c895fd15e5051e729873712e62bbc4b58af905ee0e3c339978d227a1c0459041358a4e144c39b84ff12de2bac17b838f1bb22c342bc864f162a19bcb1d412395b62b5456f85912bf9038e08080450a4a149c289804709fe2b9409180e315e61f841b386f911625de4a21871f1c46226c4ba96ff15f5038e39b8b1f12e62bbc071867105ee15c46cf913d06ce1c04bc68b208247149c28984ff12de2bac09185850af22bdc6ed8b0c82470bdc7c886710e6e58ea080c0450a3e0c840238b0a81c72c7c5878aef0ce25d8c73e94dd1641011e02380e3008a147c38284990e3d011e07187050e6e011427f871b0a26149c29280470202048c09a8591028e394cafe8a59287246a4acb89af2279051e022810102462d5402280e30a26149c29280470202048c09a87050e3e22943fd889b113a1cdc27f86f9071e376432781472f92074c33a913d04020644ae78579256a281a100c9e12ade0c044e141d38e6e2a144aa8a8b0af22a820a3c04509fe1c6ca1c41358e6e13fc5c18e5314ca2d641c795fd2c8615c48a182f705ea255a080c047008a1494293851301c61c1439b84ff0202164409a95fd178104d6382871b0df2291c5dc838f1bb22f7c3278be50e3e227409a899d0af258ca080c7371496040433a85710b324e6c89e4047808a149c07187050e6e13fc38d86f90e3e226c431813503a6011c3f0836724420364b8a87e111620dfc63e94d718d21dc2023c0450e0a051c38f889b0246144c0718201008e2d52100c7e309bd)) (q (ReplayFast.packedGroup 6 0x260416980db01c2363430d83ad0ea61eda10ac2d700f9041616b865f00620414535839d01ca0b4c3b1929f1a7e513a0dec89b10c64752082c2d70cbe0b4c018810505ae289409c8545211e1d940d585950bca138c27595d30b5a061c274950313024b54509920f0cb6292470595c88273126c449410585ae28940189141184651141698a6680630b5c1698a25057e0ccc19a832b00621bb4371873d0ea201a405180b7020a04e478983950bca151209cc6eb1ccd0416034873d223e08f498b80010ea2358c4ba8f1306aa3bac2d285e52bee154472b8248816f447ca78801f2891028ea17801f082901fe1289262809316d42d9912c80630afc4c082d705a628940248031054e0d2c14c80a32d62151403f8a8881472604024803106960a9c15f833506660b5c51282150a8a06f430c8d25014602cc6a540a385ae289416982bf06660cac024803113020d2c153829b05320cd451782150a8a06f430c8d250b12033405195130cba0a6c37980b7124a022c15e40b78de613c49b940a386ce15142e284ff04c60c7432082830d8a479c7159415016e13c40778167014502de0258139137d028ea3e8e570146510c38e88a10f8604144dc80b712d1028e5018a09014625e2082d4430e3a4ab445088a300861f0c3d3879f03ea0fa4082957b048642bc8b741bd85361bcc30d81bd0eae0a442f2958f09d251bc4e84215857e0cd4169833300620a9c14c8a2f0de61ba44c0804906960b5c51295d900fe1974319979f037a186410a8d24849317344fe42158dd2576414d937d042a22a42f042158dea167469f8b810add06f647496d7007901fe37495d90536190410a936b175900c602482bf066a260416b82d3144a0a840de96db00625ac42a28a8909960852018ca2505ae260415f833500920a840de83332ad609242a280310cba4a4c38985fb0eae1bdc27185e480630afc1958a2505ae260419a8049054206f4124854509fe55ac16983332db628bc06886b10c820a0c13f86c90d8a46bc14393e70ae217542c4807f2d4600c40258c4f28861c7444d889910661f64622845715d243ec576445783b250ac15b40318c363c742a285c51dda307c2788030814707644c4403194664aa44cb816d006251f44cc8a332552265c02082431536028c24b84811d1509260248a2505ae260415f8335054206f4ab582d306665b6c51782150cba51a42fd8aa704922494181c08b230109263898456842b19043648a850c3506f61818a7280930afc19583350666260416b82d3144a196c32f8713050609fc36486c51b320a1c02482a70dea1bcc14c8e2b1ac6498c31f979f078644b40de8d8311ca44e42a29445019a447c025812f9cf23a34773898d1d863ab475080bb037604bc10a41bd8cb61c4c379863f00fe4df401e839d2e7639ec26080cd0096395c0de85230a4e27ea0dec98d0379012615f82d70cbe1b1432d8a250e260cd416982a1049201246c188e50a8a2a9c378845789ee18fa124d21f25a23b0496c4049857e0b5c32f8287050601fc15086c91b321b1413f86b10656196c512833313020b4c26984f5098615142ea96db073a5a842e2858909ca082420a918124ba059c6b182a12d465a8420a861d1332292c27e8041049207ac024902508ae482c7429247203618c481144e58c5a139227ec61d14664aa44cc8a4b132e05b454d80410492013c05184151d0a169cb518e8f0aa63c0227ac2a10e2613f455386f1094618fc2ce84f50bc12a9e389911d2b2113f615091f701ce13f20dece791d1a3af47618e65037a3b9a525caa714960f541ef90a0954f427c77083d92139281e5038ae6954342dc60a80229537116c2288ef495170f7c1ec907089970e6487f42bf857e2a2c153829b05a60eb42654a8b85a6104c54548f987be23e2545c2bf0eca1ede92a834089971d9426542bf93020b5c15f87b706025b6c5458a89951204d2545c68905ae0c042a2898105a628943208a850c362a261c283992a6a008c05f82a6950b1bc437986e50bfa0a9cb6295908f6f0b5c54582d30f6e0a9c16b82bf13025e542a2944505322a1253ec6852c1a1b323dbc2d715161eda4e0c01f07451ede16b82d30f6e151454447b785420afc4c082d705a628948fb80e70f6e0cb44e091191542197c10188e48f6f0afc16b865f068247ac47242bf85a61edc153829b075a0b5c3db8981057e15141a58a7d15171d8c32f434b9c660d2a53ec7b7054e0a6c265d17b06810afe3db82a705320b5c16984cb288a0afc19b8a84857f289416982d70f6e0a9c2659445057e1ba4aec83410ec6293c32e42bf8dd21bbc37a82bf1459132e16987b7054e0a6c37a84cb0eaa45ec53cc3ad06811ede4c082d705a628941508a8b14f20cb453e85451aee130c8fb80e715361edc32e92930e9e5ae254dd1f715352a860ef81e50042554cb5c4a9b8cb65ae479c970e94fb2a2c16982d715122604512849b23ee039c54d8d8d153e18645458a7922320cb4512849b153647dc4c080e71b1a2a7c7c084c705420b5c6cc8a7c953f13243ab861a9537039c8fb8a250542260416b865b09fb1c4cb5c875109f92a2e150898105ae28943a9874d0ec629f653e956b252529f624d91f701ce530432e4a7985ae29f42a280e723ee289424d83410542260453c4a7d85ae0b4c53e8a89a88a5b6c542ca631459) (q (ReplayFast.packedGroup 6 0xa8c37486f50552038406d8e4b2ac249e4512815d00fe19640e9979e82d321cca01415d8dd21bd424983c10ca902c6018923d2b2a02c43b2803102ba0cf4aeb927682bb02c40ae81a5006200f20aec031016205741418765067e09fc690897282bb057401882a901621d940b4928111e6131c5954169816200c451291b50cbd057601882a901621d940ae84130685057601880b10eca266c01882a901621d94209833e81c714a43cd40b1806248f405840c38ea21cf43a780691f02278a058c0311a4602c401880c30ebe0a8c14d824314620cf40bc80ee819b092451840c380622894058875f0cc2237401880cd01861a2493940cd8cb200c415180c30162289401880e3259215c43af94bb0d1a1c3c3218e4d09fe198437a82930de60334523815d130e01d4154823501a207e422083f526aa4dd41d482bf05f6311c0b482bd1742064c4ca42bd857a0b74174834d832627ca174d29b0916155c41b88310b9a1dec89a91db0aba0ba4ad3962a85bb064c4ef42bd857a0b744db8c3111f62bba16ec2dd05e60ba43f2883509724a6c1b88cde85bb475c4fa42bd984a32644ea810f00963a020b4c4ff2c1258fc0b48b7f16c20b745d04169ac121bec99482bd02d20b74626834d137d0b7623c83712c563e4a15fc03105520344512875f1c9a13fc330940303120afcb048fab2c560b741bb8b7f17421e844ca4377857a05a423c8371213d0d3617982e90fce1fa43d8874b229a19dc61942bf857e0b766148c3d16c230e4b3d89be857f582415f8b7f17662e5c1f28ba0857f4ca40b483710f1258ac16e86771b9905a637d8cc1194205a44ef42bd93fa32ac89b8ce482d319dc7da415d944a1c3c3af86f30cc2597415440e38ebe0af44c288ca81635654061803101c60afc3b1868502ba29f41a1833d02f205a46eb80b12c3e1b32058c0b108810cbe7bf9377132505a606182bf0ec600c40ae833d0d0a0d0c0bc831b0d461b320aec03105520afc141940b02d2038c6eb8e4b018600c4151815d088105a615f82831c96038c0188a25078605a215fce4b01c6030c01882a302ba04d432f40e38062038c51283770545038e061859705660c0432f40c3ab2a030c0718a250ebe00c42788e4c857b269446542499bea500a071c031018628943af866101c65b6c531824924ee00c4512875f0cc2237432c927512ce0aa4b6d820d14c6074c3af8661116600542088037129e23dc4b791e11dfa281a124c2a30de61bd43af86612db61c3c51d82a305365dfa0e9c75f124a02d446540c38186038c32e40c3944a1c4c061803105461bd403f81d30a8a5114a9341d381c6197401882a90186038c018865f05460a6451281d30782392cb3941d385461bcc06f8a250e264c1c24d94f10c7e074c12a94310d55030e01882a901c6197451287130492038c0188545288a197c2fd80c321e253c431d9446850f0f5480f42498062092404d8099223225cc19d424980620aa472582490532037c0718031144a59cc32e86f30dd2126c1e094f1098a4a4ca358f11081a24246a092e4849300c415142439c9608ec4a49119280508ee14181699a4244b2071d59501c60a1c3b1803102d202648e280e302d2026413f897282d3038c018828304fe0a1c7258d21013905764c3856a81c756543b18031148900f6209885c80630b4c018803d01c606ac8799441261104be8f5908e820b05a48b980a881c7041401e803105ae2894097854501ca1bb47418d8f01c504be8a094450aa9041601e82d30e7a028c034832b23d500f601882d7007a166c15981052d62197a085c2a124b1041601e80310b360acc4c082d7020a04d41c283992a6a0a9c082803d144a0b4c16b80310b360acc95b8337026a0e54a228545066a0cbc269865d022a054421b8a4f0cba18740978a2d04ae4e8c0ae81ef204e40ac810823b1f7e404c0b5810a82bb41b47e8907920f641fc83b816b2df6042a097ced11dce3a847468ef71dfe3c0c11f80510086113c1a695f5076904562cd8114820b00f4018859b05660b5c32f403d80622604512810506660cd401e812f158a44840ae85950bd24c2427184eb0b6a16b410a952882bb00c401e8ac505ae151451282d7130200c401e810500fa04bc121833305a60a9c37495d90ad600e40ae424381b6039407082a12a72305432e421581b603840bfc2a11b1a1bda097c2d305ae00c40828333007a01f40978dcf0eae34fc0af412f81c24a4c3ab8291022b34fc0b0403d820a0ccc018803d14d60e7469280e51ebd00f616b8a25130200c4082803d0cbe0124984403d820a0b4c16b8a25006204e42a294450cbe09fc141832b066626040bf82a71ac61bd437492632bb2045450a865b0d921b14692979f26fa00f40a98a1f025d05fe1508a25006204e416b8545020a2604169828304fe038406d865b259a53045508d6307a618ec1059264820b00c41698a2502fe04140d585950eca423c1c182150492057a10aca251c4216540d580e1054234ac4e984eb261104160bf81050062260416b82d3144a2b148908545288a085415386e92bb215ac01c83ad060d0856562944b224203841508d8d22fa078c516417f80620b4c5128243042a06ac2ca908f02be05fc124c2a72e62382a10ac105006250fc16b94450a8a090c10a82d3144a0a9c32e86e9149e5762121c031020a) (ReplayFast.packedGroup 6 0x1cec63e913d0da21c1457f8ae512f62cb442f8a2694c731f44a58ba7169e2b4c4ca8b6f147e217c38286d72279293e53180450062293c39d8a652ea61914a2194192279299617882f312c5293eba98b7f15a626545b78a3f0e0a0be4340851f01aa293a531c9e50936011401891f71b7e0e3c29580e71b1a2a7a52acb4f132a4e9c51f4a4f8e3a500444d883314971cec36c84b316fd29263248030948f56ac994913c948b19140184a3d9a22074455e4a398e762dba51bd505201128be6d290351ffe07ac7624a238aca1ea250dca1b2a95288638191de943f015c7038088841f083c7dd4a1da27a1c04bb84a1bad86329250bcfc925723efa4fac6890bf628ac30d408980b6015c04480932ccd234634488d09393272454649cb9fee4a6475b49c7ad0e3034b438a1e91a34c9c32e48938cf6269242ecbcf18120fe45f842cb87720b2a370c29929a9199614a82f12bc117de33285f70dc227fc51b946716cd1b8651c946716d117de2fb8b9a8bf30efc14c829b05420d94bd780228bef27fc5ce45cfae9e00c22d1c701085a0bc45688ab314fe46cc54b442d94da4ca49e489c718ae5002019d32927921be43588a6d1126272c49c885d155e29ec53488d114422a4c54e83f90e0a0a548c8848b08ee145c2e7889b1132394437082b90b46202442285f70bf2099c13a842d006651324e5c6b114da4f244e589f5143a288c50b8a2f143527d638082952322076444c87d9056d272e38089ca91271ac451e8893173628dc5228b6691271ac4536889313fe291c1368a3891272b1c560889313ea2b3a523c70113fe0ae49038b9c947b28f45bb4a2f8bea28ba42ec2f110b9291628b9466947b2de45bd89ff1585217642e954a94774e2c6844a33852a1eda518c48b09c1217642e913c945f1a441fc8477268d289623b8525194d271eb9391428f331e6417892f48ccb2b3c5648ac1138e2b32176c10f05da19946ad4a1f84da295250ac2130cb927c650a89f10aee273250ac5850af231ba445c6f91115284e0e881a6941343842fd815b2e05281e347948293ff46449dd94848a03122428093f891e70b6447949fba4fe078a4fac3f91ad926e694889b910c1278e1e7803093ab19f462c49d385fa551a4e8c373221d272e39d96c0939314942898a869097212c51649b98fb244ba4dbc10f1e85269613687c69337163415949718bda03543184449889229bc33c8ab8864f25c4193488f911e379a4ccc273247d26368fb97aa92df25bc4d582f31699262e8398a8b131526269448671263526162bc8fb492f338943b548658df621924b9cfc50bd125be17b82ef13251126340867b191901e6224803700f210fc047935e88e3272c7cb889b113a11c2484c9090bbd25ae03c80b30f35259e37c94010e024fdc6038c45276a33ea4b0d16b270a34f24abc18704a50e6606f80e7004621541cc49519a3656145d949498e761b645b7863116fd2426a6684c08fcf066c3f348fb8da2069a47bc8f7113615c43a0894b2e8a518c6b64819ae66598a274c8190b0613a247bccc10b062832475cd5317b123761da888515050ad615a843e912754ac564485d8e021c14583426f84de552a418c7052d991fa65b5858116f5050e0c881428fcf06444ab47b78df2147c24592968f432d3c17989ac8f3749a4b4643778b221302124c24906ee29523c4d699087d0dde12483768d574aa47f283df2d3d1a8e342869d8712567232ac2ef0ee21d2c3f987e9271d18c61b993591e29169e67387211969167638f889b227a4f8c33b8aba8ad71604722455780ee0df4b4044fdaeca133227acf25013913a62ba89f289cb318c2c08c9489c7131426141e78136079a265c0f91f15125e7f48ff307be3a8222bc49708ad130e4f08a18898359f40d785e88733039cb96415b8736056a0a3c399028d12a68e68b910ad1129667985751985125e17882f516990c6604d8318892752446804457947a0bbc52a4411876a15eca2b979886cb1bd41b242e98e7a49ea121c24305d234321f4cba117fa0bf459343e593fe27221daccc1265e32f21c1c38307ae0f8c77d43839e0e0f6c85a40b1816233ea1bbc2f712c10ba633b867d19190b766708230857f254464f857913b90af62d68d4484ff450c596425991a607f4475424985f20bd44d542438cf219dc640423ba14a3b9c1ec90a283a71bcc37a973d153d069e37d937a82d31ce439d8b9482bb48dc6734157ac523872066cc2b0ad102f63aa833902c102c667585a119ad01fe6818cf30b42337201ec6830c3500c6aca80b1007a00c46d587650706472c4b58daa807b00c491e80b10062289401e80cd00fe02f4717868b24ea468487882a9054655841a986e9092637ac0ab8168819b1d8c94f82831b3a3c2c0ac919b0342096418d407f9c9602c4512865f0cc600f43af9169073a00c438795610042007c00a84a50cb24b741e08a3b28d6119403f81a1034e1a74ab8833c80ff500c0c180cc807b02c403f8a6502ba02c401881d3034200f20e9c0310ebe232a0aece4b016200c403f9561144a43c405e865d003e1c4c254407f80fe05740188763067a0d0c05881a10636097493b415d80620a8c03f8e4b016200c4512865f0cb21d7c518833d034e575c4a4869d2f3e0054ab0407f9c9602c401882a900fe1d8c11d89490d9237ea03fc0310162)))) (q (q (ReplayFast.packedGroup 6 0xcc38a95950bf62b1432297a92896557400543e586ce024415e8297054e036c06880330c825654145945b158a0f941c584252546121c702800b037255748f281dd09b1109639288a30f3e03444668c2887cb0d9c04882bd052e0a9c0688ac500661904aca8725113620cc4e283232546121c2168e048647330495e97cf2a961c9444d87d116fe32f45ee8a8318ba07f46be842928f50af60198a45008908560fe96f2826b0bc45bf403381221c6cb0a871b026a4af40488ac500660a5caca945b054e034415e8a6d042a584425a916b0bfa214215ec59b0d1223449e78292842b0af495e82150b02323c3928a7111421dec5e88c852d2e322a10aca6d0e4a22843bd889b10ee20cc25c84b32a961b6c52883e5168e1094b9a403381222b1438d8e4b0526234401984ff042a0112149c6f30bfa17fca9f4033826a0244562861b0ea61d5c01984eb29c2226c3e887e31c761d241498a6d008a06ac46582a1064616dc0af858100be042453885a30fd2578464345a384da5d3411044eb94da4af4aa5978728865c442d182f111261a445d7431b8a5e308a019c1350c361d5c5368091008a00c438d9443257a2b14151945b054e034438e889b106621dc191803306361c643508e3b0966286c36d84eb07ea178c4a88aba8bc7510c38e88a10ef617dc17885a3ae222adc4ff8a268637024409a8045158a186c151945b054e510c38e889b106629b41918033241a1d3c72596830dee270c71d831b211e48cc97f9264863745e418d825d24c900ce068929b01b61d5c3a7804500621c6c9f489c30dce1c6401981ab0a5e20ac2f182910b6a55b2019c0331726168c674482ba11e14bc53a8a2c8d431d5c3a982c78a5e34ea09ac0910e3658540488135052e5654562871b0c2e0b1c468961122d64ca448484b5a97a5c4c9f496c2858f04d4aca89af07160b1c216c73d282a002a163c367012204d414b82a701a256546918725113620cc56282bd096a121c14586170dee0b1c42542bd8e4a22843bd889b10ee23ac46e8cc0826b02445628e4b008a00c41c9838b070254d415380db1b1a4e640228091158a04d427f82159846510c53b97251126147c1da41358122392c022803107260e04a9a82a701a255841c5944306ce2b1438e889b106629b419184b91c764c24a298135008a1c6c0488ac500620e2c72583812ac20e4ca9a82a728861c7444d8a6d064620cc1b380d1097238ec3b284b5090e0af410a97230e310c8ea2183b51982269454142bd81222b140228e4b00620e4c1c09535054e03441c58367057a1864a8142bda88600ccbc4842c826b04bc90b806881230af432286a12b2a1c6c15e86410122252ca7c8323026a20aa191c6a101220af432088f706ce56544a587150e4a226c419832301a227d44e2873d09d2505a47bd59512cd1b963b094a4857b1b9435095951296024432792bd11ee2424b0897130e0244f42b884e9057a206247bc6e512d6193c04886a12b2a259c34492bd12964d6c3929417113623dcbb5496b8dca1a84aca894b01220e2c4b592bd2e265d4ca0c96c292d71b941c58a1c92cf252c415d75314da505a372c09129f21c6c5278a1d026a1a244b386eb0dca1bc4b7485fd0d4256544a58091141220ac0d985452b7e3c9c3928fcf114a0b1470c87fb142d20ae91287610b2620ac4b580112b1d2876350959501222872527c0910d42565414b89af054e5b6cab5803b041a03a40768a09a9f2252c38d85412a1a15546c181b32b7e282470c8fce943b4af44a597532832552a504c1b32b7e3efc75081ef247d26be38d865c9213147c95d462b8a3e18aa191c6a1062b5654b82426fab7e3a42048c6a12b2a252c1808297257a506419180910e2a17ec30d97030c8a1d3c3a98757245a55cc484943704dd0246350959506460c04a0c92bd12961be404887e12b7e4fb4aa5913d0ee2287438087f32462301a048c6a1052e565419182a701ce037c180871b28324af44a5950d0122186c4b387530eae44f49f68535233e331c18a40919b1a024407849678c361a0c32e43238d420e3c1c383010e36565414b83230e2a17ec3208a0905161054aaa97a925890c8e350838f070e0c04aca829706461c5c24d896709fe26bcaa7800a935f185c916400b80d2002caaa49678d421c5c1c7830128324af4aca894b052e259c29491890aaa185cbd44967a7da259a191d2bd0646377c95e836706461274a86941925da1c7445088a50f4e1fec5278a5486475434a0c894b064644f429389ae86470c8ca0c8a559296552a527d4eb2e7e293c2c28a7113f248c2527c9e9140a0eac9d949f983222f4227cd595052e348c15388bf098e5ea40d995bf0eb20b1c3658e9089d71b9c2b384eb09f20fca3bfcb0b198227fc65e4315a7da0c5498546a19c961c6c30a8301008a00c4322864f2886234437596b10e3e226c95e86f910be4d6c3b8976b2e8a1c8c4ff89f88d2b25ec58596a50a3e1b44b66461593ca293c30a885f18fa1a543bf86a090bf2994bb489948eff00c42b8975327da39f43b28367131a1dfc91c8c6a8d431a8439d913d0da21c140d381d1144d1a865698a3f0e0a0744350469598fa5e043008ba70d2a2cb230acc7d10be4fb430094eb2f4a5d4c382871f114a1fec44c87d91136218c4a587e106ce185452a979b03d255d242fc94b14c6) (q (ReplayFast.packedGroup 6 0x13fc2958dc30926291c97984771bce44141a6458793fa48ec5d04393a7da320c5008d0f144a33d2165c2a52b2a002c1c980332b2a002c5968c831402343c67a8cb508ee464445188010326161a152c135233a4b6ca479595263e096c73682a500260b1e0108f16854b3f147dd88812b2500ce01895950e360a94ba782c700661c14585934d15fd00ce09a800b00620a9495e95950e365d3c3bf82c70e3e22640198aff18ba2dbc64582cb052a17bc0688ced0f6e14146388c650d42156a019c00b026a00c4aca871b054a5d3c3bf82c70e3e22643ec889b257a1be49a682cb006632f45858b7f01b617bc14a87bf090e16dc6508491192e14bc38995d08b6f2dfc14a910d0ab61a84b1a8f25192e55c489845a79ab24322163c1350062002c152877f0b2a1c6caca974f0eca2cb4641976d196a1c14165858101a21b1c2d382c719a90a963b280312b2a04d400585b70fd21a542c8853525de5a740688973198e0f9437c871f054a226c4e78b6f27b631c21f2d443131a56aa152c5350b221be438f889b1132228c431879f1096213c1528e23252a0d9c3f090f507ca2c5c14a8b8a87cb144c3b483e4909f33bc50593db175d212e6788a0d27b62eca34ac1350b6e1fa4aca800b072512568c888a30f3e226c43b8d6108360f9624a92f687270f941c9870516150f96ba983e515fe323c4e78b6f0e0a59d428f8f2087cb5d4c33e869506e64d0c38283e48fd31d9401892db0fd2164429a89732d3916deaca800b0df22cb450086010e0a16dc68796750e3e226c91d8ba68b6f002caca8b2d0e0a04d450080310d0e523c06b825719ce192468281d909b2379465a976d1b46246a165d10d00620a9c2db86f50dde1ba43798299053601c4a81802305224c2432b908f0f6a0b2a418c2dd0ea620c227ec4fd054d20c61178fbb1f8a29723f4d48f0efe4c7cb6d8e6c8eff165488681ab0d0e564c99e933511564c7a30ac7d311f644f209ad5950c2a04d230fcaa512c644ec54741358c3e002c63e8e3b0fd21dfc0e887d3106232ac29281352a9520c63e9851f1056552c1788b6e905746c4b668705164d1fa671d800b18fa1be45568ca30e4a22745d3873b2d8d1dfe5528a7123622a0a30fc71b0fd2002c3bf80310c3e20ac0e88031063656acb08871d1136218c94a91d519160dcc65e461f996a5db430f44dd99aa1374984482b944e29c4541851f10611ffe1b9836f185118560188e4b2f4218523f4c5cf0eff392c30a46659bb21ffa30fc31b261233542cf85ff891228822fbc2f11559178e2c495e88b47146c91a420f806e083a2bec5132de111c637c871f08e244f227cc09b22b513ae7fb89cb1d51037637880dd1d05124eb158492865703b41cd8387109d0b3652f8dc71bb20d546ef429d80d20cac91e41cd853a0732105c7150c7a083410582cd2dd2026c97384f726c112d6aab8068830b061497244b38a4e5b7a23ac57d1ba910c60848664873f0fc42ef432383b232e215ed60324220eac8fd424b84964b820adc58508610246367911680171c6c0488ac52c2a056c01895950c8a002c28f80328017002c04891a10526056caca88e90062048c38d8645288658541f88c23158a1c7c44d883301a20e2c1b380331c7612e20adc00b2342024414988e9158a1c6c02282971a46516c15e815b0646191438a8d2b073e309c376835508590c8e38d809102b658545628322885b1c5c37b8425858201a2191c51f0645056e0058045052e0a9c068809123420a4c474871b2c2a2b140ad82bd852e516c8d0829311d25854717859b00ee5a4446887d5050a47d40b0824f051e45d43d4808b019d056e14b836702b633045ee8c5d0cf251ec23a8c290c8a0c8a0adc725113620cc25c92a327d21604244916b18c9024638d82bd052e002c8d086f311d2056c048864f006223ca15ec00b01220a9c214871b085a0c0432796f9008a03a415e809108521092216c00b01220a9c21486410d165be402282dd1c7a12d401092d90bfe29643278ddf098e12fc2629415096613aca1b8717245a38e421644eb854e13142638555253e1b2c51644b5841e381a259c8bf0ec204ac4b982368853193c018442580160a9c04886410d161c6cb7c84292db65c74703820f0c9e12cc47486eb1b0606ccadf8545084912ce21b84b31aee06ccadf842489671d846c1842da2ba04ac366420f841e0b72214c0450122002c345830104262cac26286170aaa13e2212cfbf1f9207ac75040918016024459588e90de617fc34582a7017e03a401b861f2e410c8e5ee8cbd1972330413996928123002c048803104260e2caca864528860c8c1f2c51f07275d4c5bf8c5d13be330439d82f32a150c8e0488031001646841c983811e2e084c06895950c8a510c1c583670e3a226c4199753149612e45bf8c5d1972277c82f8cc0857b03b461340918e36002c96291a10122191415e830102b60e1c25f8ddf008a5054b808e04857b4b1447996db2ad61c544fa96491ba201a4aa2812b069d0246005871b258a00ec50a90fe80671dfc65c400b81222b1401985fb0c820af414b95951a461c54a2d82a701b6002c30d86450cda1d3c3ab868929f20a2c38d8725113620cc19189c30b02307c5388bd1191e4fa402582711e721504768400b81222b141f2800b071653e2005c091057a0a5c15380db28b6) (ReplayFast.packedGroup 6 0x2cccbcc83791a3659e45d74379a63e1a3c32494831a250d961dc836485bf48ec5cb933f16fd081613a83930d1a164c10286710eca435498b86ef0d1a164c95e855b0062084438f889b10c621dc711929506ce00d43329681087e0a9c274807507ea44f407480a90b92358405c8043068e0b7c1bc4393872618242ce803104ea388c1b3862b0b2e22c4a1e80d12796187a315c6710e6e217c33946098da21b3c3828a27164e25ec3cc867f0afe284a2cec393006209d42ce88b12dde182442f8ab7141633fc68d81d11c8518262ce8393006209d445896ef0ec6117c47289ed175e282c315895c8b3b217c1c986090b3a19cc3a08b008ce744f4b9989df2dca32aa2cec73f0e8a1672304c39304ea117c9eb8608859719fc16546098e3e226c38d86fb265244f49f18a831502289c51f860915310e4e01882750eca0e4c39b86710abe19cc369870512f61e64a838b0a8abf164c1c4930b0a6a467c8df85e90abe469c220467390be19ca34acb0b163a147c51846738bde19c439b871f21be44f444d86d50b06218caea8a82872700c413a87650df62adc50594130cfe0be40e887d32b5232f41c4930b233e167c2438a0b175e331c1c98cee872f1a3c3bb43498d1a0d9c2cb93cf095a00c41e784190a8e1cf46a78349072e07e41518d25046119963b290d7233d18ae338867f11ea2a52300c6730f4117e65fe82f713f913d63248a4088e314d43324275801609d464184710066002c13a977a88e3002c13a8601001609d42fc847119aa1c0c9f9913c88e311c42fc862b001609d4019869527e613d4bbd97372a9513d60198045052e002c13a82a701a21be427a8a0119ce2e9c0c889848d2b31a427a8c728c5709d400589d70bf200cc9f9977b096d17e600590fc896f5db4aa544718066002c602827584ea19cc2fc8274841f083cb07442186e612da13ac27508e210844e78c8b18f61cdc350442188e210842f1829704ea00cc37c8b6f17a2273c48b89f90c5629c441091f7054e03444c28c710e7a127416680d722c613fc64793f7133118ae0fb92310da2488a238c2752cb5024637c87f30fea02443b8442188424e5c13a847118ba31ec28b8a392a9511c6210939708e2178c14b82750066002c3368bd118ba31ec63e81950a2e1c94153889b01a220cc87c8976884309d4210847100662f4462e8b6f0e7618aa238c275139d108613a8033139e002c5e88c5d18fa099c5b780d718e2147caa6427588e24fb42f1827508e219f42db8367006656fc0d982970df24af434a874b2a961ecc27f96ef054e376424d80d12d4613240a4875100be109c210922d1e3a3d8a34ac9fd132a1494b35447184ea00cc23885850aee27cc24e869506ce0dbc8cf973e88e319f42db836706de1f8437c92bd08e244f436386d30e0654b45c590c119b11b560e889628d8f12746ec919f09fe57fc7cc4471932a27a439d96d884eb19f423893970b6e09d41b9873713be32ac350c525277111c62f180330cfa1be495e86a108e21b4ca6d97530b6e1dbc1b9913516fe277c8688cbc8d435d4c33e85b706e61ffc5bf89df17ba1cec9a7913d09fe1c0c3808c9719720efc9d8469589ea282c711870313d119ce17b82ef132917e601987a08bc700cc02245b78df21b5436886cf1201168e1b885a28a531b5c4a4450581a219ca27ec5350b221d944c144a98b1e12a227ac5290f09011e2c58046892b1d04b5944938ec2178a0e6c6030399117e39e899a82230144088443385e6451a217c2f71b510f96283966e876715e4421439385e651721a6c6032de90c1e2c091a485b714bc6dd42cb83a21852152c5f50922212213accff236232f2133c67d0cee323a09ad10d2c6a13d2019c0330062565415297a31c760b2c133827515fe3174382813501a2036c282872118ca31c47fd80ee826b00c415297a30066099caca800b026a38ec165827515fe31ec876889b10ee317464796750a3e4d0c1ba836b06ce22645b7873b0e0a44f414a8917122624541e786f9054e0aa464585ef169227fc27091270f6e3194642848f039e31c41df85f9001a163ca4a83f5248e167c2df8d61297e0ecc892815f05b61ad47144275af4619f49a68cab19822c2c5bf90ed0a4a11dc382829511324bdc3ec8cbd224e07a415b426780660b2c01882a52f4638ecaca813500162cb449b8c83126624d46878cf5196a328c5d387052cea464423b82951136228445192f7224a20243bd880104c6099c13a96a71e3e379c22f8189010e1e3c18380d10d8e1c842d543078062565415386f305360c1c02f8071086610bc0798f1706ce51d2165c031054a5e8c0199595026a002c34387630506523c96d919d05d201c499482cb069a147c4158aff16de31c438282950f6e19242f68c84869b32ac58590ed0c9222843668cb90f92281a165d32904ae1a1c38d8b2d196a328c5d38ce70e0a1b3451682950f6e1c849aa83f10a7e17ac06894731e2d0a9601980312b2a002c37c93ed054a0b2c1f2871f11360d3464789cf16de59d491d434d801600cc15282cb2b2a00c41f2871f114620041c988a10ef6226c43193ed026a1be433e8587069a149406880e7092659dc6f38263032620c450581f91c464a5424a897a8927283491d8bb2869b1be4aca803107ca1c7c44d85871146200442282a705521bd44c084fd2eca))) (q (ReplayFast.packedGroup 6 0xa6c07748098bc2069416482d323020a9a164c2a31af2178211dc7610bbe1d44b4593c30bc208ec1e7839d059223d211dc8fb0ec2177c2ca87572d164f0c32683cf1202583411d956b054d08ee1e78031052e0c4ca84823b11d62022480c3cf0c360f4c2fe900491f71d842ef8595278609d247bc1c10f3606ba47ac3cf073a26a432d42c985920f4a319cc9f18de0db461b42c98c664014726801f02ee0b2407745d3832615fc2e948f391e623d474f83d71d4123d61ec83db1fe523ce7f58e9d07c63fb2475c3e307b6428235aca1113d512beba38aac81ef03dc25788e900d112be39e8015003e008488f955d12e903de01084af189a03dc9d1921f037e06e435a855081ef1d3400f80f7133e50cc2f3808300d25284908825514f103de37586e3003e06fc4b6863f07820d6c07b8068895f23942578d630c8e2bcc01081e32ab61362474c031062512be39e864d186e01f44de84af09a9239601880448cf719eca3648dd8b2a579a466c2d513c91e163c288cc91a328a4ac083e307ae3aa2466cc0304da2932207c40f0bbd232e13c92708dff1d4c37f489f81f603fc73840f389e203ca449c0392c1d0c56072831502091b0e361912a813f496c04f415d82ba3352440c67712f1217e33886fb1b3e1db41b387cd0be110ae37e93be844b1bec34088630fa21dc48ea842b044921463449326909f0c4c03443978ec2164c34283970d99212e29a8d4c90870efc38995908837106ca6891f28c6718cc716441b889a106c411482b812e20aa418c3f30bbe119ca3f482b81160a3a404cee307ae3b923ffd5cd0bbd1fa60c889b286a3026c1a843e58cee0f923ecd2ff27461b323dfcdff15220f2a0bac16502ea058a3d0d55f012e1e823ddc75d21a91ede00889c08f4302d4147479987ae3b3a3c8d651032606445de478f82ee0332304c6e70c11116e820845b2091096612c893a8677452c38b8297093648b4073915506751e1613591448eff166c1594777832a559a378c7350de2467a3b4c6a5037d1d067a08f951e8239247ba473f9aa208da19dc5fd01da008a037d59b067608dc187806e8e6b1a2c9ec46f18de24944862417582ea557a1d2d18720ea170a0f0c6832b760e940f04723a476221a390c5f510911b6633d8e4728d918be2cd868923f10cfe3af862f067d1b5e1b3886487731c541dc46d58df6561a363c73b147d1a8639e91688d2b4f3442b953a80df01bc04e4673a9320e72317c1770c575474078461f9a0615ec66140cdaaca0332304c6f10dea4e420c2d565030a123a2ffc48b0ad5133644f83a1099916762f686fb0c1a578c43486d92695161e64883731985142e80a901707b22682270c7ff292d123e2c5848e85bb072c16e44af821e2d7a247c49d0199044e5bf811319791216552857b15050ee605f9550871b1cf4aef423380b6015c119437981a23cf21bac075071a5a021b5d5fb0c5e1e421a4c0db0799075e38192f28383025c04c86ae833f1b2c8b44115874628649634105808a0036102812d001a04540d580330062171435883cf063a10646c18551047a00a4082819f0f76121208ac031040a5e8c13c8031040a5e8c006871b040a181c01980310b36117c15986ef0d0a166c20c86b1079e0a9c07085550aa20de429f83f10a9e134c2a594b5068e113cb4a8155237a00a4414847e801b00cc38d8205001a0b7c01881d70382045464941c18062070408ac11506920ce4b48434980ee1a342cd916921d652ec6ee919700d20e4c05b411580ee04520e0c2df0062075c0e042df80ee1a343b290d5035647d40db41d78b360394b8441c18d1a166c29f85550eb20704694833723e2095ca2341c1ab5e37da006c2050b3600c438d800d0eca06ac2e790ad26125e3cad5859f0e3a226c0eb83b910c64754aea81c119b212bc51041d7801a081401893090b3e1d940d590ad0b361c6c2e7978f150617fc547400d85be226444d82050062003427f81d707123da20ebc71b15025d541a48705052a22d495e83b919da5e62006c20500625e8c00641cf87de18fa006c2df113600346608d010af6070455d400d8c0e2aa416f88a10ef6226c44c83b90a164d0c0e0800d144d070643195d5116a2eba006c705040a0ee41ba836b0a164af43ec88770df628fc46b8aa511aa2adc14a81d70bde13845a491270f6e123c54781cf1532525400687350b3e07049b791252b6a06640c789ba8a1715ecbcc80d315490ee64318a832baa32f216fc7250e3e1c1416f439387e237b21a0c75306810de688f886719510d26292851f16e50b7e59397550a42142c57988b1162d09de33f8a12840b011413a803107261a3410286d30e0a56ac4bd88b10e462c2c13b97550e4a226c419890a84ef1c14ad588b116161d942ad90ad15a6536c0c4851f226d08161028275072600c437d871f11362264451886310ee20f440083790e6e19c47119295006a0b7c45896ef069227b489e89ed108a161c97982771b9248ec5cb42df84ea0e4c102871f113621dc1bc83b90ce21cdc33987490bde19c439b871f11361bec34a82df132a277c51989f2877316348ab8d4f0b1a1cf434696db2c1e01d44ec8f1717223494971834f07ea4f021bcc20504ea00c41bc8597071222c4a1e80d119fe282c89d8cd884ef25ec13b89f286f31c7c45087c9113608141c980311416) (q (ReplayFast.packedGroup 6 0xc82080431d6228d407e8025185e411c02d85410a8616442ec904902e202e4167903d00c6025a05cd5190662058c0d7405b82ee03c400f801101ea1ca4315829f1a6e185cb1b83a2804b00247e3800522da3e0c050903f01fa0fc4823400380123f1c002916d1f063d1cab28f9d026e05dc07880b9014240fc00183eb0049000e45485c72092000c821400580123f1c0bb800523023e0c02d84f10049016e7a380091f8e05dc002927701de005c07980a52082010c0048fc702ee46047c1802d1a7e3e7409b80ef0172007402d903d02de34bc8198063849e018a02dc17701de005c19883191c69009682380fd1d6100167a39277000a00940968f83005a029402780091f8e3ac401f80fd208e13c427384ed2092116c02d918d207a05ccb2a8805042e081a02dc12d1e8e3e0c016871700123f1c6e9824f0396462c81e817300c500960048fc702ee022cacc81ae800b03b426980091f8e05dc93b80a1207e3d1c045810d018e016402d805d1f3a40cc8218005025a06bc19882972c4900167588025014a10040028787209646f4b069041146a1152086cdd306ae0d64a0240c78076463409540a188223d1c213836700123f1c93b80a1231a044a050c0091f8e03cc758803f084e02948c68119042234e43c68793104611fc2e286b10f42257c13d80091f8e0ce41088d390f0640f40798dd3034255c40509655049a08a482587591bf6203c232814f1f064124821810d1f39028681e80a5009e00247e3808b100a1aa40b790491f3a118c06395650142550208cc0091f8e463481e80f31d6200fc21380a5009e022c08c812d114e1e0c3c687fd0f2611fc358828d2e3e08e41278255100a1aa4819904b02de41241ff8f9d2086031cb13411980123f1c8c6903d01e63ac401f8427014a013c04593af0232209c412879316ba04c4093828d0472093c12a88050d5240cc825816f20920ffc7ce81252085049e0d280f3014a013c6e9912d02ce412c12688050d5205bc8248f9d0b5e049a0b3c80f0d82176c11d413180123f1c8c6903d1d6200fc027808b07f6059c905824d124a412a08cc82308fe171435889a2822740f402c805b00ba3e74819844105ca238a079c45308a2412c407904880133ac415182970011025e81996550231018e02782091cda08448258063049a493a004c0091e8e062407c8f83014e044c4398d3f012e3e740988f9d207a3fd441695b1206501ee37986e9098a28aa004c6f30dd2062407f9047071641240b680f91f0602fc053803f0116374c01b860d030605f47ce82972b5e03cc004807b2cba36cc262852b108e478c6b1400988b641042698051207a025c01b8057025a00240e48023068a28d41d791bd238208fc81b82270411002682090331a5e585c00491bd146a0eba08cc2e500a20c2408c460d852e044a2a4c0c909e2365a251c4272456229a1c5cfc707163ac2045c08b1f8e02d493b408b8312022c6918112890b03f47c1441187be3ac21c5c0f909da42ac7c141139f8e3ac407c91811f0501be1c5848500de5e640fe811304d61e021c5c4112eb10b46326961482270e2c08994a308225d64bcc848500de09ac40c8e3b04221cf4208828b03fa0b443b392b72cbe01bc4ac916485a31c4414b82d505a2416a089c113294512165d0857b16fd044e40c84852c2a01bc208979909465d648b2857b04d6074408944a3882201bcbac8ba10e164592242c73d1c761a1440c875b21d1104671d9595090a00342088a4522c910462518411090a1c6c32b44a39032528c39e877e882315c4a51873d2d52597ca5185710e7a5aa4208848500de19ec444889d0e4a4e9465244858c3e120e16b84599ef2092a147c26d03a242f2125c8eb131d01bea518819090a38ec03784070f5101be2b888190906121471d824b0e7a0b4c14784a300de1c5c22c406fa2ae1a343c7949d00de0474ab844a380ee128c2b2949d22da058a147c4851c761ea440c424b8906206471d8485051e092c8b2800d0c3d136e3258030890738ec125848510321a34a51873d033f48140cf969084971214a5188191c7615c48ab873d22d21ea4204824a87172c2c2bd8b26870b5b2c306424b8e5a55820e1c50309b504aea9e8840805f070c920813b0e7a1bbc37586e30dda1064345821110120e1426a84d709b201041c58237090604ac0179355103615440df817104950e2e92084d9044e07a40dc41c38dd64c8c39e813b0d1608d4701834f09e604aa09dc077071637dca4e80c1027645a443a862f0ee60264061413b8faa1d3409d838b1bee5274060828f2d221524b48824f071652740e1874d1446538a0e1c38b293a016439381c28a9320ac8af413b8b360e9c09d438b87160a3c142438b8c9a04ea147c28f03861944018428f80ba1ea20e1c07702761a2c2a48e2f2e421f54149861b01c2093c1c5838500621974011828506a20a3c37081c3250647d48d69353184255a4bdd48fb9bfa43ba47ad4fd0eb123ae8e780309013186c3a786f68537542408284ee84771d842ef823b05362024323914900622f042ca89bf0b122bcc61c8c45136e2d82404c29b047623ec62742c98e122cda14dc29b0ec2177c32988fb0b1205a4b45864f196619242ca8571278625bc68882c9139a27744e88a02859332446618d1719e6122c4b8429b859217840d282d31012) (ReplayFast.packedGroup 6 0x53fa18bc59112321342184c67d0b020dcc28282a680b719bc02d42ed8dce126c466873285cf14dc55142cf8a364d0a100c6fb04010b2629a969c854b485c40f429f8d12102a148c38f0de10a362c08420851356842e742078b0a081a12fc2ab0209049e3808126843715d410d425b86b611845d4882e84ab0bcc176424f8df6274211fc73b13a508e628f8e00842f0a5c4b242018ce20802104c5750b95081e34090c682870bdc0a141e18b0218c20e5c6850f1107263428404838714acbc641b58e7a03dcaa141af8016310a0d2c6710931068623b8474833b33e4592418b8bea442a0c1c833108a02aa0bec3891162467c29a855f0dfe1274a0891a708b905c64fd80ba82df1cc4763416da3ee53c20b3c0a5094505663b7913519e633746488e871a39053e2f78864826f5e8c13a4131ab2a0032095ceef2ce502ce2c0932d26ae486a049c59129cd01ee34186e5001619340598c91012601ec059864d2996193cb0a8cc3141e0db40188c1129e6012c071c0d5032220ea049c64d0c9e313a03dc09300f6164499e4093816651bc3b080e30256061c03480930baa4a02049c64d0256585403d80e3030e564c32081c10126193c6ff81310166167c3b0800b1a2e59f409b8cdd0b2233240a783ab1fde1fa485c412b812619043278dff0c9a04c42cf80b308d6002c68b8cdd02b216442ea8cc9029e0eac0954159812611ac071931f0b86026c3b080b328de0c5c0349280829f345c6248c1d0e4230da09bcc0917e22f9c1528bce81c710a404986830ec20e9432080e303821b32071c46b0d99024e2148159012604dc098864100161d8403d80e30166530c71589270c9a053c51741598ec21a0c36680b328de19042d986af04be4574326864f024a05642ea86c282b3193c3418a2d120221fc27588d114220f6c1eb92a0826f16cc2da8683101a04dc320879a826f16cc2da880d0d061d8404e823104b61b32049d1a10c9e00c434187610512190404986cc826304c434786830ec21b3432780312bf104c60598761026204dc0ac816702da190434187d904a20cec0f0416d826202cc0b385b30b6a203400584290c9a193c03e81590c82345ca37807b0d62171427d868f0006188c8498fd9212242bc42e8055015a5b5c7ae841d1912243c4e68699031612020b3c7610c82193c6ff8159001604dc3268d17189e33741d591af0b2217546618503212905660058137085219343b086830c82345c327859f016601ec6d78c4f13e205640938cdd02ce17548d741679a2e313c1d585e90b22330c0e185031ed620fc31988330a1d056603d876101c616cc3418daf0c82193c05982d909da1c5c962952113c20f1c1e9414f84a2078209bc64f016651bc341876100d2061c018825282631d8434786830d9902ce326961500f642c42c986830ec2190437287591bba1bb437586ef005e202478980b280f7193403d412b870642e2093c70719b901ee093807b066602d43418761258a463437296151ec206bc9d7817b0256176c173802f11e904ae341876127865a2ca61820e80f7049c05a86830ec210a496282a324e6261cb0a88b30dde01ec1bb41278c9e00c409340938126025435741278ec21a0c36686410c9e1a0c03e88f6824b002c627411991763b4a08bc3950712196a089d64b1d2104360f5900a81671a1422292cf0166403a07acc111a06065450740f385e61db2066d5af28f24b02063c19d2ace02bc19440bb83b2000a05cd075230e24fa055c48b0a99028659a8b2f0d222cca04bc5931b95022eabe8ede80c727ec001405b8d2209cc35b402d9a7e5734a3c8568804b164c2ca8274802f1c04164400986462c2a002d4af07f9000e8228eb1000a005c00180091f8e022c01281b10bb6164c8238fbb09090016045801700123f1c0128005035d009600481771f8d001601285c5002e0014820844f000600247e381a51d6228d4055802d24ae4f1c20c8011007211f481f8829068e03c48de84d3075d00b66e9808b00123f1c0018017004a0694965822d24ed00960048fc70116256c00bc0052082113c021800300123f1c0458dd3025a05540a681591f063e7405d8eb1146a02ac07e904702ee005c0da805b004a40fc1a3802d2092018c81e8097075e134c07a8609067e133c29f409780a2201c8de919923823c6c08b82392096154c6a884652085018e69b9276805b05dc016405b80123f1c0bb8171209200b68ee84ed019603342dd40259ba600946949276802f000c0048fc702aa3e0c75880fd208e05646e985dd0eb2005c81f8025807210f41489276802f000c0048fc7029a3e740aa8f831d6203f482385d9209217742e280172086154c20d40179ba600247e3800302b21d6475880ab02aa3e0c0a68f9d017604b40029041089e010c98a903324ee34bc8c6903c800b000c0048fc7002e3e0c0028031236d001600180091f8e005c7c191a7006e05547e28eb1000a022c0bb91b721fe19940d840179d62001481f80091f8e03f4823817709e20fbcab28f9d01ea374c30483df0b8e22bc8218467209215bc2a98c38800b000c0048fc70116374c0028f8301fa411c0bb84f10a920fac07a860922265392002cfc502aa10ec21e81772595000e93b80a1207e3d1c05280091f8e022c6e98177000a45b407a80f12aca3e0c155801d002e3e7401680f3026e))))) (q (q (q (ReplayFast.packedGroup 6 0x5984477404d8eba02e48b49425009a16c42d680f0809b02e4038951b009a07a40d183f7029a0b1c25441e98eba48720c0c75d017245a42ca968f03d251f492e937d030249749be8f4d0eba013c029946f282a3d2c7a885df07a214ec483890283d3013c02a820d0172546c7a282291eb2013c02a81e924823d22106c0b92a3608a4028804f041a3cbc794924103d23caa106c75d017245a49be814b030315942b1935d2ac9052e9b3936922bd02e68b98d8880e71d7402a804f00a601cc6c492011abe37bc8ff8181243901ce05d951b02960c4405c81a9041a0aec21c843d00e60b2c930880a8577013c1d082ba841b083414c82a68173052c05c81a98a62233415440b98296546c336805100a65aac1fd83eb01720fc416593151f523e8c1f08e7e8173546c0a5866d2d560fec1f58595009e059415d81a9074202e41fe83d487e316540a695c687d718641ce43118176052ca2f951b0b2a0c4469f81628743013c0298e5901fa3d4a188c53b00a2014c188814d05964c547b68fa901fa39fa188c53b0b2a571a165c05100aa3edc74480fd1ee5052ea8d875d06220e8429d82cb07e24c9421a814b1e6d0e8618880e501c2546c02a804f00a618641ce83a3086a10f47918f4e86230394a8d866d07420c441f5815107f60ff41ea86c905150ff61fe804b009e265a1fec055009e014c9be8f4f1cc218f40f68f4887ab01540278f551eb2396c1ea937d1ead0fee02780532bfe23c4467890512060bd41358e3f08550fae2ca8051009e014c1f581611e5a39540d4863d01723cac0f68f2e87d70c442ca951b0eba25cc29888cd00a2014c1f593151f410fae02880551f590c461d0951b0eba014402a958d0d0a0c4429888cd2aca0fac21c8fac87d701440278f371e6a395479785c711f20e0a188c6852b1a16541f8831107d50fc62ca81550bd10fae028804f1e763cd472a8f2f07c20e0a1d0d51b0b2a1d74325853b05964c94995967d07e6052c1fb971b08ce3cdc46e83b70d650b2e3ae853b229216544b982cb0623052c2f442cb88260582060d3171b1102ee4a2875f05ae136c7bc80c1127202ec46f414183a205020dec1bd05950c3e07292c285970414165830f0cfe084414b81d1276e281438a9595135a252c30a89ed2e0617ac0fb41bd85960c441b381bd0e4a13fc8a096ee862350fc165c1052b2a41f403782ca861f0744096820505f219fc30a857f2b2a0c3c44d88a50ff605045fe430f8e3e1b440fb8bfc8283050491840a5861e0c42033c6850d990016052841d000a019a19cc1170b3203948c4942d037200c20e1c1c3092e0f7419c439191a21ad40f481eb145a1e642754303917206e494094e6842f33dc0ec8b2283870fac74d41b983860e441bf81171c96416408b8e4b03860dfcb39976f1162045c0dc8019042e045c4c691f703860e3c295849b07da53c438782d925b6195a0e1c1170606070c1d0865323ee20ac07743a1822e39f43ab8f3f0386468c16c82178a56039c10b82a283870c0c08b81c30a56548c1418a150cad0c0e73e87572c8622c479f8117046e06e61818fba822f045cbb781172b2a14ac458829709360e842648f6f06fe348c1fd922d07e206e43018a1e87f71cf4a0a842487e33de44588401052e1c5c24d922d07fa1a1c32b43a1822e0e84458871709361d5c3a883fa874314ac4588401052e1c5c24d94b707e23cfcb8c94c70eae1d441c880ed23465ae41fe4117852e0a9c20081171ef24a720dcc49b01da458a08bd1a308023de414b8717093603b40dc84c500760d5442a9163022e0e821aac73d080a0d54a2443fb87f6083a202d23d22f601a20dcd43f03710a1e28589a107be0a1a0dcc2971042101407691a308023de414b87171a464a4c32d82c522f64b74b5c84d900d2135c88f81e90c7e1b140dc44058b16572c6ec4401852e0a9c14b8401245a1a2c8d19716880348f4212802f0e7a1a2caab43ff8dd610b21fec60507f7004c16e43f186fe3cfa1f5c49707c60ce21d7d45f25890eae16a92c48117043404543a58bda09da1cac7132ead095e12b92ff04610a360088f71111a0e52064cf150db60a32008c49b29e203240084395874a40ba008c4a7003e00441ca8dbc874b004400a908701dd0e56b868617099908be1d680c9216d079e11b85a7045d075e1e483cb0042079a060d64d25fe0cf2023c00b0fd60eacb0896ef008e04141ca80c10afa144c16480e525e5030635886710e6e367c89e809106ce1c0ca1f959513d2448cb6880c0808f5bbc082961109fe0e9402396ab2b2a432a023d611008e0ebc711831503ad0ebe27f836708e2205cb5f836f09650e9633887372c220e546cf913d06ce53b4238857c8183144c5f44047ac2215f427f8dd9071e1fac27f8dd906fe371c1d2804701820d9c01d849d21c20eac39e8105244254f48b187a51142543a1d5c51319b10e96b0884ff1bb615f21cad6112dc6144c1ca89e90af2332a1cac57d0a2613fc1ca89e90b06325a1cacddb04e90e2e4fe89e90b4227ca1c1cc4d04da51da1bdd00d1db10dde29688cc86b31cec177966c86af0bdc43896d0867f126cac8433b85de40e219cc4971d3e0f847f3433385aa14c44f243318fce0dec4a642ed8e1e0a8442a82d524b24fec78c82ed154e19620a0c2f50cfe1f440a08e4086471bec43643198ae2) (q (ReplayFast.packedGroup 6 0x31c096814b02020c740e88a99004e339428a811b00961a540cd8c7106f220ea013cf7918720dc42568607004e31c41ce80f71996191c0598cea81ef30e4298950114b5009e3dd83130dde009c07b96f90746387a0a6c1010ca6031e0a5810119e6031c638867d06e60b3c91c814c825b052c080812d19e6031c638867d06e60b3c9db814d98721924675412d820212b4303815118720dc40a6812d13e630e40258731247a19cc76a41518ca604020a6c10106e204b40a688370f4a18442f6864719d5053627f83712b4504b63ad8647229233ac58e85ed03b2184443587c5009607ca08dc10113e60bdc0a5811b19e633bc47e86531871046e13a80c78832052c08086b1125604b44f982f7018e046c38f9329113620e43388cee818f013417b8517032a1c9492588a3114a20043fd9517018e1ddc194845102e6099444180870b46588a096c1010d0a04b40de8a9919ca01dc28b87251b0a1b4c44d8877034a33ba096c12d0201052e0a58cf3095a13a4037810127d21a1432995010ec243a491e83330aa9052e08084ad00de4fa4274812da9b61c7c44d812d19de098c1cb412da9b61c7c44d8877172e33bcb7681a51531040602684ad125633c433b810119e609cc096874900de527c2c094db0e3e0ae43e3889b114a114c43187fb032e40e43f8824d1cea1e4c3cb847d06e2489c91c869e825b33c4139810119e619dc0a58c71025a27cc17b80912da1052e678810119e619dc1b9814d0b6d04b60968cf104e6040467986770a3e1c949a1947b11362284452836706e21f443bd87fb1bda5a6c54c84531a0e059c8f44101a65233c413986770202052c4f9410199e233bc2f78273020219dc256831d02a21d24037875d172e5bb454c90d5070a21ac3fd87f11ef2009a0a8ccef0bde04040a6885f04ee2a620a6c2ef172d052e17b88390fe65b42080ccf104e64f5433b86fb1ef22c74aed8b96801b0aac0068cf309b604040ec8cea801b0aac006810d8016339a080c2d709b6018a060c35b06c618fa05dc1010cb9028e0cd8caa8083084cbb9804121c2248c46988c31252244412c88c080830e3cbb982130696039c32780df0082363437386ed0dea127424d84bd097647443228e030c361a94b1489f10ea620c455a816900fe16ec85d90311ece393c4e4821d02b101061c7919f01ce037c6c680c10082052c03f4041871e108c060858b0b3e159c0a68d1d28aa084c327840908925dcc020835b07ea191468b86a52c52049c2fa866710f21e8c40a86270176028c0868ede81775dcc109824901761dba0a6c58b0182167c2b383f508460e3c32780e72ee6084ca9a83010c8a515455a8d1d0546010468b96290bea028c33382490176361a060c0df071e467c0608423030903060738d8d071e03040a5c52b153d0306327838f233e16ecbb98ce302d2084c3228301156a1a94b148e4f065e056205dc2130c9e191435289c7051658a470640a385a600c424e90e10e7a0e3c3228dc30e32039c06f817e80ab088c936405385e21b62028c2f50749013e17c83a480834e549828c78807f010401f81f4809b24f4060804f009a35c443c889d102209d4392922109fe011c1b380511a4e02ea028c04d009e35c443c881124420d9c029831d008a2274392804709fe21f43f780c100a201543f0972901450306027804d127a35c443c889d10221c9491084ff008e0d9c26f851f123902ee026891d0a2e24c205cc66f0f95028e4968d5b1239013e027893480a723fc029804d001a002c49a4053ab2a23fa027c00b009b02ec47f804d0146235a026c04d05ee0144027805304d6030405c82210e8a05143d887f9246103060c8804c8173100c3fb9230809b013446240a38146013405d805100aa013c49688c511fe0bdc05c891d0916052a05cc945017224c43ae804d118a02ec47f82f7014624b4060805100aa013c2c88303124212440a5c191076502e602688c50afe028c05d88ff1ad205343d540a391da01344628945009a03040a580a3126214dc3dd82cc8147052c4a28931123a59fc49080a30fca20d487340a3928a028c02891c70171052e0518051009e35944a280b99ef2237a051c0bb11fd01ce37d931c809b251405d804d00e63de447688d711fe52f402888df05fa0bac3f187f3185901ce0518073017245c479b40b9817201cca3e80a322e102e605180b91b36052c0398051009e3ccc47f88ed05fa237c16a8f3081734d9c051c58f00e6028c34680b9046e03940ba40b9814604ec02a805300de23fc4768935127a0bbc95840a38e7a163c1d380a280e702e4343959f261a01cc6c4875b1a6601bc03b88ed11fe245448e814d05de1bf43b7867d05a224d205cc07702a225040288055126224b448a80b91ad6198c40e933b123905460398931128201dc0a884771229054602880531f4e08ac174872d1f5d053649691db226a014402a80530aba23b447f86df2a3d02e60288055009e250449689211b2235d434d407380e61d6c03b80a3926224544a0893d00aa013c6c8881d0f46476c33c805100a619ac47688ff0dba547a039c14d02a2054c03b80b90eb208ac0398f79055216fc4669495014501ce02a80531f9a015402988bd1f090136028805500a601cc05c951b030208ac0268fa502a206a41f8404d81721d748b48595009a51bc20684150132) (ReplayFast.packedGroup 6 0xee0b3815900761d84024872482cf011c39241598e3e1c04381815919ae192401241598236192401d807b0ec21c7c38086cf0da21c946038d051a262eac33882ef0236124c0069713022e1f842af836727ee15dcb73403b8e4a5bbc38f87010e4a00ec0a9c52519f500ee01d81518c8a046a01dc0c3022e1c9438f8701029a148401d8649156206f4682414d99ea06f455240c384f21c92033c8950185012616984ff184609d48d593c32d7a01240d6806711560cf2096c689268901360268e74820701349054087809a021a080c04d100900deb44826d04e6295a012c2970032348c16a811b020200dc005865f025a446c3438c2f219e228c3cf8047054e009406887590002040a096c10100160064621811b0062011c61795ff052e312c33882a701a204b4aa5877d2c020c545a9412d806e348c16a81010016197c34380190062310c08d804723460a5c15385430aaa196c38a857100de1d6418a83990d961e440d980d383ba3a4201bc0190202034c01b81ae81a7040469182d501a6002c32f40d3803201ec6218a6102360404023801901a6312a080cd2305aa040208dc11b0032312c00c812d188617bc3388d2305aa197caff8297189e2d840fb82ef14c2045c1538c2929f203446c9954b187a15d40a5c0d7001904b669182d50032049208dc019021b00c45e041018032313a078c6770df609cc1ab403b988600de0de8a608033348c08d8101021a03c416a803b00320a5c096807b0cb6053445f8daf0a825b6c71390e301da008c01b814b046e09f411a9619052e3ec20a5c0f1021a006401d8d2305aa04b40a68daf1b0609d40a5414d9a460b5401d801901e2046c096807b0cb604346c1828701a2040427f82970cda1d5c35f86870d924b9c4c5814d04ea50fca2d80db0a823ce4a5990b3121a327410c88d8829b00ec00c8d2305aa04b434380f1029701ec51e828682730744688412d8062197c949800b0d16271c145898a821b00ec00c897481e303c4080c03b00320f4a078cd2305aa00ec00c80310a86151409c811703661aac03ec0f5001600f201dc019052e01f438a803b0bf6348c16a82c1058a03c4702885500164b0cbd484bf145604ec4a390b30416073201dc07d0e2a0a5c0188101247a452c01d80bf24b212fc37b836b22c5040600c807d05aa197c14b871505820b140788855025a0434080412d80621a149fd92c4821b0a5c00c807d0e2a0b0416280f105aa043432f803122361b2c9628d770721043615384c70eb1040650c82a681e31bac7c0939d00d1032e6088191141d01f603e8f790cb901f600c803125860434326807b00fa002c07a8031036635dc479403d81ea0cc40de9370803b1a348d14019807a0d4c9758297006200640a580ed019618e42e386f709f201a200cc03d0032539407885fb0259006601e801901da59c41a980310202444200cc03d06a64bac14b80310026006400e814d0dd6180c0e38d8d0792375c1e388ad111a35fc047809909f2045c2cb92cf10a61a1416a865c829b00740a5c35325d60a5c07884f709e20d5437b40f18c720264078412da3ee1eda086cf790cb5040601d83ae807b043400f835f002a0a5c00d835b025a01a41ae91631a621c44080803d0cb504b6086835f06ba005400f801b00420a5c018812d247a38c48b184f9079504b61ad829705865c04698410d9a460b04086411b9a4600c41d5410da5d604342e383c5079201a404c862d2c3904362788d2305aa00c408683c30cb6197403e807b1ec2070c00580f4821b0f1caa9829709ee444a080c7110c6e1972063ccc31a06283c1048bb481673014ba18bdc81271a2c01784b4804f532c16f82be801b024c6798f79001a024c67980270c9630e2006cb1d19d600345f9809319e6009c61c8b9705fa0bbc73587dd0fea1fc43298cf0812702cc0498a99037a0432049c0930e0a2c74a9686d3016633940138c39001606e46738ca100de053428b8bf30e4a56648e9889a812702cc672871b004e30e4049800b19ce041438f82972b2a228c4528bf3054e1e7c3fd80c701a23284292819b2f46041c99c89f28127002c0498ce68167002c67380b302622fca059c00b19ce02cc67894db0e36009c61c80c704e61c7c65088a52f461fec08d40b3a9b61c6c0138c3900f6339c67781051c4656541b38bf308e2031c65040938e3e226c431929519dd009e01383cf00622fcc67980b30e4a228c3cf804b012627cc0c89267020d024e0138101163a024c67383cf00622fcc063830f194104060498ce7004e097c6794093804e002c67940278202190c05983cf19ce1bec0968cf10cee278c5f980271942052c46683770cc6024c4f989ed036656fc67282f71b624d220a5c04b19ce278c5f9812d19e2009c650827301663b6c07b85370a5a1e8467285bb1db904b632381018096040208dd6d113e504060808ce719d602cc1e78f79163a07640188bf300c6009c4f28ca10e1e1cc424d85552b163af2080c3cf006219346788ceb17e63de458e805b19dd03de0b78ed0816713fc1e7892f2a02149c2918511194233cc6728ccb2a461d742c8849b236a3ddc3f08bf30126339c03d86431ca60e1c6788ceb081e09cc5cb82ef29122c74a9e83ff0655024e8da87e123121d74497860701260b5424d870f067e5e54176825b109d009e0a68c3906e2))) (q (ReplayFast.packedGroup 6 0x27dc74a89e680fb003432b8597287a034403f80b102ba0e2c01d85791136218c3d6807900ba37c203cc7472b2a4d0202ec03b113621dc00685790b2e50f4aca81b300ba22e4b51854b015208f43058133009101760d986cb2b6607e471e8d610225015e01e868d0d3a01d42cb8389279e0c2c6f688b10c8a015c04f943d00f214e402e4079a23e0fca02ec5bb01be0a5c00684bb22c647f491e854b0152105c2d282d3036601fc0ae838b09ae08f401d860b0266056444d4057807a1a342cb8389279e1cf46e1849d25e204aa01ec057071200f4b20849d1b86438439e82970602039c06f91630cad015e01e86a3071205d46e188b12f4635cc929848e807b01f401e86a327ca1acc047970b2f46504201ec03d0d12248c1c4859710a24acc06e8078807b01f47bc81dd02ea0e242cb805700ba447c35986572b2a49acbd1803d047a4b9cb39943c80af01f47bc83890b2e10fc0a6874f011a015c0ba959505165e8c0d9803d01a6024202bc38900ae04ac960409180ae294a046cf790cad01f604894b1025a469c24f8f7902ea192469180e505a601f4a059411047a02340fd8e908123030434480908183127c00a801f00363de40ee83890b2e07a421f86570e2a0304162923d22e907a6096849f1ef20e243a784390cae005400f801b06ca458a096c49f002a007c00d8f790b2e1a8c34e812d0e9e45d432b41dd83ba194c32586a483bb0774acc81dd116207a43528635052e0b4c1dc41dda58a07740f4c6a30c920394934941083bb4b141c4859703ba1a7409684410e9e195c23283610d6507762f380e5282105d6a7481748393163400641c7820a06b20e1c4e1016d06de33b89d4835b00c40d641af985a2ab20d6c173165906a619c8542834b253c05b41a38a4602da0d0c1d1044906761b3836f08e202da0c2c02513c906060928024803302dc018801929a905fe1b880b682fb0744ab1409f804a1a3489f8715052e14d418b834d22b20e240ee86ed013e0c2a0bac17d109505ce155804482df0104012416987ba02da0b3c469112d0596a8483131ced054e16f80770d1a16542ab95610f52352404d809902a65a441a892d7024b01dc39e8393039104362c7868d00ee10241be844681b302dc012804b2a120c4c76940b782d226fc0188bc1016e03640b38647189a05bc621810d0eba049491e87590ae257fc07840b7806200949088031004a03644668125021a1c3c298967f016e37a401881692c020364086967f02ca57fc4d88c290dfa05cc59c8b5b12fe05bc32381911882216a0b9c03102d258040bf80d9021a59fc0b9817501aa26fa0bfc0d9006204340b4967f02ca57fc61a8bbb136a05bc3238191188601cc626417582d200c45e08d7b137d05ce0b4802500622b544b48aed0322035421940b78dda02dc4274169804a00c4086812501b2546c90883130105043601280311782059c06c8647021a05cc62186fb15e6313413986772bb62d82086c10d0ae205a4037417382ce05be32180d8821b30f40b380d9137e04343218c42821b0654086857f2bfe01cc0b78c4c80e740e43fd807282df191c06c416981b2198c2d44167988a05960188bc102d205cc0128af302de312c0b3861d024a0364aff81d900b6018c62688cd0c9a1d6c19c8165188643a4614824f183d05ce0188bc105de2d820b7c9bf02de043617b810c82df312c0b48167024a57fc0128af302de310c37d86710ee21dbc3f991db00622f049c78b6082df00c406c864d16c231345e0827305de05ba0b4c0d902d21934626810d14c209c417a8b6102df52240128af282d3059c621810d2bfe014453041678c3a009457981d9004a00c42b8812501b2018c46681650eb2372c397806f187a4504b644165854a4844041412582ca03643a78757074e3134018812504e62f02092c1650d1600c4012921101b21d3c3ab83a7189a310c37d868d0cda043460f8b6105de43bc09285770b025cfc00682e7185105960188bc114c2312c0b28c430e162d820b2c75701b21d3ca138c4d00620a2c1c1802524220c4c32186a525d241ba092d5ff183e068461e40d9824a313c01280d882b31ce42bc877082a70584924816482a34cc42e8414d8712110209ec1b31aad046e93582e28187193c32684290d16030c8d1829f004a5352061c64f004a193421482d90d1619040618e3d27464bfcad986cc8187193c03d800b0c9a1904001819d0006345c0ec8af115fa11cc1bd4091870e4aba017c593005e5caa024c03b11361be4994877080771c94023803b0092462408d80e5116209d2024c03b022e0124048815102990246292872480931c9438f870102a500ee0b4811b0e4a147c005803b1982030c0ac80490e3e1b4465a809127d213a4346837500ee155c0db836725f6218c4438cb5123e56545ee803b19821c6c07692dd00465a6c0ee8cd081235654061803b198232d448f8bdd077e1c9438f86cf01e2277c04882ef03fd024613982970cee1c9427f871f0d9e024444590390d1e0624153945b21e64b349738aa080931c9438f87010e360124aca871f0da21c9409e816902b200342ba8bdd150653e432281f72ed9056639293a929f104f60b4815902ce5654392815905ea04f20b4c71f0e025c4c39241678e3e1b3c36887250236191413b976c82b353ec3924049a88a329432285250299) (q (ReplayFast.packedGroup 6 0x3a478b40378ae6145c0c140358262024c0538105007622843bd8035110a044a01ac105007622943fd88a10ef61f0c04981bd0b8a00d4088841900ae0f3c05394bd006e4c44194824d02d6044c8618453015a040423e4113820a00ec44d8863012600d4aea8d1a821b4b9400640a78126041401d889b10c6043204ec2692b11024e01a94bd0c0e1be402b86c701261714082803b11361b54538803d00de2aa43b8409394ae28fc02b83cf006a52f455d8037154a235433b81110832041401e803b11422294a7d877b0ff6065c3bc92f72d3640e417f806588a638dc026403580ca00d418a92bd024252f437c809300de044a049c0930d0a00d418a8105297a029c372800d014a2a0a049c035062a4af409094bd012500d6082803b114a1fec09087d110c652f40de859500ae0f3c01a809d246247a40c4805f267a53648558d46806b06f43428d830dca00348ea8419037a171433f86b106ce34b41fa85510b92113c1a3847b105246f440183b11be200d405296b68127181c37c8c7d01261dc2090c89b0076041204ec057008a00ec14b889b10c602745ee8309148657545e5411180ca044408e803b114a1fec450877b0f86226c14b812117ba0c245e841218242323c1848cc08243015c1e7812114e209c444290c31b4e4ad422980ad08fa09340b58101904a00fc0804121a97a0c24a6f8a83006e068208ec09d00ad044638d8607038e5d3ca5e811d11361c9438f94fb0da21b3c0888276823b029c38d82d9297a1be414581110ee200dc6fc411184be5d82053c6710cfe2ada032c05701c2081401d889b10c60444032894d2baa269a032c11102e652f44b18205007622943fd88a10f86226c3e888630cfe07448ea8c2d260248c4135817d23d21f4c3078225043e07c401580a700ca17cc122878b03b50446102803b114a1fec44d81110282081408e858315050476363803b113652f437c8113ae921dc2088cbdd0b06295c01d889b116a2d3a086d5d51815039602b80e1807a09d2052c5470aea012204ec5352d55024e53885811505010e0bc8e350e7d00a61b680b6800f1d3c00382312482080a003c007055a01c2003c28304f601ac03b8227000e0ab407284d722e608f42d281bb0e7a003405485bd0aa610342799351082a172422585510052152c0df83450086173401a824702222e82038c7510e9e583c8c1816080d700c43b2802710ea1654b95842901ba191400581570125009e16f8033261201ac2d78031063603742ca81ab01c2423c8e584fd0eca5e3c16f8d11004e33242c38cc327c23472035c031063603742ca81ab2612038484791cb09fa1d94bc7806b184604bcb178657030e1ed416f92ef221a170c052809d284a09740f3803300be01c468892dd039e1b9c37482a701a2494c75f83f50b0e330c64885810f7a12e2070c2df01c24c24072c73d28de0a72070c5951aba08b4140827b0356058407097851e1a4c22070c1350ac24c2206ec53b2a45036e15581711a2d034e5a090f6819b035487385072755032e018810d2ac1030622f800c8163175c2ed823b263d0246006815d1d0d0066608868d128e04ec03b8d11012206240cd949d1bee340c08480e501c2036c04f8d1f0cee0064a2a8bb505de34742f7838510be218443184a523b6221c08e91c728b22cdcb149175019e46b2048cbb502763444048809f1a3e19dc608833b0fe6347443185ef07090066377873d02a6006204fcd8303020592048c13b1a223044048806f28aa34742f78bb505de217a048c077007a03940d484a0811b283c018803d19861a344a38091011a51545da845f0ab6353c2c682f31a3e5b6c011812119ba324c24488590cde3472048c68d00ea004cb07408d801a1a345da8a0f021e00c401e8cc32cf613541de8d0280ff0f4c1f980b680fb00f4037405d8d42003202bc02511c900b6016803d00ae573403f8d0280af00b47bc95cc805b00f4016805700ba2e849e185e1031201f401d8b711136229441987fb0c0202440468991207225f2048cbdd20722dea046d0e701aa160c5c3849526c901f64b7945516fa2e244c983e51761017602b803d0e7602344b78d03278617840c4805d17ba01f4606405d92de0174b34832880bb1fcc419805d19b90236016803b114a1fec44d803d00fe4f0c2f08189011a31440489123065102465ee8be5133a19dc11c408da78617840c4803b113620cc0468bdd21ce26b2046c5130e060bbc046962d13323302046c999141901fe01d889b106632ac66990e713f901f65f383e51355017666190e7141d015e7bc802d8c0e081402b800d0b1a00b202bc07d0626015c99581b307d2017203ec547007a0c4cad7807d265632ac0d9838b07d203547c5889f1ef901f618982d90536032c8468fd4807b00f41c488b101990176adf8fe280af0c4c16c829b211100f601e868d0d3a0e24458859700ae0ad429a853900be37b4109865700ba52ec86986cb036656cc71e826e80bb16ec32b85970d1a13fc18583f51bda01f42d2875905661b2c0d9805d01ea3a8c7e981ef1f8101762cb85bb0b4a0acc006803b2a1a226c45188451002017403f912713de592ca0785d1199d01fe0069371064e1744a078ccc80bb165c2dd85a5056606cc34687590d9656cc0fc8e3d00ba4dc47518fd303da3f2a02ec03b113621dc006805d1ac2) (ReplayFast.packedGroup 6 0x2c5b6404d8016283a024c00b197d011e0058d1c808b002c022802f131101160058a3b0852346201dc00b06ce0dcc68886450e6a0a4c05d403780162cda01ac00b157900ce24e800c803b023c033400b8016015c00e803301c1007601a8033003a5e0400e803700764fcc00e84b6807700cc00e979c806f00d400e84ae806b00cc00e8a01006e32d401a804719aa1c0c38e889b1066439a01ac033006e015c01a80450076226c419801d196a2804bb6891b001a4ea4b6d829712c1011600e8037196a00cc01a8a01165a1c14bb6871d113620cc48d803f8886003201bc03301c900d600e8d0b006a007467a8a0122a2064c29287251136228c400801d19ea280437c8057037200f40ae8c832b9e379cbbd90d31a1d00d600e8cf5196a280428b8193031900ce01a801d006600fc6858045003a2cb48c8889b108a01ac67a80570092003401b8cb5007a0ce4641809119a900de00e8b2d2322226c01b85e28093007449b85e30b1e001c34680770196349411b4045ab2a00d201fc01d174e007455682f115524fcc01f8057003a4fcc024954b00fa4faa01fc01d00ae1c6c0d5876505125654bb68cb5165a09fc39287052eb62264856883d09b900d600e80330df20114155803b1136228445287d10f861dec3fd803515521e1401f8057079e342c5568c05035e343c33d90c305ea48c4683824d0d2602e40cb816b009a021c3c9925f08fa08541864035806600d4346869700ae00f4022829728b601dc01d88a50ff6226c419801d1a163014687976d196a0da468287151bda1ea41b392bf001a2e9c39e811f06764b7c0c48565293900d601980572f46011401d889b003a1be46858c051a1e5d6cbde80b8806700745d38075006601d401a81ab00e20034032803b1136211441985952d7a42c427f859f0ab20074ad08cb480eb01c4032803500ea4b5400e803b11364fcc37c8057024a047464d80790ee20bbc6024079803a5bf203ac01d001a54bc03a84af00ae00f400e80a5196901d601d889d003a1be463e811d2ade029462a4071806a047401a873d1b061b9433692d500ca00ec44d801d27e61be4aca952f2eb61dc2032c04500ca003422f803280cb00d42ca801d0e3606b40228b2d03560c6c2e7930919aa204c65a403580ae00d400e806500e200f403b8f3d0b364b6ca5a80d1008a0d9c01d889b106630ec65a4071803a00cc5d3804500e20074602803b113600749f986f905de5bf43b84071803a4faa032c01d19e9012600e84ff008e4504651403580ae00d40228763009219b463e9621227243a401e8705001a1bbc8bb94ac809300d402b801d27e65e8c037827f003a17dc5d3403580ae007401d889b0092568401e952f00690126024803b113600749f986f900de1dc4aca952e809300ec45287fb009256546004049803a33d400e819b24622ab201ac01d27e61be463e93eb0ee1009e6e1800c803b0074013813700ad009e082801d004e0124098803516dd0126aca873b004e012401d88a50ff622843bd889b003a1be4133807105de1dc4a9b85812a22244c04e851f032e015c1e7969b06761fc4032947a80e3009c00e934d17a100d601d889b1066218c38d92670191009e00e8c5d004e56540384027852e01d401a945b29be012400e81b70076226c43b8863113a181c37c96af0daa1dc40068cab004e509465e9221083e3584a5f808903f20ed40e6838c80eb007413a404980ae00d400e81310076226c419889d0df20a5c15380d1009201bc29480750612314c25c860701662dbc177965b0ed501d600e8297006a0a9c0688131009201bc294803b11362f746558b7f05de1b5462e4071a4262f72024c2750d0e36bc06b87610c9201248ae80850c425a32024d46f082a487401081552c9100b69d4800c803b041401a8057003a0054010803d052e0a9c1a489e0803b041400e8057007a0a5c01a803b113621dc431868d005a19c42f7922106ce17c415396db2c1e01d405f8022805b1c6c01a81050076226c02b801d00e200f434686f9257a00b402480d70ab65f1403c87452e8901e6be292bd113a226c30380ad0ed5012602b802d0b2600d401e871b020a007403896db014e01d4011868d009210fc88486b326d2026c2c99595069e3d84a5586cb0bc90126006803b113620cc1b38093008e4afc65e402d806a015c01e871b020a00ec44d801d00e25b6c05380750046017c14b87ad0c0e01bc0678093086e011c29f9595054e00b4be2964b01a203149718151009201e41c540cf8e3600d402b803d020a00ec44d8833003a01c4b6d80a700ea008c14b88a50ff6181c06780e9001a5654be281b32c9608f407580ed04c60ca41538bf9027e2f72076c03d03961924894853f02ce0fca075c03d223e0fcc076853e81d3015c082801d0e3600d401d889b00e2029c01e96db00ea008c067806f00be1eb4346858d0956117c21f97c52c96101c07580e92c3604240a28a0a81d303b42e040cf806a015c01e871b019e52ecaca8766819f01bc95e803b1136181caca97c5009202b61918b30814f00d402b803d0e36041400e80712db61a34b074071852e1a34303859b00ee5584a2d82d300e2440c0a9873d01ae047c0118237050a20ac0b080cf1dde195a038c2d300ee1f54b4880a70e7a01c4b8093672abd029e346819e803b007401a409381da)))) (q (q (ReplayFast.packedGroup 6 0x1dc43f9814b0d0e07246f6843f07ea36dc07a8325009a0b9406a8142811f03a41778ded011d021e0238011029601bc0438d9e815b021400880c302260dcc2c086fd02960294343809905de1dd43f68655006e0a5c15380d1119612e2008c0850022033c058807b196600d4080826b00ca029404c80a7015a436a058c035014a0214037809900ca019c37e9470814f15d403781371b0501560fe80548023004401a804d00f2019437e808504d6026405280752836019c03d810121b100460678079006a01942c082d1022604040758011013302640898671008d026602386750132030c01a409980fa19bc023409582120fd40aa404f8212167c08640398e621554325854f02f21542011c341046d006e00d81128023011c052814e801f004400780a7006202ec18982d900963b4a008c041004619240084023801e06e4089852b01da450401187430035008e00781b9031a003c052852b2282048408980ed0bda00f40dc80c50dae003c29591410242044c07685ed007a06e4062849b099204fc39c81a68023004429580a70936210c00780410cad006e0908035009e0132008cdbf001e029c4c68656801f1c3c2969523014e126c331800f067e004400d88c7007a06e432981b303020a2cac5826e8037004429680a70e1e003c19f801b013221ea00dc52d2a46029c008870f001e0cfc6eb884f01be039c331801b093650843ef87570eaa198415086591a62445407290750161004629680a70e1e003c19f849b10860e541e1801128421d543a8866105424452008c52d014e1c3c007833f0786126c06f80e72a460c4c7c08e4b17d5003e331801b0e1e14b4a9180a72312526c6de928d03661d5c2b8813f06ce0414008800f1ee2223404a83c1004604a401c813301e6252c5058d9f140104162968dbd0e1e029c24d83ed02d90256296928d1b7a006c38780a70519006e387852d014e1944321801b1b7a00445d6839b070e025482c401b8c861f3c328870f0a5a548c053849b01ce037c19f818121521bdc14c81d3003649ba04cc099230103ce3dc8e5702ce1d02072d1a305ba008a053c0a701ca194401240e5820a029e7bc95950226045c012976f1ef2039408b8f79031a0094bb7849b022e3de4090803d018a029c09b813f280a39f42f58367014a2192053c6fb004a5dbc24d81171ef2048401e80c50e721dac40880a7280a17ac0d340a78ea2011c9fa8e7c80d71bf4035408980ce066c42d402982821664032848b0dfa02142ca80670b3601e404487390ae2029c08988cb01e646ecb1c802901a2048ca38803481e719e4168807c814f0194465856a811301d4043c2ef010901ae2ba90e480af01f423b8066808b0224139808e805f195c34580a70cba468c1488127046207e432b868b024a00bc03580dd008a03b402385f50e72048434586a5017e047433480870122015c3e686fd01e5049e32e86570d16468c1488125014e01ac090802f01ba098c02286ad023a02fc04480870122015c35c86fd0e450476023815d017e0fe47c696db041d029e09380ed008e17d404a86570cba0a44017859f0b66054405380bf0239049e07680470bea197432b802f0d161d9405f86a5032e1bac2fe8d5d0272055c23683a90776049c312886f10ee062c03c41978d16186cb2b839f070211b40ab8138831b040401a4183891607820afc139029a0b6a006cd3f001903760c1803101ba019401880dd02be0354026415f8eca16540d5815f0bc9061e231815c82bf06ac068859502be52e4611418381a20b24018412d821e04b20c0d37d109d02de1f380b682f30f5c05b417587b202da0b9c3db016d05c61ef80b68097012c05b416f8a3a02da0b5c479016d059e1f180b682cb142405b41618a2a02da0aec5470819055e2a384148253151c094400d8ad200320aac56d0019054e203800c82a316bc006414d8b5a00320a0c58f001904fe2c5800c8273162400641378e7a003209ac2d52b5d046e999811a800b113400241338026224a098c2ef2911011604d80448083194402040ab8aea02aa097c6fb1101045608a839c825b1cecb22412baf4600c2092c55b001904860968121024a00f40c241218242565c095412d809a161403c412b801a15e40264125809a160c032412180ce15fc026411f88e602da021d18d008502c6366846900fd010e058809b26663e3c058809b0d0e49ac02140b181361d840bc868704a5026e018931f0c920a0c3b1809b04c202c41a181c1112102c604d832d0ec61a1c91e8759016213d4a9292da813719249348f0b2b261d8c34382830c92047c04d8099270646143ac80b10362549411b411f85061a1c157411d909201e206dc4ff2385002e00580da8227002c68840198016006204fc00b013d0236005808c8223002c4aa4105801605ba06cc00b01b104060058138818f002c06340418016010207ac00b01e903b60058d1681d7002c2c340e9801625ba072c00b04910386005824281af002c27240cf8016115a065c00b138d03260059668818b002c55540bf801658a205dc00b2a1102e60059376815b002c6d240a780165322052c00b28a9027600589468127002c4a140918016316a047c00b179d02260058c8c810f002c4e640858016304203ec00b1a3d01e60058c9080eb002c5da407180163372033c00b1a0501960058cc280af) (q (ReplayFast.packedGroup 6 0x5e0128031057a012c76b4015800a009401891b5002a581415e804b1dae53940eb83cb1daa49dc0bf83510c9a13ba00ac031004a0c4cb2940119da640240f790628017028c5ee40079ef20016002800f000e01040c240078042004400d801f00ce0044026800701d20484089802100f219f4002800f00e2006437d80a500ea1dbc89a9583027e00cc00580270992034406d804f085d002e0028007001600d403a8011009a007c033800f00e2048408986fb01d2008403c867d014a1dbc89a9583006604fc00c941b04c61dd43eb87b10d0e0d9c9c08d67012a056a005c011000e007c07a804d004201e41088061001608440c68011000e007c07a8067009a03a40908113004201e433e809300321bec3ba885b0f621f5c00a8ff1040e11bc00b401f8022013400380e90242044c01080790cfa007c00c86fb000a00a46dc8189014a01d43ba885b0f62008c01a818d00c2368417281448047007c00280291b7206240088019000e03a408986fb004201e433e812108e20294ad2837f10b60bec01197b480530044010801a803f007c002402380d2118caa94021800a00f400f4011800a003c0088184803f003c0c2401b8032013400380e901c2044c37d8121014a1d2c3fd8007032203241944019800e021200bc6fb0eda1e949018da121b2219430980af0be60b8200ac04d006a01e4030818d000e021408986fb000a067407a800b04d64362005c007000a1ce409f8033010204f2003d5950062001c0088015013600bc0054015800a00c402080070022029400d80ec80235e8c00240078022292400380310017001401e804102261bec07080a500150046095800480170484002800f00e201e4026811100ce01d402b850d1c2d001e002800f0eca00c429a85910ffd001600880650dfa001401a8007002e002a008c01100620064322801480330014089800b006a09b403a96ed008d005e052805300e9001e008800b0d6201bc00380190226011c002803512b201d2003c0650b0201e2002c0112b2a00dc0058011000e2914089800500ca01e400b801f00ce3c7c46596ba803f019403c8011148a044c01880dd0046007a00bc0650022291408980050062005c01080238916122401680708043037403c801f860e011a00bc065000a01e42c08011148a044c075861d1196005c36993e1008d005e00586b100ae019c03285810126026446593cd10ae221c9878de72b721af40cc818f048201d408182950f2a1e5c34f82010a02122c2d5400780161ac4008802f01da392c00a8007006d005600586b1017d001e008803100de002c00286b100ca01e403388cb1e3e232444788870db6044441984b11c5e00ea002c0050dfa0192002c007002a004403a8007009a0bcc05280650242084404c801700ce48ec3a5876b0f3a215c3d98835003e232c0c980d510b2568c2e98107029212340158004803f0194b3d8074802f1a3418f8125262e043c0544015809a00440468121008e004403a82f3014a0274032800b01321db43b787cd226a476c6ca80ed148a044c95892431b3e07e41b39595069e00dcab8829504aa07240a9830a800f1a34008800722d201dc2cd8023002e5584010801f002a0f3200bc059017a08ca005c07d002e0044aca8011006219240058036802f019403e8029002e019c00880310c92004404d82d300f6044c07685ed006a00dc03881d90a0e213497e80790002360a00bc6fd00220b4c018809b0132029401b807500ce0a5403d8649022606340af80ed0bda37c4245801722fd00a603e85190052034406a804d008e004404d807505a600dc01a92150efe5854089818d05e2026403c80eb24da0154a53886100be05048ed843102c500a600880310c9203b400880290a32026c02680350086440441b87a526020b440894043813604dc0a080c12d5201e40238113031a5032014c011013603b42bd80310172064c01a80752cf6030403c806102921ebc40893010c9e044a011c007060a0cdc19a8022803300c4b588645017e1da2008c01100fa019400c804d010a026405293130fe609ccb6840198022026401480430032019403c808500ea0294177842b0ef61e9401280c90d72011c05f95ed0c8a044a00cc0750022010c0148099004a011c02480ed017e1a9400c80cb0516195c707804507ea4c0a024c0250c8a044c00c804712b200d2022c6892c9e4812021c01100f900a603a8085006e00a4021829505de01bc05d801105b2012404880450aea01aa024c06f002216042bb804904e601ae06c800b01a600b406b4043862602ec008809905b2384406490ee80530c4c05d8011013200a400c80cb051623ea014c01100de00a4346813b0d2e0b64ab085570cbd00a600880cb006a5b74023401180ea00443438087011200940358029011e1d8496a809f015a48742ef80430a5e01a40ab801f1b2d02b60c3895700d1023e03580870022030c08980a5010a019400c88cb00f20bbc2ff406b810e00440618cb3022603a4052809902421dd43f68065009a122c08780d500d62614063821b2c720fd40c4836701d613fc4054089810e00440618cb3013202ec044812101d200dc096804c811300440618cb311c202140378099017602941778088810f0044061811300ca02b4008814b00de026402385ef010e0d9c047808500f2029437e87750f62) (ReplayFast.packedGroup 6 0x5fc038805c814f00ec0038077015901c6025816f018a01c405380e300f6036c04bc0a90aa9023e01d8007002e01e4041868501ae0022040c08f019e01e404f8007002e02040438061012e03a433e89b8819f00ec00380cf01d702dc05640cf800e027c068805d00be012c0b780cb81523bc2047c00700ea00ec04780cb013e012c06780d112a63b82047c00700ea017601d80ac807300e402e400f801e023a00ec00f0039007e007801e8007003c001405f801e017a053c00f014d009e007802681d3003c0e1409b801e026a073c00f195501be007806e81cb003c08a40e1801e544206fc00f0985037600796da802f003c00b40db807245a206cc0392159035e01c90e880db003c03640d3801e219a068c00f07390136007804c819f003c65640cb801e32da064c00f1971025e0078c5c810f003c5854081801e32d203cc00f198101860078b7e802300e4346806700c2025c2c9808100f205ec6a88011010d02760b7809c818f0644066409d809602740358f08818b47543e0817c817302e405b40c38186227c7be80fd1d31030e77384cb1fc1030600380488157003c026827319810026007800880b3003c02c80070ffe1654004404f801e0134283804e80bb211441980ab00b902fe0ec8034817b1a4401740bb801e32ac37e806f000e2c9c78795dc817309b403840b7aa2a00ca05ac04b013902ceb428064815b012c0b780a91dcd002e025800a811f005c28c808a8007042c001407f811e000a01dc00711d10016021803b0dda1bbc002825b2e0100ee0078043008a00ec3db80ac8077001c001803b00fe02cc316822e8167010c0c24005800a000a058c0911be9002600489de815f02c4057816702f23b8a058cee5214205cc85240af9dce05d485140a381462bfa056c007075902a601d8002814b015c0c2405f802e05fc03b403980be000a00ec19b0a320132002c03900090046008801c81470044baf409f8c9a001204ec0f70009026e00880b2812f025c002409980221e8204ac01106a1024e3dd800481230044415408f826a0012046c0110bf1022e00883e881130044b01408780221302042c011297902060088f6080fb5984002407b802216e203cc01111cd01de00884ee80eb00448fd40718022400a035c0112b7901a600895be80cf533c0024065aa360012031d49900090186995800480bf1cb400240598eba001202bc70f000901560088bd080a700444d6404f80222fa2026c01117b901260088312808f00440d940458c860012021c64b000901063238004807b0044145403b8e62001201bc01114ad00d60088ae480670044607403180223012017c011181500b60088c06805700445fe40298ca20012013c00913b5009600880b50235007e0b781a31955003e0028003001e2332005c16f1dcd00260088005000e2c2c00584d317ba0bdc0c2864b0012005c15887dd0fea1fc43298cc0802f0044b024015800a012c73787311cf1002e005806f0af2006c64b400b802a32d40028651004a00140088c970ca219345ee82f711d2581400b82730fe21fdc3bd800b0a62190c1da86a50d763ba40b390a680170044655800b036605ac7ef4017800a1934660401580222f7400a80171956325c00d873901e1005600b8cab192e001400a82d5003600440028bdd161633043238cb9136e2dfa00dc0050a621d7409c814d0bbd005e00b801117ba065417b94df00e5005e0088bdd032a1714002801100060b546608653036623a402596051d31004624180048007348c002800304960c4a001c011004e00143258011038a001401580290c8e23a400b8ed30062000c00f908102320d448428639003500ae01488e9002e0044007801f210228dc00281df0c8644ca00fc8e9002e007c7694029802e23a4b29402783ca005c51b40238ca60012008c00504960c4c00b8023000609440084023802e075451b401b82ea420a00cc1d90141005e0028459000e001400b80190ca2012a00cc017003249d419082a32342051c00d4019800a005c326828b20060064763401b800a005c326801507d2006c76c4017802e49e4011804b002a0fa42dc81b303263a5a00bc01507d2008c00b960302ca14f40258eda8037047c0b58c8e802f008c025800509de008c007960502fe00541f48161002e47ec323923d1db63b54395839d004e45a400d4027804e0fa200bc005004648f4277801507d2187432c875b002e003c726960502fe012c76a839d0d0a43a4013c5b909c606cc0c980d51cd1005e30e802309de00541f48027002e012ca7283cb1bfe3b748089118804f580c38383e902ca187415e85ed00de58140bf8489096220dc3d287a70f92184405b81eb0c51008e00a83e90046580c00796050a32001432591fb00c6076446d89fb0a66194c00a80272b7a426c1db95611e4d009e002864b13f614cca234023800a192c8fd801507d2143403189fb000a194c325952724ee0fbcade808a80430014980886b0ff61d7481c8319025d007e0b89084802b00143ae80150a7636d200dc28b09de400c0e89001003309b49534015800a1d740188025247a005438686430e6614dc00c960509de012c0bf8ea51daa07441ce90d52005006600280250eba005438687330a6e190c0188313146e004431d921f2266069200ac005004a00c418991b5002a14dcb5587bf2ca6))) (q (ReplayFast.packedGroup 5 0x165400b801d0d1a021200ec00715fe016c645400d800e121c245814d0019004e00785ed000e002c0008013003a005403c8b352daa146407e85071576340466d80db007e007e0c18c8e803b006400140138006004c00cc0230065004e00785ed0016000400c8013031203e400a800300f234048b08067191d004e0078007001600049e980150df62cd455d80db04ce038400940198df6001c2e2819b00de4f4c00a8b351576036c133801386b22eca007c00b001e005468a400f802600b400082730152003c00c801d0fe640e4a0e8cfb031202ca00ec0051a0a004c06493cd190a00e45588d1312b22eaa00cc0190059003e0028d05002600b4064800f01fe141c67d8cd70b2a005c00cc2ef1755005e03e814d0e7215d40394013800a000c06486fd005a34140038b2f140a160c0118d150cee08fc5d5400f8006010c28c80c88017000c06080130b8a001c005800f1c96146400e8e99004a008c0558ec88027000c003800b09fe010c00980570046005c060808b01065714759821700323b24139802a8033030400380910132006200bc0030026002c27f801f01b2005c2da85e0802f0014003800b09fe0304077918100da030c00b807701460dcc74d80fb1ce5007e0bb80072302514200cd1810185004e0058013000e012400584ff0032141c044807f211a030a00cc00b09fe0162009c0e70a0e334a005c0a90006008c0018043001601ac00f400b8006006475e80131dee002c0218f090c4600b200fca2d0033000c005800700865934ad68ee71e1201d400a80bd0065004e00180050016001c021801925fe078cb268ed10026008c77380d301723bc404d868d04ad0066001800b008600b475e800b000e02fa005c0030046002a00ac0230005002e001804300163b9c003964d016228b2005c0070006010c05b807504e63b4403592ff1e123af434881d9166500160148003800e009c35880a90016005c0b7804b00060114002807504e602d404e92ff00323af2001c0270d62000c32c4005808a001c0058075004e1ac4025801702de02a4352802f0d223c22001c0a9000e002c00b816f0aaa012c0528185000a01141ca805f0196000c072801501aa01ea005c03b0106009c35880a90096002c773804d003e09cc764803d012a024c77280af02d23b8406880451759009e01d8007004e0134075804d00ba027c003805f02de012c06580d1008201ec06f80d5015239e2020c09700c5009e040804100e202040028007016e029c0478026814f02a400380b70076007c0258ee6811f02a4003803b036a02ca013c05d004d02060408071800e023c03880b700b901c604f8007014e) (q (ReplayFast.packedGroup 4 0x6a010c0a9001245847e48c8f0126011a00ec003003a5b540118aba803b000c003801780462cd2009c00d001e001c0058001002609cc00b801d12f65b4c513401dadaa009200bc00f001600040068013000e03740f18273015219dc00485ed0df6005c00e8021116e1a9c1b9884d13d221a4a54801a8043000c00880090042031c4e7401d8152001c0378069008e3f246d881d901e225ea00bc00504e61ac4054867700121bec00580fd0a32141c00e80170043000c00889cf18ca0bdcb68801b02b21fca00ec0090bda16041b981e10b3a122c17b808d003627a2009c003015200242f68007006a014c14780d5006e03740f180130a32013c01580110036060c02a4013800e00d4147803703b2014c0548009116e01540498069008e3f22006c005001e001c00580010026003400e804d006a1c240ec828f006e036c02a809b0b021a9c9e688690fb61fb497c82b6803b1ac40548273003a00f4704802503a20bd4028802100dd00960038a27026228fa00ec6b1000e036c00e808715fe4f3444380a12d350076139805b02622eba006c007000203fc07e801d0a0e003458b804f00b6336200ec6b1000e0134055808702620182006c0050d621464006802b002f02ec5d0400d8bda001c2ca8065001a078400b8055006a1a341478036802f) (ReplayFast.packedGroup 2 0x6010c001800f000200140038b2d0062008c687827302622e9a000c003002600640018013001e003400380dd03c6005c001801d0bda076400080231419000600180090016000406a8191019a005466d80a9004214646808011003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39686 : (runProg 6 (evenMask 217) (s39686,get4 s39686 0) p39686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h63 h64 h68 h75 h76 h82 h84 h90 h93 h94 h104 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u26 := (R u90 Z1288 90)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s39686 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,(R (R Z7512 u28 28) u82 82),(R u1 Z6 1)⟩,⟨Z1041,(R (R Z5046 u63 63) u127 127),Z1041,Z1041⟩,⟨Z1895,(R Z5639 u117 117),Z1895,Z1895⟩,⟨(R u121 Z2547 121),Z6504,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z298,Z3824,(R Z7733 u28 28),Z298⟩,⟨Z1222,Z5275,Z1222,Z1222⟩,⟨Z2054,Z5741,Z2054,Z2054⟩,⟨(R u62 Z2792 62),(R (R Z6769 u28 28) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R u12 (R Z569 u11 11) 12) u28 28),(R (R Z4468 u63 63) u127 127),(R (R u12 (R Z569 u11 11) 12) u28 28),(R (R u12 (R Z569 u11 11) 12) u28 28)⟩,⟨Z1558,Z5465,Z1558,Z1558⟩,⟨Z2243,(R (R Z5851 u63 63) u127 127),Z2243,Z2243⟩,⟨(R u57 Z3020 57),(R Z6873 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4968 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1741,(R Z5551 u93 93),Z1741,Z1741⟩,⟨(R u62 Z2365 62),Z6160,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3341,Z7078,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3675,(R Z7548 u82 82),(R u65 Z33 65)⟩,⟨Z1100,Z5217,Z1100,Z1100⟩,⟨Z1931,Z5663,Z1931,Z1931⟩,⟨Z2630,Z6576,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z335 7),Z3862,(R Z7777 u104 104),(R u7 Z335 7)⟩,⟨(R u90 Z1317 90),Z5295,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u121 Z2119 121),(R (R Z5767 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2857,(R Z6789 u68 68),Z2857,Z2857⟩⟩,⟨⟨Z638,(R (R Z4619 u63 63) u127 127),Z638,Z638⟩,⟨Z1614,Z5489,Z1614,Z1614⟩,⟨Z2259,(R Z5874 u68 68),Z2259,Z2259⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6896 u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z787,Z4984,Z787,Z787⟩,⟨Z1761,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1761,Z1761⟩,⟨Z2402,Z6300,Z2402,Z2402⟩,⟨Z3439,(R Z7333 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3719,(R Z7590 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),Z5235,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1972 u104 104),Z5695,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u116 Z2693 116),Z6664,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4096,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u75 Z1373 75),(R Z5420 u93 93),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2173,(R (R Z5787 u63 63) u127 127),Z2173,Z2173⟩,⟨Z2908,(R Z6823 u68 68),Z2908,Z2908⟩⟩,⟨⟨Z667,(R (R Z4727 u63 63) u127 127),Z667,Z667⟩,⟨(R Z1656 u94 94),(R Z5513 u93 93),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2292 u76 76),(R (R Z5992 u28 28) u68 68),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u62 Z3182 62),(R Z6941 u104 104),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u1 Z830 1),Z5002,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1805,(R (R Z5597 u63 63) u127 127),Z1805,Z1805⟩,⟨(R Z2452 u127 127),(R Z6372 u82 82),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3509,(R Z7408 u82 82),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z267,Z3775,Z7659,Z267⟩,⟨(R u71 Z1175 71),(R (R Z5257 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),Z5722,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2723,(R Z6725 u68 68),Z2723,Z2723⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4368 u63 63) u127 127),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1458,Z5437,Z1458,Z1458⟩,⟨(R Z2214 u11 11),(R Z5819 u117 117),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R u57 Z2948 57),(R Z6848 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z702 u94 94),Z4935,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1703 65),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2334,Z6068,Z2334,Z2334⟩,⟨(R u126 Z3304 126),(R (R Z6996 u28 28) u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5021,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1833,Z5618,Z1833,Z1833⟩,⟨(R Z2502 u104 104),Z6440,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3589,Z7457,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R (R Z7522 u28 28) u82 82),(R u1 Z16 1)⟩,⟨(R Z1072 u117 117),(R Z5052 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1902,(R Z5648 u117 117),Z1902,Z1902⟩,⟨Z2566,Z6519,Z2566,Z2566⟩⟩,⟨⟨(R u71 Z318 71),Z3828,(R Z7738 u28 28),(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),Z5279,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2086 57),(R Z5748 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2815 126),(R Z6773 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z599,(R (R Z4509 u63 63) u127 127),Z599,Z599⟩,⟨(R Z1577 u63 63),Z5470,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2247,(R Z5858 u117 117),Z2247,Z2247⟩,⟨(R u57 Z3033 57),(R Z6880 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z758,(R Z4972 u93 93),Z758,Z758⟩,⟨Z1749,(R Z5557 u93 93),Z1749,Z1749⟩,⟨(R u126 Z2377 126),Z6244,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3376,(R Z7133 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,(R Z7556 u82 82),(R u1 Z38 1)⟩,⟨Z1106,(R Z5222 u93 93),Z1106,Z1106⟩,⟨Z1939,(R (R Z5671 u63 63) u127 127),Z1939,Z1939⟩,⟨(R Z2637 u52 52),Z6592,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z340 7),Z3868,(R Z7798 u104 104),(R u7 Z340 7)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z5300,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R u121 Z2126 121),Z5772,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2874 u117 117),(R (R Z6799 u68 68) u82 82),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R Z650 u93 93),Z4644,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5495 u117 117),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2269,Z5906,Z2269,Z2269⟩,⟨(R u116 Z3105 116),(R Z6918 u82 82),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z799,Z4988,Z799,Z799⟩,⟨Z1765,(R (R Z5577 u93 93) u117 117),Z1765,Z1765⟩,⟨(R Z2425 u63 63),Z6320,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3449,Z7339,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3738,(R Z7594 u28 28),(R u20 Z160 20)⟩,⟨(R u7 Z1146 7),Z5239,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1976 u104 104),(R Z5703 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u116 Z2698 116),(R Z6688 u104 104),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4201,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u75 Z1377 75),(R Z5424 u93 93),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨(R Z2183 u122 122),Z5794,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u116 Z2917 116),(R Z6830 u68 68),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z678,Z4922,Z678,Z678⟩,⟨(R u1 Z1666 1),(R (R Z5517 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2296,(R Z6008 u68 68),Z2296,Z2296⟩,⟨(R u62 Z3193 62),Z6965,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u65 Z854 65),Z5006,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1815 u67 67),Z5602,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2459,(R Z6388 u82 82),Z2459,Z2459⟩,⟨Z3519,Z7419,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z271,Z3782,(R Z7693 u28 28),Z271⟩,⟨Z1191,Z5263,Z1191,Z1191⟩,⟨(R u71 Z2022 71),Z5726,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2741,(R Z6733 u68 68),Z2741,Z2741⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4408 u93 93) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1469,Z5444,Z1469,Z1469⟩,⟨Z2220,Z5829,Z2220,Z2220⟩,⟨(R u121 Z2957 121),(R Z6855 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4954,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1715,(R (R Z5538 u93 93) u117 117),Z1715,Z1715⟩,⟨Z2344,(R Z6084 u104 104),Z2344,Z2344⟩,⟨Z3317,(R Z7054 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u20 Z971 20),(R (R Z5028 u63 63) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1844 u52 52),(R (R Z5624 u63 63) u127 127),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2506 u104 104),Z6460,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3596,Z7464,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R (R Z7530 u28 28) u82 82),(R u65 Z21 65)⟩,⟨Z1076,(R Z5208 u93 93),Z1076,Z1076⟩,⟨(R Z1920 u117 117),(R (R Z5652 u63 63) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2584 u52 52),(R Z6533 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u71 Z324 71),Z3833,(R Z7748 u28 28),(R u71 Z324 71)⟩,⟨(R Z1234 u84 84),Z5285,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u57 Z2095 57),(R (R Z5752 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2826,(R (R Z6779 u68 68) u82 82),Z2826,Z2826⟩⟩,⟨⟨Z615,Z4548,Z615,Z615⟩,⟨Z1585,Z5475,Z1585,Z1585⟩,⟨(R u12 Z2251 12),(R (R Z5862 u63 63) u127 127),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u121 Z3048 121),Z6888,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z770 12),(R Z4976 u93 93),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1753,(R (R Z5562 u93 93) u117 117),Z1753,Z1753⟩,⟨(R u126 Z2386 126),Z6260,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3384,Z7294,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R Z7565 u82 82),(R u1 Z42 1)⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z5226 u93 93),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z1949,Z5680,Z1949,Z1949⟩,⟨(R u116 Z2644 116),Z6616,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z362 71),Z3876,(R Z7823 u104 104),(R u71 Z362 71)⟩,⟨(R (R Z1362 u11 11) u28 28),(R (R Z5306 u63 63) u127 127),(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨Z2157,Z5776,Z2157,Z2157⟩,⟨Z2878,(R (R Z6808 u28 28) u68 68),Z2878,Z2878⟩⟩,⟨⟨Z654,(R (R Z4671 u63 63) u127 127),Z654,Z654⟩,⟨Z1640,(R Z5503 u117 117),Z1640,Z1640⟩,⟨Z2274,(R Z5956 u68 68),Z2274,Z2274⟩,⟨(R u116 Z3117 116),(R Z6922 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z806 u76 76),Z4992,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1788,(R Z5584 u93 93),Z1788,Z1788⟩,⟨Z2431,Z6335,Z2431,Z2431⟩,⟨Z3456,(R Z7358 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3754,Z7608,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5243 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),Z5709,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z2706 116),Z6708,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z440,Z4233,Z440,Z440⟩,⟨Z1389,(R Z5428 u93 93),Z1389,Z1389⟩,⟨(R Z2188 u122 122),Z5800,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2939 57),(R Z6835 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z683,Z4926,Z683,Z683⟩,⟨(R u1 Z1675 1),(R Z5521 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2308,(R Z6028 u68 68),Z2308,Z2308⟩,⟨(R u126 Z3198 126),(R Z6977 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u20 Z877 20),Z5012,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1819,(R (R Z5607 u63 63) u127 127),Z1819,Z1819⟩,⟨(R Z2477 u64 64),Z6408,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3528,Z7440,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z290,Z3787,Z7705,Z290⟩,⟨Z1197,(R (R Z5267 u63 63) u127 127),Z1197,Z1197⟩,⟨Z2036,(R (R Z5731 u63 63) u127 127),Z2036,Z2036⟩,⟨(R u62 Z2777 62),(R Z6739 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u76 76),Z4423,(R (R u75 (R Z541 u67 67) 75) u76 76),(R (R u75 (R Z541 u67 67) 75) u76 76)⟩,⟨(R u62 Z1509 62),Z5452,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u75 Z2224 75),(R (R Z5836 u63 63) u127 127),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u121 Z2961 121),(R Z6859 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4958,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,(R Z5542 u93 93),Z1726,Z1726⟩,⟨Z2348,Z6108,Z2348,Z2348⟩,⟨Z3322,Z7061,Z3322,Z3322⟩⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5034,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u116 Z1858 116),Z5630,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z2515 57),(R Z6476 u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3614,(R Z7474 u104 104),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3665,(R Z7542 u82 82),(R u65 Z29 65)⟩,⟨Z1087,Z5212,Z1087,Z1087⟩,⟨Z1924,Z5658,Z1924,Z1924⟩,⟨(R u116 Z2598 116),(R (R Z6552 u28 28) u104 104),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3858,(R (R Z7762 u28 28) u104 104),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5291 u63 63) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2105,Z5761,Z2105,Z2105⟩,⟨Z2838,(R Z6784 u68 68),Z2838,Z2838⟩⟩,⟨⟨Z623,Z4560,Z623,Z623⟩,⟨(R Z1604 u127 127),Z5482,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u12 Z2255 12),(R Z5869 u117 117),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3069 u127 127),Z6892,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u12 Z776 12),Z4980,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1757,(R Z5566 u93 93),Z1757,Z1757⟩,⟨(R u126 Z2393 126),(R Z6276 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3390,(R Z7312 u82 82),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3713,Z7581,(R u65 Z68 65)⟩,⟨Z1129,(R (R Z5231 u93 93) u117 117),Z1129,Z1129⟩,⟨Z1960,(R (R Z5686 u63 63) u127 127),Z1960,Z1960⟩,⟨(R u116 Z2648 116),(R Z6636 u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z387,Z3881,Z7829,Z387⟩,⟨(R (R Z1366 u11 11) u28 28),Z5310,(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨Z2162,(R (R Z5782 u63 63) u127 127),Z2162,Z2162⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6812 u68 68),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4707 u63 63) u127 127),Z663,Z663⟩,⟨Z1652,(R Z5509 u93 93),Z1652,Z1652⟩,⟨Z2282,(R (R Z5976 u68 68) u82 82),Z2282,Z2282⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6927 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z811,Z4997,Z811,Z811⟩,⟨Z1794,Z5589,Z1794,Z1794⟩,⟨Z2440,(R Z6356 u82 82),Z2440,Z2440⟩,⟨Z3471,(R Z7398 u82 82),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3760,Z7627,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),Z5247,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),Z5714,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 (R Z2715 u84 84) 116),(R Z6719 u68 68),(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩⟩,⟨⟨(R Z465 u26 26),(R (R Z4252 u63 63) u127 127),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5433,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2206,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2206,Z2206⟩,⟨(R u57 Z2943 57),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z693,Z4931,Z693,Z693⟩,⟨(R u65 Z1695 65),(R Z5525 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2318,Z6044,Z2318,Z2318⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6986,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u20 Z926 20),(R Z5017 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1825,(R Z5613 u117 117),Z1825,Z1825⟩,⟨Z2487,Z6424,Z2487,Z2487⟩,⟨Z3572,(R Z7446 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z294,Z3805,Z7719,Z294⟩,⟨Z1206,Z5271,Z1206,Z1206⟩,⟨Z2047,Z5736,Z2047,Z2047⟩,⟨(R u62 Z2786 62),(R Z6744 u68 68),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u12 Z557 12),Z4448,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u62 Z1520 62),Z5457,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2232,Z5845,Z2232,Z2232⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6866 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z739 71),Z4964,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1735,(R (R Z5547 u93 93) u117 117),Z1735,Z1735⟩,⟨(R u62 Z2358 62),Z6136,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3333,(R Z7068 u82 82),Z3333,Z3333⟩⟩,⟨⟨Z1023,Z5039,Z1023,Z1023⟩,⟨Z1879,(R Z5634 u117 117),Z1879,Z1879⟩,⟨(R u57 Z2525 57),(R Z6495 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3618,(R Z7497 u82 82),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3635,(R Z7513 u82 82),(R u1 Z7 1)⟩,⟨Z1044,Z5049,Z1044,Z1044⟩,⟨Z1897,Z5640,Z1897,Z1897⟩,⟨(R u121 Z2548 121),Z6508,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3825,(R Z7734 u28 28),(R u7 Z304 7)⟩,⟨Z1223,(R (R Z5276 u63 63) u127 127),Z1223,Z1223⟩,⟨Z2055,(R (R Z5742 u63 63) u127 127),Z2055,Z2055⟩,⟨(R u126 Z2809 126),(R Z6770 u68 68),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R u12 (R Z570 u11 11) 12) u28 28),Z4471,(R (R u12 (R Z570 u11 11) 12) u28 28),(R (R u12 (R Z570 u11 11) 12) u28 28)⟩,⟨Z1559,Z5466,Z1559,Z1559⟩,⟨Z2244,(R (R Z5852 u63 63) u127 127),Z2244,Z2244⟩,⟨(R u57 Z3021 57),(R (R Z6874 u68 68) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z4969 u93 93),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1743,(R Z5552 u93 93),Z1743,Z1743⟩,⟨(R u62 Z2367 62),Z6168,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3372,(R Z7097 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3677,(R Z7549 u82 82),(R (R u65 Z34 65) u67 67)⟩,⟨Z1101,(R Z5218 u117 117),Z1101,Z1101⟩,⟨Z1935,Z5664,Z1935,Z1935⟩,⟨Z2632,Z6580,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z336 7),Z3863,Z7778,(R u7 Z336 7)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z5296,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R u121 Z2121 121),Z5768,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2858,(R Z6790 u68 68),Z2858,Z2858⟩⟩,⟨⟨(R Z646 u93 93),Z4624,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5491,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u12 Z2260 12),Z5890,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R Z3095 u28 28) u52 52),Z6897,(R (R Z3095 u28 28) u52 52),(R (R Z3095 u28 28) u52 52)⟩⟩,⟨⟨Z788,Z4985,Z788,Z788⟩,⟨Z1762,(R (R Z5573 u93 93) u117 117),Z1762,Z1762⟩,⟨Z2403,Z6304,Z2403,Z2403⟩,⟨Z3441,Z7335,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3733,(R Z7591 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),Z5236,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1973 u104 104),(R (R Z5697 u63 63) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u116 Z2694 116),Z6672,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u65 Z421 65),Z4116,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1374,(R Z5421 u93 93),Z1374,Z1374⟩,⟨Z2175,(R (R Z5788 u63 63) u127 127),Z2175,Z2175⟩,⟨(R u116 Z2909 116),(R Z6825 u68 68),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z675,(R (R Z4729 u63 63) u127 127),Z675,Z675⟩,⟨(R Z1658 u94 94),(R Z5514 u93 93),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2293 u76 76),(R Z5996 u68 68),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u62 Z3183 62),Z6942,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u65 Z849 65),Z5003,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1808,Z5598,Z1808,Z1808⟩,⟨(R Z2453 u127 127),(R Z6376 u82 82),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3512,(R Z7410 u82 82),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z268,Z3776,(R Z7688 u28 28),Z268⟩,⟨Z1182,Z5258,Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z5723,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2732,(R (R Z6726 u68 68) u104 104),Z2732,Z2732⟩⟩,⟨⟨Z484,(R Z4380 u93 93),Z484,Z484⟩,⟨Z1459,Z5440,Z1459,Z1459⟩,⟨Z2216,Z5821,Z2216,Z2216⟩,⟨(R u121 Z2954 121),(R Z6849 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4936 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1704 65),(R Z5532 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2336,Z6072,Z2336,Z2336⟩,⟨(R u126 Z3305 126),(R Z7022 u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5022,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1836,Z5619,Z1836,Z1836⟩,⟨Z2503,Z6448,Z2503,Z2503⟩,⟨Z3591,Z7458,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,(R (R Z7524 u28 28) u82 82),(R u1 Z17 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5053 u63 63) u117 117) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1908,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1908,Z1908⟩,⟨Z2579,Z6524,Z2579,Z2579⟩⟩,⟨⟨(R u71 Z320 71),Z3829,(R Z7741 u28 28),(R u71 Z320 71)⟩,⟨(R Z1230 u84 84),Z5282,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u57 Z2089 57),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2816 126),(R (R Z6774 u68 68) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z602,Z4516,Z602,Z602⟩,⟨(R Z1578 u63 63),(R (R Z5472 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2248,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2248,Z2248⟩,⟨(R u57 Z3034 57),Z6885,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z761,(R Z4973 u93 93),Z761,Z761⟩,⟨Z1750,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1750,Z1750⟩,⟨(R u126 Z2380 126),Z6248,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3378,Z7141,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3694,(R (R Z7557 u82 82) u104 104),(R u1 Z39 1)⟩,⟨Z1112,(R Z5223 u93 93),Z1112,Z1112⟩,⟨Z1942,Z5673,Z1942,Z1942⟩,⟨(R u116 Z2640 116),Z6600,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z341 7),Z3873,Z7799,(R u7 Z341 7)⟩,⟨Z1341,Z5301,Z1341,Z1341⟩,⟨(R u121 Z2128 121),(R (R Z5773 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R (R Z6801 u68 68) u82 82) u104 104),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4645 u63 63) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1637,Z5496,Z1637,Z1637⟩,⟨Z2270,Z5910,Z2270,Z2270⟩,⟨(R u116 Z3114 116),Z6919,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z800,Z4989,Z800,Z800⟩,⟨Z1773,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1773,Z1773⟩,⟨(R Z2427 u63 63),Z6324,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3451,(R Z7353 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3739,(R Z7596 u28 28),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u7 Z1148 7),Z5240,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1977,Z1977⟩,⟨(R u116 Z2700 116),Z6692,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4203,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1378,(R Z5425 u93 93),Z1378,Z1378⟩,⟨(R Z2185 u122 122),(R (R Z5795 u63 63) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u116 Z2922 116),(R Z6831 u68 68),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z679,(R Z4923 u93 93),Z679,Z679⟩,⟨(R u1 Z1668 1),(R Z5518 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2299,(R (R Z6012 u68 68) u104 104),Z2299,Z2299⟩,⟨(R (R u62 Z3194 62) u64 64),Z6974,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u65 Z856 65),(R Z5008 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1816 u67 67),(R Z5604 u117 117),(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2461,(R Z6392 u82 82),Z2461,Z2461⟩,⟨Z3521,Z7420,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z287,Z3783,Z7698,Z287⟩,⟨(R u20 Z1193 20),(R Z5264 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u71 Z2023 71),Z5727,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2744,(R (R Z6734 u68 68) u82 82),Z2744,Z2744⟩⟩,⟨⟨(R u75 Z531 75),(R Z4416 u93 93),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨Z1470,Z5445,Z1470,Z1470⟩,⟨Z2221,(R (R Z5831 u63 63) u127 127),Z2221,Z2221⟩,⟨(R u121 Z2958 121),(R Z6856 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4955,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1720,(R Z5539 u93 93),Z1720,Z1720⟩,⟨Z2345,Z6092,Z2345,Z2345⟩,⟨Z3318,Z7055,Z3318,Z3318⟩⟩,⟨⟨(R u20 Z973 20),Z5029,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1846,Z5625,Z1846,Z1846⟩,⟨Z2507,Z6464,Z2507,Z2507⟩,⟨Z3608,(R Z7469 u104 104),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3658,(R Z7535 u82 82),(R u65 Z22 65)⟩,⟨Z1077,Z5209,Z1077,Z1077⟩,⟨(R Z1921 u117 117),Z5654,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2585,(R Z6536 u28 28),Z2585,Z2585⟩⟩,⟨⟨(R u71 Z325 71),Z3835,(R (R Z7749 u28 28) u104 104),(R u71 Z325 71)⟩,⟨Z1235,Z5287,Z1235,Z1235⟩,⟨(R u57 Z2099 57),Z5754,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2828,(R Z6780 u68 68),Z2828,Z2828⟩⟩,⟨⟨Z618,(R (R Z4549 u63 63) u127 127),Z618,Z618⟩,⟨(R (R Z1601 u93 93) u127 127),Z5476,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u12 Z2252 12),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u121 Z3058 121),Z6889,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z771 12),(R Z4977 u93 93),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1754,(R Z5563 u93 93),Z1754,Z1754⟩,⟨(R u126 Z2388 126),Z6264,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3385,Z7299,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R Z7568 u28 28),(R u1 Z44 1)⟩,⟨(R Z1126 u94 94),(R Z5227 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1950,Z5681,Z1950,Z1950⟩,⟨(R u116 Z2645 116),Z6620,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z363 71),Z3877,(R Z7824 u104 104),(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),(R Z5307 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2159,Z5777,Z2159,Z2159⟩,⟨Z2881,(R Z6809 u68 68),Z2881,Z2881⟩⟩,⟨⟨Z655,(R (R Z4689 u63 63) u127 127),Z655,Z655⟩,⟨Z1649,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1649,Z1649⟩,⟨Z2276,(R Z5960 u68 68),Z2276,Z2276⟩,⟨(R Z3120 u122 122),Z6923,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z807 u76 76),Z4993,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1790,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1790,Z1790⟩,⟨Z2432,Z6340,Z2432,Z2432⟩,⟨Z3458,(R Z7378 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3756,(R Z7613 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),Z5244,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),Z5710,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z2709 116),(R Z6713 u68 68),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u12 Z444 12),Z4248,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u90 Z1421 90),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2189,(R (R Z5801 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u57 Z2940 57),(R (R Z6839 u28 28) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z687,Z4927,Z687,Z687⟩,⟨(R u65 Z1689 65),(R Z5522 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2310,Z6032,Z2310,Z2310⟩,⟨(R u126 Z3201 126),Z6978,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u20 Z880 20),Z5013,(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1820,Z5610,Z1820,Z1820⟩,⟨(R Z2480 u64 64),(R Z6412 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3531,Z7441,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z291,Z3789,(R Z7707 u104 104),Z291⟩,⟨(R u20 Z1200 20),Z5268,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2041,Z5732,Z2041,Z2041⟩,⟨(R u62 Z2780 62),(R Z6740 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R (R u75 (R Z543 u67 67) 75) u76 76),Z4432,(R (R u75 (R Z543 u67 67) 75) u76 76),(R (R u75 (R Z543 u67 67) 75) u76 76)⟩,⟨(R u62 Z1510 62),(R (R Z5453 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u75 Z2225 75),(R (R Z5837 u63 63) u127 127),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R u121 Z2962 121),(R Z6860 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4959,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,(R Z5544 u93 93),Z1729,Z1729⟩,⟨(R u62 Z2351 62),Z6112,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3326,Z7062,Z3326,Z3326⟩⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z5035 u63 63) u127 127),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5631 u63 63) u127 127),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u57 Z2516 57),Z6480,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3615,(R Z7479 u104 104),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3670,(R Z7543 u82 82),(R u65 Z30 65)⟩,⟨Z1088,Z5214,Z1088,Z1088⟩,⟨Z1925,(R Z5659 u117 117),Z1925,Z1925⟩,⟨(R (R Z2611 u82 82) u122 122),(R Z6560 u28 28),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),Z3859,(R Z7765 u28 28),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5292,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2112 121),Z5762,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2849 u63 63),(R Z6785 u68 68),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z625,Z4564,Z625,Z625⟩,⟨(R (R Z1605 u93 93) u127 127),Z5485,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2256,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2256,Z2256⟩,⟨Z3071,Z6893,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z777 12),Z4981,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1758,(R Z5567 u93 93),Z1758,Z1758⟩,⟨(R u126 Z2394 126),Z6284,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3415,(R Z7319 u82 82),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,Z7584,(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R Z5232 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1968,Z5691,Z1968,Z1968⟩,⟨(R u116 Z2649 116),Z6644,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4080,Z7850,(R u1 Z392 1)⟩,⟨Z1369,(R (R Z5311 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2166,(R Z5783 u117 117),Z2166,Z2166⟩,⟨(R (R Z2903 u52 52) u64 64),(R (R Z6813 u68 68) u104 104),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z664,(R Z4716 u117 117),Z664,Z664⟩,⟨(R Z1653 u94 94),(R Z5510 u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2285,(R Z5980 u68 68),Z2285,Z2285⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6928,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4998 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1796,Z5590,Z1796,Z1796⟩,⟨(R Z2448 u127 127),(R Z6360 u82 82),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3475,(R Z7400 u82 82),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3762,(R Z7633 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),Z5248,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),Z5715,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6720 u68 68),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4316 u93 93),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1449,Z5434,Z1449,Z1449⟩,⟨Z2210,(R (R Z5815 u63 63) u127 127),Z2210,Z2210⟩,⟨(R u57 Z2945 57),(R (R Z6844 u28 28) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z696,Z4932,Z696,Z696⟩,⟨(R u65 Z1698 65),(R Z5527 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2319,(R Z6048 u82 82),Z2319,Z2319⟩,⟨(R u126 Z3301 126),(R Z6993 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z943,Z5018,Z943,Z943⟩,⟨Z1827,Z5614,Z1827,Z1827⟩,⟨Z2493,Z6428,Z2493,Z2493⟩,⟨Z3574,(R (R Z7448 u28 28) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z295,Z3806,(R Z7723 u104 104),Z295⟩,⟨Z1210,Z5272,Z1210,Z1210⟩,⟨Z2051,(R (R Z5737 u63 63) u127 127),Z2051,Z2051⟩,⟨(R u62 Z2787 62),(R Z6764 u68 68),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u12 Z559 12),Z4452,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1553,Z5458,Z1553,Z1553⟩,⟨(R u75 Z2233 75),(R (R Z5846 u63 63) u127 127),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6868 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4965 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1736,(R Z5548 u93 93),Z1736,Z1736⟩,⟨(R u62 Z2360 62),Z6140,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3335,Z7069,Z3335,Z3335⟩⟩,⟨⟨Z1025,Z5040,Z1025,Z1025⟩,⟨Z1888,Z5635,Z1888,Z1888⟩,⟨(R u121 Z2535 121),(R Z6496 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,(R Z7501 u82 82),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3642,(R Z7515 u82 82),(R u1 Z11 1)⟩,⟨Z1047,(R (R Z5050 u63 63) u127 127),Z1047,Z1047⟩,⟨Z1898,(R (R Z5642 u63 63) u127 127),Z1898,Z1898⟩,⟨(R Z2556 u117 117),Z6512,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 Z315 7),Z3826,(R (R Z7736 u28 28) u104 104),(R u7 Z315 7)⟩,⟨Z1224,Z5277,Z1224,Z1224⟩,⟨Z2056,(R (R Z5746 u63 63) u127 127),Z2056,Z2056⟩,⟨(R u126 Z2812 126),(R Z6771 u68 68),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R u12 (R Z571 u11 11) 12) u28 28),Z4475,(R (R u12 (R Z571 u11 11) 12) u28 28),(R (R u12 (R Z571 u11 11) 12) u28 28)⟩,⟨Z1564,Z5467,Z1564,Z1564⟩,⟨Z2245,(R (R Z5856 u63 63) u127 127),Z2245,Z2245⟩,⟨(R u57 Z3022 57),(R (R Z6875 u68 68) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R Z4970 u93 93),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1744,(R Z5553 u93 93),Z1744,Z1744⟩,⟨(R u62 Z2368 62),Z6236,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3373,Z7112,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,(R Z7551 u82 82),(R u1 Z36 1)⟩,⟨Z1102,Z5219,Z1102,Z1102⟩,⟨Z1936,Z5665,Z1936,Z1936⟩,⟨(R Z2634 u52 52),(R Z6584 u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z338 7),Z3864,(R Z7787 u104 104),(R u7 Z338 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5297 u63 63) u127 127),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u121 Z2123 121),Z5769,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R (R Z6796 u28 28) u68 68) u82 82),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z647,(R Z4636 u117 117),Z647,Z647⟩,⟨(R (R Z1629 u28 28) u64 64),Z5492,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u12 Z2261 12),Z5894,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6898,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z794,Z4986,Z794,Z794⟩,⟨Z1763,(R Z5574 u93 93),Z1763,Z1763⟩,⟨Z2412,Z6308,Z2412,Z2412⟩,⟨Z3443,Z7337,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z3735,(R (R Z7592 u28 28) u104 104),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u7 Z1143 7),Z5237,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1974 u104 104),(R (R Z5701 u63 63) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u116 Z2695 116),(R Z6676 u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4119 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u75 Z1375 75),(R Z5422 u93 93),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2177,Z5789,Z2177,Z2177⟩,⟨(R u116 Z2911 116),(R Z6828 u68 68),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z676,(R (R Z4731 u63 63) u127 127),Z676,Z676⟩,⟨Z1659,(R Z5515 u93 93),Z1659,Z1659⟩,⟨(R Z2294 u76 76),(R Z6000 u68 68),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u62 Z3191 62),(R Z6953 u82 82),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z851 65),Z5004,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u67 67),Z5599,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2454,(R Z6380 u82 82),Z2454,Z2454⟩,⟨Z3515,Z7412,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z269,Z3778,(R Z7689 u28 28),Z269⟩,⟨(R u20 Z1187 20),Z5261,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u71 Z2019 71),(R (R Z5724 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2735,(R Z6727 u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u90 Z485 90),(R Z4392 u93 93),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1461,(R (R Z5442 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2217,(R (R Z5822 u63 63) u127 127),Z2217,Z2217⟩,⟨(R u121 Z2955 121),(R (R Z6851 u68 68) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4952 u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1706,(R Z5536 u93 93),Z1706,Z1706⟩,⟨Z2339,Z6076,Z2339,Z2339⟩,⟨(R u126 Z3306 126),Z7023,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5023,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1839 u52 52),Z5622,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2504 u104 104),Z6452,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3593,Z7461,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R (R (R Z7526 u28 28) u82 82) u104 104),(R u1 Z18 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5055 u63 63) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1918 u117 117),Z5650,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R Z2581 u52 52),Z6529,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u71 Z321 71),Z3830,(R Z7742 u28 28),(R u71 Z321 71)⟩,⟨(R Z1231 u84 84),Z5283,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u57 Z2091 57),Z5750,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z2818 126),(R Z6775 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z606,Z4524,Z606,Z606⟩,⟨(R Z1579 u63 63),Z5473,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u12 Z2249 12),Z5860,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u121 Z3046 121),Z6886,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z764 12),(R Z4974 u93 93),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1751,(R Z5559 u93 93),Z1751,Z1751⟩,⟨(R u126 Z2382 126),Z6252,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3380,Z7162,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,(R (R Z7560 u82 82) u104 104),(R u1 Z40 1)⟩,⟨Z1118,(R Z5224 u93 93),Z1118,Z1118⟩,⟨Z1945,Z5678,Z1945,Z1945⟩,⟨(R u116 Z2642 116),Z6604,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z343 7),Z3874,(R Z7808 u104 104),(R u7 Z343 7)⟩,⟨Z1352,(R (R Z5302 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2136,Z5774,Z2136,Z2136⟩,⟨(R Z2876 u127 127),(R (R Z6802 u68 68) u82 82),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z652,(R (R Z4647 u63 63) u127 127),Z652,Z652⟩,⟨Z1638,(R (R Z5498 u63 63) u127 127),Z1638,Z1638⟩,⟨Z2271,Z5918,Z2271,Z2271⟩,⟨(R u116 Z3115 116),Z6920,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z804,(R (R Z4990 u63 63) u127 127),Z804,Z804⟩,⟨Z1779,(R (R Z5581 u93 93) u117 117),Z1779,Z1779⟩,⟨Z2428,Z6328,Z2428,Z2428⟩,⟨Z3452,(R Z7356 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z194,Z3742,Z7605,Z194⟩,⟨(R u7 Z1149 7),Z5241,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),(R (R Z5706 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z2703 116),Z6700,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4204,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u75 Z1384 75),(R Z5426 u93 93),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R Z2186 u122 122),Z5796,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z2928 u104 104),(R Z6832 u68 68),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z680,Z4924,Z680,Z680⟩,⟨(R u1 Z1672 1),(R Z5519 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2302,(R Z6016 u68 68),Z2302,Z2302⟩,⟨(R u126 Z3195 126),Z6975,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z859 u82 82),Z5010,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z1817 u67 67),Z5605,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2463,(R Z6400 u82 82),Z2463,Z2463⟩,⟨Z3522,Z7428,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z288,Z3784,Z7701,Z288⟩,⟨(R u20 Z1195 20),Z5265,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R Z2024 u104 104),Z5729,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2772,(R Z6736 u68 68),Z2772,Z2772⟩⟩,⟨⟨(R u75 Z535 75),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨Z1472,Z5446,Z1472,Z1472⟩,⟨(R u75 Z2222 75),(R Z5832 u117 117),(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R u121 Z2959 121),(R Z6857 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4956,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1723,(R Z5540 u93 93),Z1723,Z1723⟩,⟨Z2346,Z6100,Z2346,Z2346⟩,⟨Z3319,Z7056,Z3319,Z3319⟩⟩,⟨⟨(R u20 Z976 20),Z5030,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u116 Z1847 116),Z5626,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2509 57),Z6468,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,Z7470,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R Z7539 u82 82),(R u65 Z23 65)⟩,⟨Z1079,Z5210,Z1079,Z1079⟩,⟨(R Z1922 u117 117),Z5655,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2586 u52 52),(R Z6544 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u71 Z326 71),Z3839,(R Z7750 u28 28),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R Z5288 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2100 57),Z5759,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2829,(R Z6782 u68 68),Z2829,Z2829⟩⟩,⟨⟨Z620,(R (R Z4551 u63 63) u127 127),Z620,Z620⟩,⟨(R (R Z1602 u93 93) u127 127),Z5478,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2253,(R (R Z5867 u63 63) u127 127),Z2253,Z2253⟩,⟨(R u121 Z3059 121),Z6890,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z774,(R (R (R Z4978 u63 63) u93 93) u127 127),Z774,Z774⟩,⟨Z1755,(R Z5564 u93 93),Z1755,Z1755⟩,⟨(R u126 Z2390 126),Z6268,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3386,(R Z7302 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,Z7577,(R u1 Z45 1)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z5229 u93 93),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z1956,Z5682,Z1956,Z1956⟩,⟨(R u116 Z2646 116),Z6628,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z368 71),Z3878,(R Z7826 u104 104),(R u71 Z368 71)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5308 u117 117),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2160,(R (R Z5778 u63 63) u127 127),Z2160,Z2160⟩,⟨Z2888,(R Z6810 u68 68),Z2888,Z2888⟩⟩,⟨⟨Z656,(R (R Z4691 u63 63) u127 127),Z656,Z656⟩,⟨Z1650,(R (R Z5507 u63 63) u127 127),Z1650,Z1650⟩,⟨Z2279,(R Z5968 u68 68),Z2279,Z2279⟩,⟨Z3124,Z6924,Z3124,Z3124⟩⟩,⟨⟨(R Z809 u76 76),Z4994,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1791,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1791,Z1791⟩,⟨Z2434,Z6348,Z2434,Z2434⟩,⟨Z3469,(R Z7383 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3757,Z7614,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),Z5245,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),Z5711,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z2713 116),(R Z6715 u68 68),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4249 u63 63) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u90 Z1424 90),Z5431,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2194,(R (R Z5806 u63 63) u127 127),Z2194,Z2194⟩,⟨(R u57 Z2941 57),(R (R Z6840 u28 28) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z689,Z4928,Z689,Z689⟩,⟨(R u65 Z1692 65),(R Z5523 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2313,Z6040,Z2313,Z2313⟩,⟨(R u126 Z3202 126),Z6984,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z917,Z5014,Z917,Z917⟩,⟨Z1822,Z5611,Z1822,Z1822⟩,⟨Z2481,Z6416,Z2481,Z2481⟩,⟨Z3534,(R Z7444 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z292,Z3801,(R Z7713 u104 104),Z292⟩,⟨(R u20 Z1201 20),Z5269,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2042,(R Z5734 u117 117),Z2042,Z2042⟩,⟨(R u62 Z2781 62),(R Z6741 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u76 76),Z4445,(R (R u75 (R Z544 u67 67) 75) u76 76),(R (R u75 (R Z544 u67 67) 75) u76 76)⟩,⟨(R u62 Z1515 62),Z5454,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2226,(R (R Z5842 u63 63) u127 127),Z2226,Z2226⟩,⟨(R u121 Z2963 121),(R (R Z6864 u68 68) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4960,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1732,(R Z5545 u93 93),Z1732,Z1732⟩,⟨(R u62 Z2354 62),(R Z6116 u82 82),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3327,(R Z7063 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z5036,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z1871,Z5632,Z1871,Z1871⟩,⟨(R u57 Z2518 57),Z6484,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3616,(R (R Z7491 u28 28) u82 82),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3671,(R Z7545 u82 82),(R u65 Z31 65)⟩,⟨Z1093,Z5215,Z1093,Z1093⟩,⟨Z1928,Z5661,Z1928,Z1928⟩,⟨Z2613,(R Z6568 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3860,Z7769,(R u71 (R Z333 u67 67) 71)⟩,⟨(R u121 Z1276 121),Z5293,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2115 121),(R Z5764 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2850 u63 63),(R Z6786 u68 68),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z629,(R (R Z4587 u63 63) u127 127),Z629,Z629⟩,⟨Z1606,(R (R Z5487 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u12 Z2257 12),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6894,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z778,Z4982,Z778,Z778⟩,⟨Z1759,(R (R Z5568 u93 93) u117 117),Z1759,Z1759⟩,⟨Z2396,Z6292,Z2396,Z2396⟩,⟨Z3433,(R Z7322 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3716,(R Z7588 u28 28),(R (R Z87 u68 68) u82 82)⟩,⟨(R u7 Z1135 7),(R Z5233 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1969,(R (R Z5692 u63 63) u127 127),Z1969,Z1969⟩,⟨Z2658,Z6652,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z405 1),Z4084,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u75 Z1370 75),(R (R Z5312 u63 63) u127 127),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2169,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2169,Z2169⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6814 u68 68),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z665,(R (R (R Z4719 u63 63) u117 117) u127 127),Z665,Z665⟩,⟨(R Z1654 u94 94),(R Z5511 u93 93),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2290 u76 76),(R Z5984 u68 68),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6932 u82 82),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z823 1),Z5000,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1797,Z5591,Z1797,Z1797⟩,⟨(R Z2450 u127 127),(R (R Z6364 u28 28) u82 82),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3501,(R (R Z7401 u28 28) u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3763,(R (R Z7647 u28 28) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),Z5252,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),(R (R Z5716 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 (R Z2717 u84 84) 116),(R Z6723 u68 68),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩⟩,⟨⟨Z473,Z4320,Z473,Z473⟩,⟨Z1450,Z5435,Z1450,Z1450⟩,⟨(R Z2212 u11 11),(R (R Z5816 u63 63) u127 127),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u57 Z2946 57),(R (R Z6845 u28 28) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4933 u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1700 65),(R (R Z5528 u93 93) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2320,Z6052,Z2320,Z2320⟩,⟨(R u126 Z3302 126),(R Z6994 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z958,Z5019,Z958,Z958⟩,⟨Z1829,(R (R Z5616 u63 63) u127 127),Z1829,Z1829⟩,⟨Z2499,(R Z6432 u104 104),Z2499,Z2499⟩,⟨Z3575,(R Z7449 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z296,Z3808,Z7727,Z296⟩,⟨Z1212,(R Z5273 u117 117),Z1212,Z1212⟩,⟨Z2052,(R Z5739 u117 117),Z2052,Z2052⟩,⟨(R u62 Z2789 62),(R Z6766 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u12 Z561 12),Z4460,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1554,Z5462,Z1554,Z1554⟩,⟨Z2236,(R Z5847 u117 117),Z2236,Z2236⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6869 u68 68) u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z4966 u93 93),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1739,(R Z5549 u93 93),Z1739,Z1739⟩,⟨(R u62 Z2362 62),Z6148,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3337,Z7073,Z3337,Z3337⟩⟩,⟨⟨Z1032,(R (R Z5041 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1893,(R (R Z5637 u63 63) u127 127),Z1893,Z1893⟩,⟨(R u121 Z2541 121),Z6497,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,(R Z7503 u82 82),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R Z7518 u82 82),(R u1 Z15 1)⟩,⟨Z1049,(R Z5051 u117 117),Z1049,Z1049⟩,⟨Z1899,(R (R Z5646 u63 63) u127 127),Z1899,Z1899⟩,⟨Z2560,(R Z6516 u104 104),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z317 7),Z3827,(R Z7737 u28 28),(R u7 Z317 7)⟩,⟨Z1228,Z5278,Z1228,Z1228⟩,⟨Z2083,(R Z5747 u117 117),Z2083,Z2083⟩,⟨(R u126 Z2813 126),(R Z6772 u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4491,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1574,Z5468,Z1574,Z1574⟩,⟨(R u12 Z2246 12),(R Z5857 u117 117),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u57 Z3032 57),(R (R Z6877 u68 68) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4971 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,(R Z5556 u93 93),Z1746,Z1746⟩,⟨Z2370,(R Z6240 u82 82),Z2370,Z2370⟩,⟨Z3375,(R Z7118 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,(R Z7553 u82 82),(R u1 Z37 1)⟩,⟨Z1105,(R (R Z5221 u63 63) u127 127),Z1105,Z1105⟩,⟨Z1937,Z5670,Z1937,Z1937⟩,⟨(R Z2635 u52 52),Z6588,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z339 7),Z3866,Z7793,(R u7 Z339 7)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R Z5299 u117 117),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R u121 Z2125 121),Z5771,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z6798 u68 68) u82 82),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R Z649 u93 93),Z4640,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5493 u63 63) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u12 Z2262 12),Z5902,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u116 Z3102 116),Z6900,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z798,(R Z4987 u117 117),Z798,Z798⟩,⟨Z1764,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1764,Z1764⟩,⟨Z2423,Z6316,Z2423,Z2423⟩,⟨Z3446,(R Z7338 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3737,(R Z7593 u28 28),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u7 Z1145 7),Z5238,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1975,(R Z5702 u117 117),Z1975,Z1975⟩,⟨(R u116 Z2697 116),(R Z6680 u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4195,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1376,(R Z5423 u93 93),Z1376,Z1376⟩,⟨Z2180,Z5793,Z2180,Z2180⟩,⟨Z2913,(R (R Z6829 u28 28) u68 68),Z2913,Z2913⟩⟩,⟨⟨Z677,(R (R Z4732 u63 63) u127 127),Z677,Z677⟩,⟨(R u1 Z1663 1),(R Z5516 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2295,(R Z6004 u68 68),Z2295,Z2295⟩,⟨(R u62 Z3192 62),(R Z6961 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z853 65),Z5005,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1814 u67 67),Z5601,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2456,(R (R Z6384 u82 82) u104 104),Z2456,Z2456⟩,⟨Z3517,(R Z7413 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z270,Z3780,(R Z7690 u28 28),Z270⟩,⟨(R u20 Z1189 20),Z5262,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u71 Z2021 71),Z5725,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2740,(R Z6732 u68 68),Z2740,Z2740⟩⟩,⟨⟨(R u90 Z486 90),(R Z4396 u93 93),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1464,Z5443,Z1464,Z1464⟩,⟨(R u75 Z2219 75),(R (R Z5827 u63 63) u127 127),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u121 Z2956 121),(R Z6852 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z705,Z4953,Z705,Z705⟩,⟨Z1712,(R Z5537 u93 93),Z1712,Z1712⟩,⟨Z2342,Z6080,Z2342,Z2342⟩,⟨(R Z3315 u127 127),Z7035,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z969 u67 67),(R Z5025 u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1842 u52 52),Z5623,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2505 u104 104),(R Z6456 u28 28),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3595,(R Z7463 u104 104),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3653,(R (R Z7527 u28 28) u82 82),(R u65 Z20 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5056 u63 63) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1919,(R (R Z5651 u63 63) u127 127),Z1919,Z1919⟩,⟨(R Z2582 u52 52),Z6532,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u71 Z322 71),Z3831,(R (R Z7743 u28 28) u104 104),(R u71 Z322 71)⟩,⟨(R Z1233 u84 84),(R (R Z5284 u63 63) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u57 Z2093 57),(R (R Z5751 u63 63) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2825,(R Z6778 u68 68),Z2825,Z2825⟩⟩,⟨⟨Z609,Z4545,Z609,Z609⟩,⟨Z1584,Z5474,Z1584,Z1584⟩,⟨Z2250,(R (R Z5861 u63 63) u127 127),Z2250,Z2250⟩,⟨(R u121 Z3047 121),(R Z6887 u82 82),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z765 12),(R (R Z4975 u93 93) u117 117),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1752,(R Z5560 u93 93),Z1752,Z1752⟩,⟨(R u126 Z2384 126),(R Z6256 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3382,(R Z7293 u82 82),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3706,(R Z7561 u82 82),(R u1 Z41 1)⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z5225 u93 93),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z1948,(R (R Z5679 u63 63) u127 127),Z1948,Z1948⟩,⟨(R u116 Z2643 116),(R Z6612 u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z344 7),Z3875,Z7822,(R u7 Z344 7)⟩,⟨Z1359,(R Z5303 u117 117),Z1359,Z1359⟩,⟨Z2141,(R Z5775 u117 117),Z2141,Z2141⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6806 u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z653,(R (R Z4648 u63 63) u127 127),Z653,Z653⟩,⟨Z1639,(R (R Z5502 u63 63) u127 127),Z1639,Z1639⟩,⟨Z2273,Z5930,Z2273,Z2273⟩,⟨Z3116,Z6921,Z3116,Z3116⟩⟩,⟨⟨(R Z805 u76 76),Z4991,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1787,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1787,Z1787⟩,⟨Z2429,(R Z6332 u104 104),Z2429,Z2429⟩,⟨Z3454,(R (R Z7357 u28 28) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3750,(R Z7607 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),Z5242,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),(R (R Z5707 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z2704 116),Z6705,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4207,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u75 Z1386 75),(R (R Z5427 u93 93) u117 117),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R Z2187 u122 122),(R Z5798 u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2938 57),(R (R Z6834 u68 68) u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z682,Z4925,Z682,Z682⟩,⟨(R u1 Z1674 1),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2304,(R Z6020 u68 68),Z2304,Z2304⟩,⟨(R u126 Z3197 126),Z6976,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u20 Z868 20),(R (R Z5011 u63 63) u127 127),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1818,Z5606,Z1818,Z1818⟩,⟨(R Z2475 u64 64),Z6404,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3524,Z7430,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z289,Z3786,Z7704,Z289⟩,⟨Z1196,Z5266,Z1196,Z1196⟩,⟨Z2032,Z5730,Z2032,Z2032⟩,⟨(R u62 Z2774 62),(R (R Z6738 u28 28) u68 68),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R (R Z4420 u63 63) u93 93) u127 127),(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R u75 (R Z540 u67 67) 75) u76 76)⟩,⟨(R u62 Z1504 62),Z5447,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2223,(R (R (R Z5834 u63 63) u117 117) u127 127),Z2223,Z2223⟩,⟨(R u121 Z2960 121),(R (R Z6858 u68 68) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4957,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1724,Z1724⟩,⟨Z2347,Z6107,Z2347,Z2347⟩,⟨Z3321,(R Z7058 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u20 Z982 20),(R Z5032 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u116 Z1852 116),Z5629,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u57 Z2512 57),Z6472,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,Z7473,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3663,(R (R Z7541 u82 82) u104 104),(R u65 Z28 65)⟩,⟨Z1082,Z5211,Z1082,Z1082⟩,⟨(R Z1923 u117 117),Z5656,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u116 Z2589 116),(R Z6548 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3854,(R (R Z7754 u28 28) u104 104),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5289,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u57 Z2102 57),(R (R Z5760 u63 63) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2837,(R (R Z6783 u28 28) u68 68),Z2837,Z2837⟩⟩,⟨⟨Z621,(R (R Z4552 u63 63) u127 127),Z621,Z621⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5480 u63 63) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2254,(R (R Z5868 u63 63) u127 127),Z2254,Z2254⟩,⟨(R u121 Z3060 121),(R Z6891 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u12 Z775 12),Z4979,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1756,(R (R (R Z5565 u63 63) u93 93) u127 127),Z1756,Z1756⟩,⟨(R u126 Z2391 126),Z6272,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3388,Z7303,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,(R Z7578 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z1128 u82 82) u94 94),(R Z5230 u93 93),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z1957,Z5685,Z1957,Z1957⟩,⟨(R u116 Z2647 116),Z6632,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z3879,Z7827,(R (R Z386 u68 68) u104 104)⟩,⟨(R (R Z1365 u11 11) u28 28),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨Z2161,Z5780,Z2161,Z2161⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z6811 u68 68),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨Z657,(R (R Z4692 u63 63) u127 127),Z657,Z657⟩,⟨Z1651,(R (R Z5508 u63 63) u127 127),Z1651,Z1651⟩,⟨Z2280,(R Z5972 u68 68),Z2280,Z2280⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6926,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z810 u76 76),Z4995,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1793,Z5588,Z1793,Z1793⟩,⟨Z2438,(R Z6352 u82 82),Z2438,Z2438⟩,⟨Z3470,Z7384,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3759,(R Z7623 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5246 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),(R Z5713 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z6716 u68 68),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u12 Z455 12),(R (R Z4251 u63 63) u127 127),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R u90 Z1433 90),Z5432,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2200,(R (R Z5810 u63 63) u127 127),Z2200,Z2200⟩,⟨(R u57 Z2942 57),(R (R Z6841 u28 28) u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z691,Z4930,Z691,Z691⟩,⟨(R u65 Z1694 65),(R Z5524 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2316,Z6043,Z2316,Z2316⟩,⟨(R u126 Z3207 126),Z6985,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u20 Z922 20),Z5015,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1823,Z5612,Z1823,Z1823⟩,⟨Z2484,Z6420,Z2484,Z2484⟩,⟨Z3550,(R Z7445 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z293,Z3803,Z7714,Z293⟩,⟨Z1202,Z5270,Z1202,Z1202⟩,⟨Z2044,Z5735,Z2044,Z2044⟩,⟨(R u62 Z2783 62),(R (R Z6743 u68 68) u104 104),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z4447,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u62 Z1516 62),Z5455,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u75 Z2230 75),Z5844,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6865 u68 68),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z4963,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1734,(R Z5546 u93 93),Z1734,Z1734⟩,⟨(R u62 Z2356 62),Z6124,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3328,Z7064,Z3328,Z3328⟩⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5038 u117 117),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1876,Z5633,Z1876,Z1876⟩,⟨(R u57 Z2524 57),Z6492,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3617,(R Z7494 u82 82),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3672,(R (R Z7547 u82 82) u104 104),(R u65 Z32 65)⟩,⟨Z1098,Z5216,Z1098,Z1098⟩,⟨Z1929,(R (R Z5662 u63 63) u127 127),Z1929,Z1929⟩,⟨Z2625,Z6572,Z2625,Z2625⟩⟩,⟨⟨Z334,Z3861,(R Z7771 u104 104),Z334⟩,⟨(R u121 Z1277 121),(R Z5294 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),Z5766,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2851 u63 63),(R (R Z6788 u68 68) u104 104),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z632,(R (R Z4588 u63 63) u127 127),Z632,Z632⟩,⟨Z1609,Z5488,Z1609,Z1609⟩,⟨(R u12 Z2258 12),(R (R Z5872 u63 63) u127 127),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6895,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z782,Z4983,Z782,Z782⟩,⟨Z1760,(R Z5569 u93 93),Z1760,Z1760⟩,⟨Z2401,(R Z6296 u82 82),Z2401,Z2401⟩,⟨Z3437,Z7324,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3718,(R Z7589 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1971 u104 104),(R Z5694 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2665,(R Z6656 u104 104),Z2665,Z2665⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4092,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1372,(R Z5418 u93 93),Z1372,Z1372⟩,⟨Z2171,Z5786,Z2171,Z2171⟩,⟨(R u116 Z2905 116),(R Z6817 u68 68),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z666,(R (R (R Z4720 u63 63) u117 117) u127 127),Z666,Z666⟩,⟨(R Z1655 u94 94),(R Z5512 u93 93),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2291 u76 76),(R Z5988 u68 68),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u62 Z3181 62),Z6933,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5001 u63 63) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1799,Z5595,Z1799,Z1799⟩,⟨(R Z2451 u127 127),(R Z6368 u82 82),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3505,(R Z7407 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z247,Z3764,(R Z7648 u28 28),Z247⟩,⟨(R u71 Z1174 71),(R Z5254 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),Z5718,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 (R Z2718 u84 84) 116),(R Z6724 u68 68),(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4367 u63 63) u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1455,Z5436,Z1455,Z1455⟩,⟨(R Z2213 u11 11),Z5817,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R u57 Z2947 57),(R (R Z6847 u28 28) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z701 u94 94),Z4934,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1701 65),(R Z5530 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2332,Z6056,Z2332,Z2332⟩,⟨(R u126 Z3303 126),(R Z6995 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5020 u63 63) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1831,Z5617,Z1831,Z1831⟩,⟨(R Z2501 u104 104),Z6436,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3579,(R Z7456 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z297,Z3823,Z7729,Z297⟩,⟨Z1217,Z5274,Z1217,Z1217⟩,⟨Z2053,Z5740,Z2053,Z2053⟩,⟨(R u62 Z2790 62),(R Z6767 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z4467 u63 63) u127 127),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1555,(R (R Z5463 u63 63) u127 127),Z1555,Z1555⟩,⟨Z2242,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2242,Z2242⟩,⟨Z3018,(R Z6870 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z745 71),(R Z4967 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1740,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1740,Z1740⟩,⟨(R u62 Z2364 62),(R Z6152 u104 104),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3339,(R Z7077 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z1038,Z5044,Z1038,Z1038⟩,⟨Z1894,Z5638,Z1894,Z1894⟩,⟨(R u121 Z2542 121),Z6500,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,(R Z7511 u82 82),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39686 ok39686)
