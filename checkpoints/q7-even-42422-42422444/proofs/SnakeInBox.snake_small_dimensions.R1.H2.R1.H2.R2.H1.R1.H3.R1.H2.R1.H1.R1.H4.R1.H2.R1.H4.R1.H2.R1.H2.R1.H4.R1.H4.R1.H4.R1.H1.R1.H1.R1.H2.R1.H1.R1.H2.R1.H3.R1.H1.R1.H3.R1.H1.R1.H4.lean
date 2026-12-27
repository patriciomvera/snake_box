import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s34637 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506553) (lf 90117) (lf 90117)) (node (lf 10773348921001831055364) (lf 85765799608348) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 48933703852101) (lf 9150621000632472748108) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742765) (lf 828753601236353050) (lf 7315742765) (lf 7315742765))) (node (node (lf 79791760605869319544422404) (lf 1116978478555529244) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318390292645) (lf 94565113888808) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854107422429315212) (lf 828752500516749320) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1693419988264583256) (lf 122056528953438) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5436219409) (lf 136348770959418) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503480342) (lf 900814488306450476) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16577716375) (lf 7305577262904345001996) (lf 16577716375) (lf 16577716375)) (node (lf 3195163) (lf 882809992917844030) (lf 3195163) (lf 3195163))) (node (node (lf 1286173) (lf 3892641816) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 126450682822714) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 6493992585651732906004) (lf 15369789603) (lf 15369789603)) (lf 3424585))) (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 8486276978811053899804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614601) (lf 104464343015486) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911055) (lf 855774099891798052) (lf 16040911055) (lf 16040911055))) (node (node (lf 1400971) (lf 125353386082344) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 126450682773544) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 7453250292487068925960) (lf 16040730831) (lf 16040730831)) (node (lf 17181802716) (lf 855774096133701668) (lf 17181802716) (lf 17181802716))) (node (node (lf 5570256915) (lf 136348502523968) (lf 5570256915) (lf 5570256915)) (node (lf 9076626847213796245654) (lf 918828889097732140) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426767385) (lf 747685508469276684) (lf 66526426767385) (lf 66526426767385)) (node (lf 3309863) (lf 114361558171728) (lf 3309863) (lf 3309863))) (node (node (lf 720662262378037388) (lf 1035922479140667416) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 112713432342723) (lf 1035953265466703930) (lf 112713432342723) (lf 112713432342723)) (node (lf 129757741613220) (lf 7453367392674450538516) (lf 129757741613220) (lf 129757741613220)) (lf 3342673))) (node (node (node (lf 2483134469) (lf 4295163915) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 900805692213428252) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893214411) (lf 720657313366704136) (lf 13893214411) (lf 13893214411)) (node (lf 974965) (lf 101166882226224) (lf 974965) (lf 974965))) (node (node (lf 7526974222789667537028) (lf 918828891312324652) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 954875276826345512) (lf 1450033) (lf 1450033)) (node (lf 114912724066449) (lf 7305766411889671651336) (lf 114912724066449) (lf 114912724066449)) (node (lf 3547567) (lf 936849888703545382) (lf 3547567) (lf 3547567))) (node (node (lf 14295408787) (lf 1117004865827602439) (lf 14295408787) (lf 14295408787)) (node (lf 4094009373) (lf 1026920777309962294) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 828755799320117260) (lf 1810525) (lf 1810525)) (node (lf 3244337) (lf 8191327254005001420868) (lf 3244337) (lf 3244337))) (node (node (lf 10671579287) (lf 126450682773528) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172896167502018) (lf 1026937269984591936) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 135805189808295) (lf 101165808402454) (lf 135805189808295) (lf 135805189808295)) (lf 3539297))) (node (node (node (lf 1105927) (lf 819740903416971292) (lf 1105927) (lf 1105927)) (node (lf 783720904639398026) (lf 8412670146501176623132) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082885) (lf 7305604282303086018568) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023543) (lf 972881983854805054) (lf 2023543) (lf 2023543))) (node (node (lf 1302667) (lf 1116992772475125814) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 819749694476828716) (lf 12282388643) (lf 12282388643)) (node (lf 121510599237781) (lf 936823496263729160) (lf 121510599237781) (lf 121510599237781)) (node (lf 3293455) (lf 7969786166841337839658) (lf 3293455) (lf 3293455))) (node (node (lf 819742003734659206) (lf 1117019160754192486) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015575691422) (lf 8412634131997808754742) (lf 105015575691422) (lf 105015575691422)) (node (lf 1827023) (lf 936825695286984716) (lf 1827023) (lf 1827023)) (lf 3408193)) (node (node (lf 3422904355) (lf 954875276826345496) (lf 3422904355) (lf 3422904355)) (node (lf 127007486189767) (lf 954873079279550536) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500509225) (lf 7674701301061115166742) (lf 66527500509225) (lf 66527500509225)) (lf 3441003)))) (node (node (node (node (lf 155659) (lf 3375485) (lf 155659) (lf 155659)) (node (lf 15369281699) (lf 954848888546983964) (lf 15369281699) (lf 15369281699)) (node (lf 48933166948361) (lf 9150611997831264501844) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941733) (lf 7010528444612839030810) (lf 1941733) (lf 1941733))) (node (node (lf 900799099506311300) (lf 100059182333963) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304007577741) (lf 900819985864507432) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 8781388844198808289288) (lf 5436465223) (lf 5436465223)) (node (lf 140754200477912) (lf 747687705076613156) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14026940557) (lf 116557561364544) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091735) (lf 1035922479140831276) (lf 105015777091735) (lf 105015777091735)) (node (lf 135254427353238) (lf 8191020978444014092300) (lf 135254427353238) (lf 135254427353238)) (node (lf 3375389) (lf 104465953521726) (lf 3375389) (lf 3375389))) (node (node (lf 10478164998020038606868) (lf 116553870016536) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 46734412128323) (lf 954873077803057210) (lf 46734412128323) (lf 46734412128323)) (node (lf 1876069) (lf 7305658332095684329492) (lf 1876069) (lf 1876069)) (lf 3195211))) (node (node (node (lf 1204363) (lf 126452897726475) (lf 1204363) (lf 1204363)) (node (lf 127005875298467) (lf 819740898383806492) (lf 127005875298467) (lf 127005875298467)) (node (lf 119310502109321) (lf 936853183950094398) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040960177) (lf 90170691747876) (lf 16040960177) (lf 16040960177))) (node (node (lf 42333143932933) (lf 136347495235591) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449600047) (lf 112155286831144) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 7231916385199915925512) (lf 14966972615) (lf 14966972615)) (node (lf 210014640521278) (lf 1071946878650482724) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10403111059) (lf 918844284475113544) (lf 10403111059) (lf 10403111059)) (node (lf 16644513974) (lf 954857686116761644) (lf 16644513974) (lf 16644513974)) (node (lf 16711885001) (lf 882793497290637324) (lf 16711885001) (lf 16711885001)) (node (lf 3195179) (lf 7969876249829001691198) (lf 3195179) (lf 3195179))) (node (node (lf 990879889489035404) (lf 100059853537304) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125907840311491) (lf 136347495776314) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 7674737328758622568468) (lf 57731273252903) (lf 57731273252903)) (lf 3424597))) (node (node (node (lf 4630814725) (lf 112159246352408) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128457) (lf 85769021030428) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 7305577260705321746440) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 104465953980478) (lf 974899) (lf 974899))) (node (node (lf 253969) (lf 100064618299446) (lf 253969) (lf 253969)) (node (lf 11215841098488869093392) (lf 1117004865827602472) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5704933395) (lf 855758702970912776) (lf 5704933395) (lf 5704933395)) (node (lf 3227913) (lf 1071957877524906022) (lf 3227913) (lf 3227913))) (node (node (lf 14295408773) (lf 1035944471588290644) (lf 14295408773) (lf 14295408773)) (node (lf 35738356244511) (lf 900819985864589366) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820749) (lf 7010555458514021908492) (lf 6241820749) (lf 6241820749)) (node (lf 3424567) (lf 936857581124190278) (lf 3424567) (lf 3424567))) (node (node (lf 14966579351) (lf 112155286831128) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172895966150788) (lf 1035953265466703936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108012517094375590) (lf 87970997403670) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3457381))) (node (node (node (lf 581639) (lf 85771235622940) (lf 581639) (lf 581639)) (node (lf 95668988559498) (lf 1026906484061798428) (lf 95668988559498) (lf 95668988559498)) (node (lf 121509793849485) (lf 792721504474628104) (lf 121509793849485) (lf 121509793849485)) (node (lf 974951) (lf 972885282389688388) (lf 974951) (lf 974951))) (node (node (lf 1433735) (lf 109960491499578) (lf 1433735) (lf 1433735)) (node (lf 12416491669) (lf 8412535047308448284716) (lf 12416491669) (lf 12416491669)) (node (lf 120960776315028) (lf 8781623031379431981064) (lf 120960776315028) (lf 120960776315028)) (node (lf 3227925) (lf 101166479114282) (lf 3227925) (lf 3227925))) (node (node (lf 48929945329673) (lf 819740897712504856) (lf 48929945329673) (lf 48929945329673)) (node (lf 1441187619047702576) (lf 954863183674900534) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241853521) (lf 720660612706942996) (lf 6241853521) (lf 6241853521)) (lf 3522881)) (node (node (lf 15235063971) (lf 1117004865827602456) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 9150611991234194735176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030211084363) (lf 891795196571336726) (lf 61030211084363) (lf 61030211084363)) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 3473789) (lf 548883) (lf 548883)) (node (lf 15369281669) (lf 1116978477548240924) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874249) (lf 9150621013826612281444) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676909) (lf 909828290133966874) (lf 15906676909) (lf 15906676909))) (node (node (lf 109960827576452) (lf 9328607272) (lf 109960827576452) (lf 109960827576452)) (node (lf 1062944631225090188) (lf 1035927976698888232) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989323) (lf 7231871349203642138632) (lf 6375989323) (lf 6375989323)) (node (lf 140754200232120) (lf 765702103586127908) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 11879587985) (lf 125353654517824) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841239) (lf 7822320301741961707564) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901717) (lf 6272568601973985820684) (lf 8120901717) (lf 8120901717)) (node (lf 3490077) (lf 107764488405060) (lf 3490077) (lf 3490077))) (node (node (lf 88521223397525) (lf 136347495235608) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042054213) (lf 954875276826345530) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678058756990325784612) (lf 7969786154746709934100) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3375437))) (node (node (node (lf 1597587) (lf 9060024344) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 9150404801462079504412) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 936859236700815496) (lf 6051162634893771505672) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906513073) (lf 882796797167697958) (lf 15906513073) (lf 15906513073))) (node (node (lf 81000834017446539126980612) (lf 819749699509993516) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 7114063912) (lf 16040468655) (lf 16040468655)) (node (lf 5436465229) (lf 855785093397463048) (lf 5436465229) (lf 5436465229)) (node (lf 3195139) (lf 828759099599880230) (lf 3195139) (lf 3195139))) (node (node (lf 1220629) (lf 1035937874518523976) (lf 1220629) (lf 1220629)) (node (lf 11584834534455804051482) (lf 9150611975841031946284) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14967087259) (lf 87970326315020) (lf 14967087259) (lf 14967087259)) (node (lf 3326251) (lf 936853183077679166) (lf 3326251) (lf 3326251))) (node (node (lf 6375596059) (lf 1026920777309929496) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342661) (lf 1035937872303685696) (lf 112713432342661) (lf 112713432342661)) (node (lf 108203214755541699262988326) (lf 909808495569223700) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3277145))) (node (node (node (lf 13221568645) (lf 126452897726488) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 8486403079600620503068) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 720658412878348296) (lf 59928820162629) (lf 59928820162629)) (node (lf 13651122103079349665842) (lf 114361558630480) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 647199) (lf 100059853537291) (lf 647199) (lf 647199)) (node (lf 97318457409680) (lf 1117009263874179112) (lf 97318457409680) (lf 97318457409680)) (node (lf 46734814781461) (lf 7969876220142187741192) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178765) (lf 7969849215037097885734) (lf 3178765) (lf 3178765))) (node (node (lf 84022336846697872777953286) (lf 1117009265149542484) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362592287) (lf 1035927976698970166) (lf 4362592287) (lf 4362592287)) (node (lf 1810637) (lf 909828289194442764) (lf 1810637) (lf 1810637)) (node (lf 3391803) (lf 999917871512141912) (lf 3391803) (lf 3391803))) (node (node (lf 10805821596) (lf 7114063896) (lf 10805821596) (lf 10805821596)) (node (lf 12027628456416746422278) (lf 1117019159478976576) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 57731273498697) (lf 7010510428015306260502) (lf 57731273498697) (lf 57731273498697)) (lf 3408231))) (node (node (node (lf 1630343) (lf 1026906486007955484) (lf 1630343) (lf 1630343)) (node (lf 59926672416811) (lf 819749693805658152) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510062301325) (lf 891800696276959240) (lf 121510062301325) (lf 121510062301325)) (node (lf 2040055) (lf 999907979665588294) (lf 2040055) (lf 2040055))) (node (node (lf 1695919) (lf 116557561364538) (lf 1695919) (lf 1695919)) (node (lf 11946721428) (lf 94562295431212) (lf 11946721428) (lf 11946721428)) (node (lf 14967054535) (lf 720657313635139596) (lf 14967054535) (lf 14967054535)) (node (lf 3227927) (lf 972870984980430890) (lf 3227927) (lf 3227927))) (node (node (lf 1269787) (lf 918820090991050776) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 9150611981338590085174) (lf 4765294659) (lf 4765294659)) (node (lf 193520355442768) (lf 101165808386068) (lf 193520355442768) (lf 193520355442768)) (lf 3227973)) (node (node (lf 12013887651) (lf 1117009263874179096) (lf 12013887651) (lf 12013887651)) (node (lf 57729259987013) (lf 8412670172889455689804) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076604459) (lf 747685509408800794) (lf 61030076604459) (lf 61030076604459)) (lf 3359091)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 56627600613411) (lf 7379472334386467536924) (lf 56627600613411) (lf 56627600613411)) (node (lf 114912455614661) (lf 87970326421516) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449960527) (lf 972862188887408666) (lf 7449960527) (lf 7449960527))) (node (node (lf 352267) (lf 109960223064104) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 109955995090984) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 8781397851398063046664) (lf 7449862223) (lf 7449862223)) (node (lf 1711431637323710524) (lf 792723701350400036) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1543675923) (lf 9060565056) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 9150485875051465343020) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865689) (lf 7674521151578461880332) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162407) (lf 1071965575314260038) (lf 3162407) (lf 3162407))) (node (node (lf 88521223348365) (lf 900814488306286616) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926090784102505085681668) (lf 1117004865827602490) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 129757741859012) (lf 972878684514615316) (lf 129757741859012) (lf 129757741859012)) (lf 3490125))) (node (node (node (lf 1409359877) (lf 100064886702104) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 954848888547131420) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 7231754255613330292744) (lf 1663051) (lf 1663051)) (node (lf 130857723101360) (lf 999890387479543846) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 112710479093893) (lf 94567328645164) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 1026930672914726952) (lf 12819226791) (lf 12819226791)) (node (lf 114912858317001) (lf 936849886690279432) (lf 114912858317001) (lf 114912858317001)) (node (lf 3318163) (lf 855785095410728998) (lf 3318163) (lf 3318163))) (node (node (lf 83418980732527781374738436) (lf 1026932874287022156) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094124077) (lf 100059853570102) (lf 4094124077) (lf 4094124077)) (node (lf 14899970202) (lf 828753600296828940) (lf 14899970202) (lf 14899970202)) (node (lf 3457325) (lf 891820485338775620) (lf 3457325) (lf 3457325))) (node (node (lf 10805829787) (lf 109955995090968) (lf 10805829787) (lf 10805829787)) (node (lf 125908377247941) (lf 1026932871938015296) (lf 125908377247941) (lf 125908377247941)) (node (lf 127008828350631) (lf 1071938082557460500) (lf 127008828350631) (lf 127008828350631)) (lf 3440993))) (node (node (node (lf 11074183301) (lf 136348502523928) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 8412634117704157593628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344237589254090412032012) (lf 7010438362724686807048) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16510632114) (lf 130854233047150) (lf 16510632114) (lf 16510632114))) (node (node (lf 1187975) (lf 954863185621057590) (lf 1187975) (lf 1187975)) (node (lf 3691405331) (lf 126450951569448) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726248130400632852) (lf 891787499989942280) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3162383) (lf 1071947978162110502) (lf 3162383) (lf 3162383))) (node (node (lf 10256632915856606773254) (lf 1117018061242564708) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015575691422) (lf 8486403093894271664182) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832738461) (lf 7674701295563557027852) (lf 14832738461) (lf 14832738461)) (lf 3244351)) (node (node (lf 1335331) (lf 1026930672914726936) (lf 1335331) (lf 1335331)) (node (lf 12027736546106338197510) (lf 918844282260521032) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731273269289) (lf 855785094336987158) (lf 57731273269289) (lf 57731273269289)) (lf 3309929))) (node (node (node (lf 40134926082057) (lf 1035913683047514123) (lf 40134926082057) (lf 40134926082057)) (node (lf 90673421238059478307651620) (lf 918828887084204072) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132676) (lf 87970057879560) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023607) (lf 114359947558992) (lf 2023607) (lf 2023607))) (node (node (lf 3288473613) (lf 126453166161978) (lf 3288473613) (lf 3288473613)) (node (lf 11437260579116744491030) (lf 1026915279751823404) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14564253847) (lf 6493920523659648335884) (lf 14564253847) (lf 14564253847)) (node (lf 3424537) (lf 7674701315354766327856) (lf 3424537) (lf 3424537))) (node (node (lf 87421711769747) (lf 85769020735512) (lf 87421711769747) (lf 87421711769747)) (node (lf 13356277955) (lf 109955995140154) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 936836693356052500) (lf 7181475939) (lf 7181475939)) (lf 3227975)) (node (node (lf 55528088969251) (lf 1117019159478976536) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535120453641) (lf 8486529206778466173004) (lf 44535120453641) (lf 44535120453641)) (node (lf 13355938164155175485482) (lf 891800697484918810) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3408249))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 155653) (lf 155653)) (node (lf 10773348923201055662084) (lf 85766202261532) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 57729796874309) (lf 1117004865827848268) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693645) (lf 7010510430214329516058) (lf 7315693645) (lf 7315693645))) (node (node (lf 79791760605869320014209030) (lf 1116978478823964700) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 95119232770189) (lf 1116987273641295912) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 7010501413119470108680) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1693419988130267224) (lf 130852622024808) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 9731940489) (lf 109960223064128) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 918828887084367916) (lf 101717107957927) (lf 101717107957927)) (node (lf 135254830153926) (lf 7453151215494289850380) (lf 135254830153926) (lf 135254830153926)) (node (lf 3244315) (lf 891817192172601406) (lf 3244315) (lf 3244315))) (node (node (lf 15944730714125) (lf 4295295000) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 7114063930) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 6494001592850987663380) (lf 15504007363) (lf 15504007363)) (lf 3457353))) (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 774704904928591900) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502125705) (lf 118757994176600) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911023) (lf 891802896910827556) (lf 16040911023) (lf 16040911023))) (node (node (lf 1663115) (lf 126452897726504) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 7114014760) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 7674611221371986198536) (lf 13893198023) (lf 13893198023)) (node (lf 7449862207) (lf 7969903257133114802212) (lf 7449862207) (lf 7449862207))) (node (node (lf 10134659219) (lf 136347495432203) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 9150503889449974857772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900403601361141784) (lf 765699906978791436) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3326247) (lf 118759604682840) (lf 3326247) (lf 3326247))) (node (node (lf 990879889489084564) (lf 94565113888792) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111478853827) (lf 125351439925306) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 7674728321559367811092) (lf 1892455) (lf 1892455)) (lf 3342675))) (node (node (node (lf 4630618117) (lf 9328656408) (lf 4630618117) (lf 4630618117)) (node (lf 26940786647049) (lf 918820090991345692) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980291) (lf 6124985639985762959368) (lf 13758980291) (lf 13758980291)) (node (lf 958563) (lf 855780696961564720) (lf 958563) (lf 958563))) (node (node (lf 7527046280383705464964) (lf 1035922479140667403) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416622121) (lf 1026932871938015272) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027432081) (lf 7453340364479616499720) (lf 14027432081) (lf 14027432081)) (node (lf 3383707) (lf 972878685722574886) (lf 3383707) (lf 3383707))) (node (node (lf 10537312389) (lf 1117004867103031372) (lf 10537312389) (lf 10537312389)) (node (lf 1564735) (lf 1035927976698921014) (lf 1564735) (lf 1564735)) (node (lf 761941) (lf 7010528436916257636364) (lf 761941) (lf 761941)) (node (lf 3309873) (lf 972885278631592004) (lf 3309873) (lf 3309873))) (node (node (lf 12819095707) (lf 7114014744) (lf 12819095707) (lf 12819095707)) (node (lf 7822338331541218279556) (lf 1035944469373550656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720846534) (lf 891800697216483350) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3375461))) (node (node (node (lf 73735) (lf 85765799510027) (lf 73735) (lf 73735)) (node (lf 783720904639398026) (lf 8486457122796149047324) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082829) (lf 738678308946083848) (lf 114912724082829) (lf 114912724082829)) (node (lf 991351) (lf 104464342908990) (lf 991351) (lf 991351))) (node (node (lf 1433739) (lf 4295442443) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 7379517379178834346028) (lf 12282388627) (lf 12282388627)) (node (lf 119311307415701) (lf 8781587002582412951560) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326223) (lf 792726999885283370) (lf 3326223) (lf 3326223))) (node (node (lf 13745439023113) (lf 136348770959466) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015575691422) (lf 8486421108292781178934) (lf 105015575691422) (lf 105015575691422)) (node (lf 1826975) (lf 972854492306014220) (lf 1826975) (lf 1826975)) (lf 3440961)) (node (node (lf 11208532131) (lf 1026932871938015256) (lf 11208532131) (lf 11208532131)) (node (lf 15503794375) (lf 9150539933640156676168) (lf 15503794375) (lf 15503794375)) (node (lf 13282196222757368004680) (lf 7453367393773962166294) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3457387)))) (node (node (node (node (lf 286731) (lf 3391869) (lf 286731) (lf 286731)) (node (lf 11611185285) (lf 1026906483658653724) (lf 11611185285) (lf 11611185285)) (node (lf 57729259970569) (lf 9150621005030519259220) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941709) (lf 8191120065332397817882) (lf 1941709) (lf 1941709))) (node (node (lf 900799099506311300) (lf 100064886702120) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 792728653582860428) (lf 918834384642424872) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 6494001586253917896712) (lf 6376005711) (lf 6376005711)) (node (lf 140754200477880) (lf 8781397866791225835556) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10805715081) (lf 125351036977159) (lf 10805715081) (lf 10805715081)) (node (lf 101717107859607) (lf 94565114052652) (lf 101717107859607) (lf 101717107859607)) (node (lf 135254830006422) (lf 666609717644263436) (lf 135254830006422) (lf 135254830006422)) (node (lf 3391773) (lf 1071961177267748926) (lf 3391773) (lf 3391773))) (node (node (lf 10478164998020038606860) (lf 125351036780568) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 55531042021443) (lf 1026930672914726970) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731139018789) (lf 7969741118750436147220) (lf 57731139018789) (lf 57731139018789)) (lf 3244363))) (node (node (node (lf 1335435) (lf 136348770959367) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 7379517370382741323804) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311039013001) (lf 972881980969123902) (lf 119311039013001) (lf 119311039013001)) (node (lf 17248936145) (lf 792724804620124198) (lf 17248936145) (lf 17248936145))) (node (node (lf 42334217805837) (lf 136348502523944) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 116553870213160) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 7674638242969750470664) (lf 16040714439) (lf 16040714439)) (node (lf 210014103650366) (lf 6494019617145101828134) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 12013723795) (lf 954873081225707592) (lf 12013723795) (lf 12013723795)) (node (lf 34638710399019) (lf 9150539918246993887276) (lf 34638710399019) (lf 34638710399019)) (node (lf 136903762026697) (lf 891800696545394700) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244331) (lf 882809987549134910) (lf 3244331) (lf 3244331))) (node (node (lf 1302559) (lf 900819985864507416) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 918844280247222336) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 891794097059708948) (lf 61029808136231) (lf 61029808136231)) (lf 3490133))) (node (node (node (lf 9463472261) (lf 116557292929048) (lf 9463472261) (lf 9463472261)) (node (lf 10920688686960707141640) (lf 1116978477548437532) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 44535388921925) (lf 7453151213295266594824) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 107764488863812) (lf 811091) (lf 811091))) (node (node (lf 647185) (lf 100059450884107) (lf 647185) (lf 647185)) (node (lf 11215908654132681310224) (lf 1026937269984591912) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1522262859110170642) (lf 7305793433487435923464) (lf 1522262859110170642) (lf 1522262859110170642)) (node (lf 3260681) (lf 7305766428382346068006) (lf 3260681) (lf 3260681))) (node (node (lf 954848892909928580) (lf 1035944469373550603) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362592315) (lf 918834384642506806) (lf 4362592315) (lf 4362592315)) (node (lf 6241820701) (lf 7969786150348663422988) (lf 6241820701) (lf 6241820701)) (node (lf 3473719) (lf 972886378143219782) (lf 3473719) (lf 3473719))) (node (node (lf 14966841503) (lf 116553870213144) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167501956) (lf 125351439925312) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108016365720617126) (lf 6272631657866327261206) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506533))) (node (node (node (lf 1122439) (lf 900805696441352220) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 9150611967044938924060) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 101165808287752) (lf 130305886871693) (lf 130305886871693)) (node (lf 974903) (lf 107762877792324) (lf 974903) (lf 974903))) (node (node (lf 1695879) (lf 112155286781963) (lf 1695879) (lf 1695879)) (node (lf 12349489316) (lf 8486322023603420708908) (lf 12349489316) (lf 12349489316)) (node (lf 118761551593620) (lf 1071931485487693832) (lf 118761551593620) (lf 118761551593620)) (node (lf 3326229) (lf 7969876238833885413418) (lf 3326229) (lf 3326229))) (node (node (lf 1261056275853262868) (lf 85765799510040) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 175926223028272) (lf 9150539923744552026166) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585318752055656528) (lf 747685509006147604) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3547567)) (node (node (lf 11476983971) (lf 1026937269984591896) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 1035937872572366920) (lf 1646665) (lf 1646665)) (node (lf 61030211084331) (lf 7674755344256643710998) (lf 61030211084331) (lf 61030211084331)) (lf 3309935)))) (node (node (node (node (lf 548899) (lf 3506557) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 6715389547731715719196) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745161) (lf 1117018059967381604) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906480301) (lf 101165405372442) (lf 15906480301) (lf 15906480301))) (node (node (lf 1138699) (lf 9060220968) (lf 1138699) (lf 1138699)) (node (lf 1062946280693858444) (lf 100062672109608) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731147) (lf 7674593206973476683784) (lf 7449731147) (lf 7449731147)) (node (lf 893021) (lf 828759099465662500) (lf 893021) (lf 893021))) (node (node (lf 14027071633) (lf 126452897726528) (lf 14027071633) (lf 14027071633)) (node (lf 100617327796375) (lf 8412616112101741101100) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385241) (lf 6493929530858903093260) (lf 5973385241) (lf 5973385241)) (node (lf 3522845) (lf 936857586492899398) (lf 3522845) (lf 3522845))) (node (node (lf 88521223397517) (lf 819749693805658136) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042086981) (lf 1026932871938015290) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076771388835266596) (lf 792714905257377812) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391821))) (node (node (node (lf 1597603) (lf 9328459800) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652230) (lf 85766202408988) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 972888033719779464) (lf 6272523563778688778248) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 17248690353) (lf 891803996422455334) (lf 17248690353) (lf 17248690353))) (node (node (lf 112710479126669) (lf 94561892663303) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452199) (lf 136347495432232) (lf 11745452199) (lf 11745452199)) (node (lf 5436448841) (lf 882806691161735176) (lf 5436448841) (lf 5436448841)) (node (lf 3227907) (lf 7010555472807673069606) (lf 3227907) (lf 3227907))) (node (node (lf 15944596496403) (lf 1035937872303685643) (lf 15944596496403) (lf 15944596496403)) (node (lf 11584834534455803985946) (lf 1035922479409578028) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14832722075) (lf 7010501415318493364236) (lf 14832722075) (lf 14832722075)) (node (lf 3375405) (lf 972881980096708670) (lf 3375405) (lf 3375405))) (node (node (lf 4228112407) (lf 1035927976698888216) (lf 4228112407) (lf 4228112407)) (node (lf 125908377215173) (lf 109958276907072) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563847118569510) (lf 7969930269934786052116) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3318163))) (node (node (node (lf 10000375941) (lf 126450682494987) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 900805694495195164) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 6124994647185017716744) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 118759605141592) (lf 2023651) (lf 2023651))) (node (node (lf 647215) (lf 100064886784054) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 1035953265466703912) (lf 1466419) (lf 1466419)) (node (lf 51133264076869) (lf 882780300735184904) (lf 51133264076869) (lf 51133264076869)) (node (lf 3195149) (lf 855775195645329446) (lf 3195149) (lf 3195149))) (node (node (lf 10256524826167014998022) (lf 1035953267681312868) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34638576148527) (lf 100062672191542) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810589) (lf 972878683977744396) (lf 1810589) (lf 1810589)) (node (lf 3473723) (lf 1071975465952804952) (lf 3473723) (lf 3473723))) (node (node (lf 88521290514576) (lf 136347495432216) (lf 88521290514576) (lf 88521290514576)) (node (lf 98531217785703672605851654) (lf 136347495776320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498665) (lf 7969741119849947774998) (lf 57731273498665) (lf 57731273498665)) (lf 3424615))) (node (node (node (lf 1122313) (lf 1026906483658555403) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 94561892663336) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 936836692550746120) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712130743) (lf 108862389420102) (lf 16712130743) (lf 16712130743))) (node (node (lf 7600842271574581133446) (lf 125351036928011) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12349374612) (lf 900814488306401324) (lf 12349374612) (lf 12349374612)) (node (lf 16577716441) (lf 6051198665889813790732) (lf 16577716441) (lf 16577716441)) (node (lf 3277079) (lf 855785096081817648) (lf 3277079) (lf 3277079))) (node (node (lf 85231410240267290920763402) (lf 954848888546885656) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033730115) (lf 1035927976967716918) (lf 5033730115) (lf 5033730115)) (node (lf 193520221225040) (lf 855771900063236116) (lf 193520221225040) (lf 193520221225040)) (lf 3342661)) (node (node (lf 15235113123) (lf 1035953265466703896) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 8486457149184428113996) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355938164705535475786) (lf 765699907918315546) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 7527046286976412385308) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125765) (lf 792710508083281932) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449960495) (lf 747687708834709540) (lf 7449960495) (lf 7449960495))) (node (node (lf 614411) (lf 112159246352424) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 112155286781992) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 6494019600652427411464) (lf 14027448523) (lf 14027448523)) (node (lf 2105581) (lf 855785095276511268) (lf 2105581) (lf 2105581))) (node (node (lf 1812111379) (lf 7114063883) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 7822338316140471222316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120901705) (lf 6272586616372495335436) (lf 8120901705) (lf 8120901705)) (node (lf 3211559) (lf 972888582535184458) (lf 3211559) (lf 3211559))) (node (node (lf 121506840682645) (lf 918828887084204056) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681079912863791333380) (lf 1026937269984591930) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 129757741858980) (lf 101165002719252) (lf 129757741858980) (lf 129757741858980)) (lf 3539277))) (node (node (node (lf 2483101701) (lf 9060171800) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 1026906483658801180) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175202411205714526218) (lf 7453115184498247565320) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1153052362329948336) (lf 91270203375654) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 112711552835717) (lf 900814492534374444) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 1035937872303685672) (lf 16040452263) (lf 16040452263)) (node (lf 14027448525) (lf 972878683709308936) (lf 14027448525) (lf 14027448525)) (node (lf 3326211) (lf 882806693175001126) (lf 3326211) (lf 3326211))) (node (node (lf 10182981044251920580612) (lf 1035940073541779532) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4094124061) (lf 900819985864540214) (lf 4094124061) (lf 4094124061)) (node (lf 122060556288154) (lf 7010510422517748121612) (lf 122060556288154) (lf 122060556288154)) (node (lf 3522861) (lf 7969903274725300846660) (lf 3522861) (lf 3522861))) (node (node (lf 10805829783) (lf 112155286781976) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289221) (lf 1035940071326974016) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726941383) (lf 720660612841160726) (lf 135805726941383) (lf 135805726941383)) (lf 3473761))) (node (node (node (lf 13221666949) (lf 136348770959384) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 8486421093999130017820) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947084) (lf 675614717875765256) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 991349) (lf 882809991307231294) (lf 991349) (lf 991349))) (node (node (lf 1302673) (lf 1026920779927552054) (lf 1302673) (lf 1302673)) (node (lf 1499315) (lf 1117019159478976552) (lf 1499315) (lf 1499315)) (node (lf 102762974726246480931749908) (lf 7674755336560062316552) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3211535) (lf 7010555475006696325162) (lf 3211535) (lf 3211535))) (node (node (lf 10671546515) (lf 126450951569419) (lf 10671546515) (lf 10671546515)) (node (lf 12819284142) (lf 900819988146356278) (lf 12819284142) (lf 12819284142)) (node (lf 1826911) (lf 855760901994168332) (lf 1826911) (lf 1826911)) (lf 3309887)) (node (node (lf 2617548835) (lf 1035937872303685656) (lf 2617548835) (lf 2617548835)) (node (lf 13490512067) (lf 9150503904843137646664) (lf 13490512067) (lf 13490512067)) (node (lf 66527500738633) (lf 882806692101259286) (lf 66527500738633) (lf 66527500738633)) (lf 3342697))) (node (node (node (lf 79790579942186610048679940) (lf 1035913685531148316) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90673421238059478307651596) (lf 954857684640038952) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8117504253868195217548) (lf 6125057697579801018376) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2039929) (lf 999917875270238296) (lf 2039929) (lf 2039929))) (node (node (lf 5435957261) (lf 7114014731) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578662) (lf 1035922479140782124) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577667223) (lf 828743704692031500) (lf 16577667223) (lf 16577667223)) (node (lf 3490073) (lf 855780693203468336) (lf 3490073) (lf 3490073))) (node (node (lf 10671595675) (lf 1116978477548142616) (lf 10671595675) (lf 10671595675)) (node (lf 13624713411) (lf 112155286831162) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 972865490375082004) (lf 7181492323) (lf 7181492323)) (lf 3260743)) (node (node (lf 24741763391493) (lf 136347495776280) (lf 24741763391493) (lf 24741763391493)) (node (lf 57730333745223) (lf 1026932872340865100) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 936836693758705690) (lf 1941613) (lf 1941613)) (lf 3424633))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 900805692213231644) (lf 11611185315) (lf 11611185315)) (node (lf 44535120437257) (lf 8486529211176512684116) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693613) (lf 6494019610548032061466) (lf 7315693613) (lf 7315693613))) (node (node (lf 110510650499205) (lf 94567328481320) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739125901) (lf 100059450884136) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 7674584199774221926408) (lf 1695823) (lf 1695823)) (node (lf 136905775325369) (lf 6494001601647080685604) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805715085) (lf 112159246352448) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957911) (lf 954857684640202796) (lf 101717107957911) (lf 101717107957911)) (node (lf 122060287819926) (lf 7674512144379207122956) (lf 122060287819926) (lf 122060287819926)) (node (lf 3277083) (lf 936853188446388286) (lf 3277083) (lf 3277083))) (node (node (lf 33537050976269) (lf 109955994943512) (lf 33537050976269) (lf 33537050976269)) (node (lf 1017924579749298371) (lf 136347495432250) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 15504007331) (lf 828753600833699860) (lf 15504007331) (lf 15504007331)) (lf 3490121))) (node (node (node (lf 1335431) (lf 9059893259) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952419553286) (lf 9150359765465805717532) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119311039013061) (lf 101166210785318) (lf 119311039013061) (lf 119311039013061)) (node (lf 131407076245678) (lf 936838893184614436) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1155085) (lf 126450682626059) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 136347495383080) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 828759097586614280) (lf 14966972619) (lf 14966972619)) (node (lf 210014640652382) (lf 936838889426518052) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10403094675) (lf 136348770959424) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 8412670155297269645356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368585) (lf 101165808320524) (lf 14564368585) (lf 14564368585)) (node (lf 3424553) (lf 7305793463174249873470) (lf 3424553) (lf 3424553))) (node (node (lf 990879889489084556) (lf 1116987273641295896) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907571876035) (lf 1117018059967332410) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616135) (lf 7969876226739257507860) (lf 61029942616135) (lf 61029942616135)) (lf 3375445))) (node (node (node (lf 2483200005) (lf 109960223064088) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128485) (lf 954848888547180572) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893198019) (lf 6493920521460625080328) (lf 13893198019) (lf 13893198019)) (node (lf 958515) (lf 891809493980594224) (lf 958515) (lf 958515))) (node (node (lf 7527046286980976582794) (lf 94567328989228) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416605737) (lf 1035940071326973992) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027399313) (lf 7674701293364533772296) (lf 14027399313) (lf 14027399313)) (node (lf 3178761) (lf 999900283486847014) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670533) (lf 1026937272333533268) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356244535) (lf 100062672142390) (lf 35738356244535) (lf 35738356244535)) (node (lf 761933) (lf 7969759128750899150860) (lf 761933) (lf 761933)) (node (lf 3359031) (lf 8781623064364780814404) (lf 3359031) (lf 3359031))) (node (node (lf 14966579355) (lf 136347495383064) (lf 14966579355) (lf 14966579355)) (node (lf 8412634141899923931268) (lf 116555346772032) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846502) (lf 936836693490270230) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391845))) (node (node (node (lf 188423) (lf 85771235573788) (lf 188423) (lf 188423)) (node (lf 95669055742090) (lf 954848890023739420) (lf 95669055742090) (lf 95669055742090)) (node (lf 130305886871749) (lf 747685508200841224) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121147495) (lf 891820489096872004) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695883) (lf 9328656442) (lf 1695883) (lf 1695883)) (node (lf 12416606373) (lf 7527091331768779194412) (lf 12416606373) (lf 12416606373)) (node (lf 121510330671253) (lf 8191327221019652587528) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178773) (lf 855785095679164458) (lf 3178773) (lf 3178773))) (node (node (lf 48929945346069) (lf 85764591550488) (lf 48929945346069) (lf 48929945346069)) (node (lf 1441187619047702576) (lf 8412670160794827784246) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6376104025) (lf 720658413683654676) (lf 6376104025) (lf 6376104025)) (lf 3473729)) (node (node (lf 11476967587) (lf 1035940071326973976) (lf 11476967587) (lf 11476967587)) (node (lf 15503777987) (lf 8486529204579442917448) (lf 15503777987) (lf 15503777987)) (node (lf 13282128667113555558440) (lf 7674728322658879438870) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3506539)))) (node (node (node (node (lf 548875) (lf 3416479) (lf 548875) (lf 548875)) (node (lf 15369347237) (lf 1035913683047612444) (lf 15369347237) (lf 15369347237)) (node (lf 57730333810761) (lf 1117009263874359380) (lf 57730333810761) (lf 57730333810761)) (node (lf 1941677) (lf 765696606027989018) (lf 1941677) (lf 1941677))) (node (node (lf 109960357789828) (lf 9060171816) (lf 109960357789828) (lf 109960357789828)) (node (lf 1062946280693907620) (lf 954863182198259752) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449747535) (lf 828753600028393480) (lf 7449747535) (lf 7449747535)) (node (lf 1153058410315055288) (lf 7010528450110397169700) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 11879456905) (lf 125353386082368) (lf 11879456905) (lf 11879456905)) (node (lf 135802102669479) (lf 1116987273641459756) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 8781316788803793485836) (lf 1777753) (lf 1777753)) (node (lf 3440925) (lf 891820490707484740) (lf 3440925) (lf 3440925))) (node (node (lf 85837127663780156267462668) (lf 126450682626072) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 46734412161093) (lf 109958276907066) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304280644) (lf 747678908983590932) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293515))) (node (node (node (lf 1597579) (lf 85770966892568) (lf 1597579) (lf 1597579)) (node (lf 819750800901554310) (lf 7822239228152575868956) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 972891882211819716) (lf 5460866824533992112136) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 17248936113) (lf 101166211137574) (lf 17248936113) (lf 17248936113))) (node (node (lf 80999653353768227677749252) (lf 136348770959400) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 125351036977192) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 7969786148149640167432) (lf 16040845519) (lf 16040845519)) (node (lf 2105593) (lf 828755801064947750) (lf 2105593) (lf 2105593))) (node (node (lf 12013756563) (lf 954873081494143048) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 8486529189186280128556) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354006204616) (lf 936836692819181580) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260715) (lf 891817186803892286) (lf 3260715) (lf 3260715))) (node (node (lf 2080595991) (lf 918834384642424856) (lf 2080595991) (lf 2080595991)) (node (lf 117111747322053) (lf 954873077803057216) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118798918) (lf 8781541973183208931348) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539285))) (node (node (node (lf 10000343173) (lf 125353386082328) (lf 10000343173) (lf 10000343173)) (node (lf 10920940892388331929636) (lf 7527172387765978988572) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 44535388921869) (lf 7674512142180183867400) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 108864000491590) (lf 811059) (lf 811059))) (node (node (lf 253963) (lf 100064886734902) (lf 253963) (lf 253963)) (node (lf 11879702701) (lf 1035944469373550632) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 7453367386077380771848) (lf 1744981) (lf 1744981)) (node (lf 3293449) (lf 7453340380972290916390) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 1035944471856726100) (lf 1237015) (lf 1237015)) (node (lf 4362592311) (lf 954863182198341686) (lf 4362592311) (lf 4362592311)) (node (lf 6241755165) (lf 792710507210866700) (lf 6241755165) (lf 6241755165)) (node (lf 3522871) (lf 972888577166475338) (lf 3522871) (lf 3522871))) (node (node (lf 88521290514576) (lf 125351036977176) (lf 88521290514576) (lf 88521290514576)) (node (lf 1630279) (lf 1117018059967332416) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 6493992586751244533782) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539301))) (node (node (node (lf 1237127) (lf 900805696709787676) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 9150620974244193681436) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301381) (lf 855771899257929736) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986798647) (lf 936857584882286662) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433759) (lf 112159514787898) (lf 1433759) (lf 1433759)) (node (lf 12349489300) (lf 819749697295401004) (lf 12349489300) (lf 12349489300)) (node (lf 120960574849172) (lf 5534689831825006821388) (lf 120960574849172) (lf 120960574849172)) (node (lf 3162391) (lf 909820590197129258) (lf 3162391) (lf 3162391))) (node (node (lf 1261056275853262856) (lf 85766202163224) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 175926223011888) (lf 8486529194683838267446) (lf 175926223011888) (lf 175926223011888)) (node (lf 193520355475544) (lf 765699907515662356) (lf 193520355475544) (lf 193520355475544)) (lf 3178821)) (node (node (lf 12013854883) (lf 1035944469373550616) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453701) (lf 9150620998433449492552) (lf 44535120453701) (lf 44535120453701)) (node (lf 59930564976683) (lf 7969930271034297679894) (lf 59930564976683) (lf 59930564976683)) (lf 3342703)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 774704901707366428) (lf 1368103) (lf 1368103)) (node (lf 99135164195684672269221896) (lf 1117019159479009382) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1957999) (lf 7453340374375221149722) (lf 1957999) (lf 1957999))) (node (node (lf 106507) (lf 4295294987) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 1116992771199516712) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 7969741112153366380552) (lf 6375989319) (lf 6375989319)) (node (lf 892989) (lf 7010555471708161441828) (lf 892989) (lf 892989))) (node (node (lf 14027202705) (lf 126450682822667) (lf 14027202705) (lf 14027202705)) (node (lf 105015642742935) (lf 8486403088396713525292) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865737) (lf 7231799293808627335180) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178789) (lf 972886383511928902) (lf 3178789) (lf 3178789))) (node (node (lf 86322065875085) (lf 94561892663320) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412128261) (lf 1035940071326974010) (lf 46734412128261) (lf 46734412128261)) (node (lf 107598678076773038304034852) (lf 855785094202769428) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3440973))) (node (node (node (lf 7158066364012550996100) (lf 94567328481304) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 900805692213379100) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 972891882211819656) (lf 6493884492663606050824) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140753462198480) (lf 936839992696242214) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 112711552868493) (lf 94561892663307) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226795) (lf 918844280247222312) (lf 12819226795) (lf 12819226795)) (node (lf 5436416017) (lf 891813890416492552) (lf 5436416017) (lf 5436416017)) (node (lf 3252619) (lf 7969786164642314584102) (lf 3252619) (lf 3252619))) (node (node (lf 46731190542357) (lf 1117002667811340360) (lf 46731190542357) (lf 46731190542357)) (node (lf 11584825526706189451290) (lf 9150620983040286703660) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14966939803) (lf 7969732107153134878732) (lf 14966939803) (lf 14966939803)) (node (lf 3391789) (lf 7674737355146901635140) (lf 3391789) (lf 3391789))) (node (node (lf 6375596055) (lf 100062672109592) (lf 6375596055) (lf 6375596055)) (node (lf 117111478853765) (lf 1117002666804314176) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143526599) (lf 936830093333495828) (lf 131407143526599) (lf 131407143526599)) (lf 3375457))) (node (node (node (lf 11074117765) (lf 9060565016) (lf 11074117765) (lf 11074117765)) (node (lf 58827831894059) (lf 9150485866255372320796) (lf 58827831894059) (lf 58827831894059)) (node (lf 59928551661581) (lf 6493929528659879837704) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023603) (lf 122058140024926) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044590002182) (lf 900819990092513334) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 125351439925288) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 7674737322161552801800) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244301) (lf 936839988938145830) (lf 3244301) (lf 3244301))) (node (node (lf 10256632912558071889926) (lf 1035953265466703883) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4228341815) (lf 1116992771199598646) (lf 4228341815) (lf 4228341815)) (node (lf 14832804045) (lf 101164465848332) (lf 14832804045) (lf 14832804045)) (lf 3506491)) (node (node (lf 10805821584) (lf 918844280247222296) (lf 10805821584) (lf 10805821584)) (node (lf 12027736542807803314182) (lf 8412634141893413404744) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500755017) (lf 6494019608349008805910) (lf 66527500755017) (lf 66527500755017)) (lf 3457383))) (node (node (node (lf 22541666230281) (lf 1026906486276390940) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941055082509) (lf 94562295316520) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 972865489569775624) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023655) (lf 111061412675658) (lf 2023655) (lf 2023655))) (node (node (lf 1187857) (lf 125353654517818) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 918828887084318764) (lf 1499191) (lf 1499191)) (node (lf 14967054487) (lf 6124985642184786214924) (lf 14967054487) (lf 14967054487)) (node (lf 3293463) (lf 972878686393663536) (lf 3293463) (lf 3293463))) (node (node (lf 10404098780955983101962) (lf 1026906483658555416) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 5570601027) (lf 9150620988537844842550) (lf 5570601027) (lf 5570601027)) (node (lf 1859683) (lf 882793497827508244) (lf 1859683) (lf 1859683)) (lf 3162439)) (node (node (lf 8338730055520019054755) (lf 125351439925272) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852103) (lf 954875278302806092) (lf 48933703852103) (lf 48933703852103)) (node (lf 13355938164705535475754) (lf 855771900465889306) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 7822194192156302082076) (lf 56628540153895) (lf 56628540153895)) (node (lf 110514274869385) (lf 96767761621040) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927727) (lf 792723705108496420) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155211) (lf 116557292929064) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 116553870164008) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 7010528434717234380808) (lf 14027448519) (lf 14027448519)) (node (lf 2105565) (lf 101166076461092) (lf 2105565) (lf 2105565))) (node (node (lf 1812127763) (lf 9329000512) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 8412634126500250615852) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973286937) (lf 828747003226963980) (lf 5973286937) (lf 5973286937)) (node (lf 3227943) (lf 111063023288394) (lf 3227943) (lf 3227943))) (node (node (lf 121506840682637) (lf 954857684640038936) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681115941660810297348) (lf 116555346772026) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 125909249589412) (lf 7674701299961603538964) (lf 125909249589412) (lf 125909249589412)) (lf 3178833))) (node (node (node (lf 4630585349) (lf 9328607256) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 85769020981276) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 7674476113383164837896) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140753461969072) (lf 792727003643379754) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 112711552966797) (lf 900814492802809900) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 109958276907048) (lf 16040583343) (lf 16040583343)) (node (lf 14027448521) (lf 101164197412872) (lf 14027448521) (lf 14027448521)) (node (lf 3449251) (lf 891813892429758502) (lf 3449251) (lf 3449251))) (node (node (lf 10537312403) (lf 1035940071326973963) (lf 10537312403) (lf 10537312403)) (node (lf 4362575917) (lf 918834384642457654) (lf 4362575917) (lf 4362575917)) (node (lf 14765605018) (lf 747674510937079820) (lf 14765605018) (lf 14765605018)) (node (lf 3178801) (lf 7969930296323065118788) (lf 3178801) (lf 3178801))) (node (node (lf 12819112095) (lf 116553870163992) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311429) (lf 112157300195392) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941351) (lf 6272586621870053474326) (lf 135805726941351) (lf 135805726941351)) (lf 3490145))) (node (node (node (lf 13221798021) (lf 85770966990876) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267570048622602) (lf 918820093004709916) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 100344827939107644646129676) (lf 720660611901636616) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958565) (lf 909831589071503422) (lf 958565) (lf 958565))) (node (node (lf 1433745) (lf 1035927979182309430) (lf 1433745) (lf 1433745)) (node (lf 1466531) (lf 136347495776296) (lf 1466531) (lf 1466531)) (node (lf 102762974726248130400518164) (lf 7969930263337716285448) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3244303) (lf 7305703380186586021930) (lf 3244303) (lf 3244303))) (node (node (lf 12282159251) (lf 1117019160485757030) (lf 12282159251) (lf 12282159251)) (node (lf 12819284126) (lf 9150485880549023481910) (lf 12819284126) (lf 12819284126)) (node (lf 778319) (lf 7969876222341210996748) (lf 778319) (lf 778319)) (lf 3350935)) (node (node (lf 2885984291) (lf 109958276907032) (lf 2885984291) (lf 2885984291)) (node (lf 127007083520195) (lf 8412670170690432434248) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500738601) (lf 972878684648833046) (lf 66527500738601) (lf 66527500738601)) (lf 3359083))) (node (node (node (lf 79791760533807327459983364) (lf 85769020735499) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90673421238057828838834188) (lf 1026915279751708712) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707800064226900869260) (lf 6272631650169745866760) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13872496543863466164312) (lf 118757994070104) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3288473609) (lf 9329000506) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 94565114003500) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16577716423) (lf 7010429357724455305228) (lf 16577716423) (lf 16577716423)) (node (lf 3522841) (lf 7969930285327948841008) (lf 3522841) (lf 3522841))) (node (node (lf 10537361555) (lf 94560953106456) (lf 10537361555) (lf 10537361555)) (node (lf 15235326147) (lf 116553870213178) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 87970863185940) (lf 15504023779) (lf 15504023779)) (lf 3293511)) (node (node (lf 55528357437477) (lf 774704900767809564) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964745) (lf 9150611993433217990732) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742821) (lf 972865490777735194) (lf 7315742821) (lf 7315742821)) (lf 3449251))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 918820090991149084) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745221) (lf 1026937270387376212) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315497005) (lf 828755800259641370) (lf 7315497005) (lf 7315497005))) (node (node (lf 79174032212100) (lf 100064618266664) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390243469) (lf 100059853537320) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 738665112659066888) (lf 5436465227) (lf 5436465227)) (node (lf 141303956054201) (lf 828753601907441700) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11879456909) (lf 116557292929088) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 1026915279751872556) (lf 105015777091751) (lf 105015777091751)) (node (lf 135254830153878) (lf 7969660049559096819724) (lf 135254830153878) (lf 135254830153878)) (node (lf 3293467) (lf 972881985465417790) (lf 3293467) (lf 3293467))) (node (node (lf 10478164980977407000588) (lf 112155286634520) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 918844280247222330) (lf 1613893) (lf 1613893)) (node (lf 1035953273856082082) (lf 7010510426915794632724) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3162443))) (node (node (node (lf 1597575) (lf 100064618266635) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 819740897981153308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455598217) (lf 909831586185822270) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960209) (lf 972867690203643940) (lf 16040960209) (lf 16040960209))) (node (node (lf 42333143965709) (lf 9060565032) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449468967) (lf 109955995140136) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 7010555456314998652936) (lf 16040714443) (lf 16040714443)) (node (lf 210014640652350) (lf 972867686445547556) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12013707411) (lf 918844284206678088) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 8486457131592242069548) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 855771899526365196) (lf 16711885013) (lf 16711885013)) (node (lf 3457321) (lf 7674728344649111994430) (lf 3457321) (lf 3457321))) (node (node (lf 990878240020267148) (lf 100059450884120) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289283) (lf 1117019159478976570) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616103) (lf 882786897804951572) (lf 61029942616103) (lf 61029942616103)) (lf 3391829))) (node (node (node (lf 4630683653) (lf 109960491499544) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 1026906483658850332) (lf 57727112224777) (lf 57727112224777)) (node (lf 927853687049044106) (lf 828743704423596040) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974931) (lf 96767761514544) (lf 974931) (lf 974931))) (node (node (lf 7527046286980775231620) (lf 1116987274916986924) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416572945) (lf 112157300195368) (lf 35737416572945) (lf 35737416572945)) (node (lf 941365585509941392) (lf 7969849198544423469064) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3211529) (lf 101166210678822) (lf 3211529) (lf 3211529))) (node (node (lf 14295474325) (lf 1026937272601968724) (lf 14295474325) (lf 14295474325)) (node (lf 35738356244527) (lf 1116992771199549494) (lf 35738356244527) (lf 35738356244527)) (node (lf 761885) (lf 765688909446594572) (lf 761885) (lf 761885)) (node (lf 3408183) (lf 7969930297422576746566) (lf 3408183) (lf 3408183))) (node (node (lf 12819095703) (lf 109955995140120) (lf 12819095703) (lf 12819095703)) (node (lf 8412670170696942895236) (lf 1117009263874179136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1071983720075411622) (lf 972865490509299734) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3424613))) (node (node (node (lf 319495) (lf 85766202163211) (lf 319495) (lf 319495)) (node (lf 94569476931722) (lf 9150539909450900865052) (lf 94569476931722) (lf 94569476931722)) (node (lf 112713566560397) (lf 765699906710355976) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 936856485370658884) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302663) (lf 109960223064122) (lf 1302663) (lf 1302663)) (node (lf 12013838485) (lf 7822239236948668891180) (lf 12013838485) (lf 12013838485)) (node (lf 120960776315076) (lf 972852293282758664) (lf 120960776315076) (lf 120960776315076)) (node (lf 3195157) (lf 972878685991010346) (lf 3195157) (lf 3195157))) (node (node (lf 48929945346057) (lf 774704900767711256) (lf 48929945346057) (lf 48929945346057)) (node (lf 175926223028284) (lf 8486457137089800208438) (lf 175926223028284) (lf 175926223028284)) (node (lf 6376071249) (lf 828744804740546580) (lf 6376071249) (lf 6376071249)) (lf 3506497)) (node (node (lf 12013838499) (lf 112157300195352) (lf 12013838499) (lf 12013838499)) (node (lf 15503843527) (lf 1026930673317609544) (lf 15503843527) (lf 15503843527)) (node (lf 13282196222757367775272) (lf 7969876227838769135638) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3539307)))) (node (node (node (node (lf 286739) (lf 3441021) (lf 286739) (lf 286739)) (node (lf 125905692565637) (lf 85769020833820) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852041) (lf 1035953265735155812) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676941) (lf 8781415875692177211418) (lf 15906676941) (lf 15906676941))) (node (node (lf 109960827576454) (lf 3892641803) (lf 109960827576454) (lf 109960827576454)) (node (lf 1062946280693907596) (lf 1026920777309929512) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302214727) (lf 7010510420318724866056) (lf 5302214727) (lf 5302214727)) (node (lf 136905708208312) (lf 7969759141945038684196) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 14026940553) (lf 125351036977163) (lf 14026940553) (lf 14026940553)) (node (lf 135802102669463) (lf 7527172396562072010796) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385289) (lf 6051207673089068548108) (lf 5973385289) (lf 5973385289)) (node (lf 3473693) (lf 936856486981271620) (lf 3473693) (lf 3473693))) (node (node (lf 10478164998020038557708) (lf 7113867288) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 55530505183301) (lf 1117002666804314170) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280612) (lf 6494019607249497178132) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342667))) (node (node (node (lf 1335443) (lf 85771235328024) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 8412535038512355262492) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7969930299079227113608) (lf 720652915320127496) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040730801) (lf 855775199403425830) (lf 16040730801) (lf 16040730801))) (node (node (lf 81000833945388945089052676) (lf 819749693805658123) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 126450682822696) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 792708308187611144) (lf 1712209) (lf 1712209)) (node (lf 3187075) (lf 7010528451209908797478) (lf 3187075) (lf 3187075))) (node (node (lf 801725406134829203) (lf 1026930675263766600) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11584834534455804051498) (lf 1026915280154820652) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14967087307) (lf 972865489838211084) (lf 14967087307) (lf 14967087307)) (node (lf 3309867) (lf 7969930293024530235454) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 954863182198259736) (lf 4228112411) (lf 4228112411)) (node (lf 125907840344261) (lf 1026930672914726976) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798886) (lf 7674755343157132083220) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178841))) (node (node (node (lf 11074084997) (lf 125353654517784) (lf 11074084997) (lf 11074084997)) (node (lf 10920940892388331929608) (lf 7822320292945868685340) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 42336231399437) (lf 666607518621007880) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 111063023747146) (lf 679987) (lf 679987))) (node (node (lf 385035) (lf 100064618348598) (lf 385035) (lf 385035)) (node (lf 11879686289) (lf 116555346772008) (lf 11879686289) (lf 11879686289)) (node (lf 51132995625029) (lf 7674728314962298044424) (lf 51132995625029) (lf 51132995625029)) (node (lf 3326217) (lf 7674701309857208188966) (lf 3326217) (lf 3326217))) (node (node (lf 30238650343447) (lf 1117009264881107028) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362592303) (lf 1026920777310011446) (lf 4362592303) (lf 4362592303)) (node (lf 1810645) (lf 855785093665898508) (lf 1810645) (lf 1810645)) (node (lf 3359035) (lf 972891875701358672) (lf 3359035) (lf 3359035))) (node (node (lf 88521290514576) (lf 126450682822680) (lf 88521290514576) (lf 88521290514576)) (node (lf 56629748359235) (lf 126450951569472) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500755045) (lf 828753600967917590) (lf 66527500755045) (lf 66527500755045)) (lf 3359079))) (node (node (node (lf 1368199) (lf 954848892238331932) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 1116978477548781596) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 882793497022201864) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130791) (lf 972886381901316166) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695903) (lf 116553870163979) (lf 1695903) (lf 1695903)) (node (lf 101167016476820) (lf 9150404810258172526636) (lf 101167016476820) (lf 101167016476820)) (node (lf 990910679573102740) (lf 5682263784414951669772) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3211543) (lf 8781587021274110623786) (lf 3211543) (lf 3211543))) (node (node (lf 1261056275853246472) (lf 900805692213133336) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1597507) (lf 1026920777712959542) (lf 1597507) (lf 1597507)) (node (lf 193520355475536) (lf 792721505279934484) (lf 193520355475536) (lf 193520355475536)) (lf 3195205)) (node (node (lf 15235080355) (lf 116555346771992) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964805) (lf 1117002666804592712) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076801099) (lf 972859989864153110) (lf 61030076801099) (lf 61030076801099)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 30239321546787) (lf 774704902110019612) (lf 30239321546787) (lf 30239321546787)) (node (lf 99135754527527676485861384) (lf 666609718516678668) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449960551) (lf 7674701303260138422298) (lf 7449960551) (lf 7449960551))) (node (node (lf 221195) (lf 9328656424) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 4295442472) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 747672311913824264) (lf 7449731143) (lf 7449731143)) (node (lf 761917) (lf 7969786163542802956324) (lf 761917) (lf 761917))) (node (node (lf 1204243) (lf 126453166161984) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 900814490588217388) (lf 135802505322647) (lf 135802505322647)) (node (lf 48933972287513) (lf 7453160222693544607756) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195173) (lf 108864000032838) (lf 3195173) (lf 3195173))) (node (node (lf 121506572230797) (lf 94562295316504) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042021381) (lf 112157300195386) (lf 55531042021381) (lf 55531042021381)) (node (lf 125909316706469) (lf 891813891221798932) (lf 125909316706469) (lf 125909316706469)) (lf 3457357))) (node (node (node (lf 872488965) (lf 100064618266648) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 918820090991296540) (lf 26940786663461) (lf 26940786663461)) (node (lf 972891882211803272) (lf 7010393326728413020168) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 140753462198448) (lf 972868789715271718) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 95118293049477) (lf 94562295316491) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 954873077803057192) (lf 16040452267) (lf 16040452267)) (node (lf 12396576851988690042896) (lf 909828288926007304) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3260675) (lf 792724800862027814) (lf 3260675) (lf 3260675))) (node (node (lf 10182728842672787832836) (lf 954875276826345479) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4362575931) (lf 1116987273641803820) (lf 4362575931) (lf 4362575931)) (node (lf 14899970250) (lf 738667311682322444) (lf 14899970250) (lf 14899970250)) (node (lf 3440941) (lf 7969885260326791331908) (lf 3440941) (lf 3440941))) (node (node (lf 6375858207) (lf 4295442456) (lf 6375858207) (lf 6375858207)) (node (lf 125907571875973) (lf 954875276826345536) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526567) (lf 972858890352525332) (lf 131407143526567) (lf 131407143526567)) (lf 3408225))) (node (node (node (lf 13221601413) (lf 9329000472) (lf 13221601413) (lf 13221601413)) (node (lf 58827831861283) (lf 7822338307344378200092) (lf 58827831861283) (lf 58827831861283)) (node (lf 100344827939109294114947140) (lf 828744803935240200) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859763) (lf 12349341800) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 900819990360948790) (lf 1187979) (lf 1187979)) (node (lf 3691405347) (lf 1117018059967332392) (lf 3691405347) (lf 3691405347)) (node (lf 102762974726248130400632900) (lf 7969885227341442498568) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3326221) (lf 972868785957175334) (lf 3326221) (lf 3326221))) (node (node (lf 10256632915856673923078) (lf 1035953267949748324) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 96111964126363120197550110) (lf 8412616117599299239990) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832803997) (lf 7453340366678639755276) (lf 14832803997) (lf 14832803997)) (lf 3522875)) (node (node (lf 10805805200) (lf 954873077803057176) (lf 10805805200) (lf 10805805200)) (node (lf 12027736546106405347334) (lf 8486421118188385828936) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500754985) (lf 7969786155846221561878) (lf 66527500754985) (lf 66527500754985)) (lf 3539303))) (node (node (node (lf 40134926016521) (lf 1035913685262712860) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538124849165) (lf 900814488306286632) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886822541) (lf 999887087334047752) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781943) (lf 972891879459455056) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140957193) (lf 126450682773515) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 954857684640153644) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577667271) (lf 6272559594774731063308) (lf 16577667271) (lf 16577667271)) (node (lf 3326231) (lf 101166881767472) (lf 3326231) (lf 3326231))) (node (node (lf 10404224882845061103626) (lf 1035913683047514136) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 5033746499) (lf 1116992771199942710) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 891800697082265620) (lf 6913040483) (lf 6913040483)) (lf 3211591)) (node (node (lf 1351717) (lf 1117018059967332376) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 9150539935839179931724) (lf 57729796874311) (lf 57729796874311)) (node (lf 13355929156955920744490) (lf 882793498230161434) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3375481)))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 8412490002516081475612) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119311039013063) (lf 12349341813) (lf 119311039013063) (lf 119311039013063)) (node (lf 13503516619794991923246) (lf 101166076919844) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1269899) (lf 116557561364520) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 125351036928040) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 7305676339897124077576) (lf 14966989007) (lf 14966989007)) (node (lf 1941725) (lf 7674701308757696561188) (lf 1941725) (lf 1941725))) (node (node (lf 5570224147) (lf 136347495432199) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651925142) (lf 8486421102795223040044) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901657) (lf 7010456379322219577356) (lf 8120901657) (lf 8120901657)) (node (lf 3260711) (lf 972891881070067792) (lf 3260711) (lf 3260711))) (node (node (lf 121506572181645) (lf 1026915279751708696) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681115943860034904068) (lf 1117009263874179130) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1062975421309026468) (lf 7305793440084505690132) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3244369))) (node (node (node (lf 1409392645) (lf 9060220952) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128487) (lf 1116978477548388380) (lf 57727649128487) (lf 57727649128487)) (node (lf 12175328513094792527882) (lf 630578721601978376) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 140753327751344) (lf 855777398426681386) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 6346382602072256233604) (lf 918828891043889196) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959783715651750) (lf 1117002666804314152) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432137) (lf 7231979435594699227144) (lf 14027432137) (lf 14027432137)) (node (lf 3514795) (lf 909828290939273254) (lf 3514795) (lf 3514795))) (node (node (lf 117108525670547) (lf 112159515033676) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575901) (lf 954863182198292534) (lf 4362575901) (lf 4362575901)) (node (lf 14899822746) (lf 6494019602851450667020) (lf 14899822746) (lf 14899822746)) (node (lf 3211569) (lf 936856481612562500) (lf 3211569) (lf 3211569))) (node (node (lf 14966595743) (lf 125351036928024) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182341) (lf 1117004865827602496) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143297191) (lf 747685509140365334) (lf 131407143297191) (lf 131407143297191)) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 85771235426332) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884532267569981440010) (lf 9150503880653881835548) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344827939109294114897932) (lf 7010456377123196321800) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 958549) (lf 936853186835775550) (lf 958549) (lf 958549))) (node (node (lf 1695889) (lf 1116992772206690358) (lf 1695889) (lf 1695889)) (node (lf 1466515) (lf 819749694074175532) (lf 1466515) (lf 1466515)) (node (lf 121510599237829) (lf 8191291192222633558024) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260687) (lf 7453277332776530870314) (lf 3260687) (lf 3260687))) (node (node (lf 12282224791) (lf 1117019159478976523) (lf 12282224791) (lf 12282224791)) (node (lf 12819218590) (lf 7822338321638029361206) (lf 12819218590) (lf 12819218590)) (node (lf 778271) (lf 7969903243938975268876) (lf 778271) (lf 778271)) (lf 3375425)) (node (node (lf 2886000675) (lf 1117002666804314136) (lf 2886000675) (lf 2886000675)) (node (lf 13893181639) (lf 8486457146985404858440) (lf 13893181639) (lf 13893181639)) (node (lf 57731139051561) (lf 101165136936982) (lf 57731139051561) (lf 57731139051561)) (lf 3391851))) (node (node (node (lf 79791760605864921497911300) (lf 85771235967004) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90673421238059478307602444) (lf 1035922479140667432) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898132620) (lf 6493992579054663139336) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1693419988264583272) (lf 1071975469308297304) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5435957257) (lf 136347495383051) (lf 5435957257) (lf 5435957257)) (node (lf 11437512780695877238806) (lf 1116987273641410604) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14966907031) (lf 7231790286609372577804) (lf 14966907031) (lf 14966907031)) (node (lf 3162395) (lf 972874283515314224) (lf 3162395) (lf 3162395))) (node (node (lf 711654513434574986) (lf 100059182333976) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 13624729795) (lf 125351036977210) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 6272631656766815633428) (lf 15369789635) (lf 15369789635)) (lf 3342663)) (node (node (lf 10773096719422698307588) (lf 819740897712603164) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57729259986953) (lf 1035940071595622476) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742797) (lf 6272640667264605274138) (lf 7315742797) (lf 7315742797)) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p34637 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x196c1ae5041a0820352806c29f201943563bb8789900e1e22869c0a1055603ca868c06301aa1b6440286c500fe001480950cf859e03ca866c111039d432e06f81d4a08703548218152a1930c541b150c7820e431603782ad01e543060d780972181430e17b8720a183047485fc2f720c542f601b80b08dbb1b7406a479d900a1e7425b46dd8dba1b2403f46e38dc6035285dc4e30a5942e606d80ed05a142de2f8843ea16b1b243cf46b580c61ad2859c6d901a9404e8098220a163051c27647f3901a1fcc32850af86962a12856c063047200ec03d50ab8d921d02824c46f098d407e031803d081601f2390c06320921ecc390821f001e001480f504980c61b3437a9048a083410411250a986aa238a853c6f10e0540a600a80d520521ac2397c7b30e5d40b6050902ca14b0ac4312509f83ca427a3b8c7f50ee11dfe3ae877ea07b40f406a46db8db60352851c2b10c6942160509084a143422c1b6509f81420a04133503b83c640ea84ec6c90da909661968258a00b01bc802472781320962126c24d0e4e1ffa83dc65b20f5426e19e82c506d9426615682d0a12f0cdc84ac34b06c9424e40d8751901a1d42396c7e90e594246035804d1ecd41e60359078a11f1e843ae86d6a11b041c14382d0a0ab0274083828720a9422e3fd8762a11304440ea508783ee0bc2842c1eb056609a2841c2ad0459420633f907f8d321fe4406880a8e4f1fbc3935005855a401283ecfbb0ad941ee331867e9feb1bc4395474fa0e21d3c40c8ff48ff71ff43fd46e18dc203523d3c80d0f4d41e60869046a0ef2e0c1aa834b16a53f961b28fe50e9d41d60e18362a0e7173c7b7507185aa0d541985009820a4022837c21305e11b9e37388070d8d41b625080f2a0d7070c1af471982061c6280ac06d038e4052834c2bd06bd419e08581cca0cb077c2d582268e3b1fd438e46c98fea1b2282ec067047a4172811c1bd204603740ea40878206021a831c06501aa410c0ac506190321d3a82fc11303a91cfe0de81d48da71b4c39f82c8a0bb00e403d505b900e1b4a39ec73d0591416640b86a89ee3196c7f788178d323dc440b50579ec21f0a82ac055017d1ca64038728a083410438e504d80ce413281ec6d9100a1b4238cc09d009602fa35cc04b009a069a357c7190e421abc35c86c50efa40f23bcc6dd01a91ad606a86d90dba1abc35a86c50ef240f681e807ea0a703541e986dd20a31fd43bc504f8e421ecc3be504d83be0882825c37707b1412603d800302a11cfe403873ea08f01340435045893603ca81fd03f01a91bc63fa86f0a0871bc4820c7f50db940fe36f8fa102a11d0e35c8742a07b001c1e95009813a066480446ed900a1bb2805c07b01aa402c362503b857201bc183822ca0731fa4382503788320f1281ac2b506bd406e80d8718a06706b40a8503185720c82817c8050e311c0640387009fff036c7ff502d83ca09a23bac8050ee940ae06a87012053201c36d5027837a4096157835ea04706f41af502182460582379c6f30fd21c7a80fc15100f64076376901b900a1b1280cc8070dcd405e35c87208fbf20343ef501586120582809c72101aa1ae4370501186120d6a807c429011940360ef821e8e7b035439e900b900a1b62804c053017d401e06d80dd06c540160f1822c811b01ac0465003864e1a2a800c06f0572078c1174fff81ba0d7a7bdc0511ef53d9e085808686bb198c7b3435b86ba03b41ad4ffd81de0d7a7fdc3ad0e9b155427346c18d821d32346c5270d193fe60f681ef0cb13fde2a3856c9feb1d7c1b34ff38166120a7f8c6650baa19f2361c7f70d86205c7f7c6630d513f1e7e3874e8d7b1fec35e876306c93fb616d82ec9fa71a642b78fd310153fae33986ad064e1a3235fc7bd0d7e1d9c1b34fe98d5a1a227f3cf9900693f96361875e9fc71d7c36188171fb93f860f2805504253f7e2938fd89fbb19ac3544fdb8aae3f660a384e89faf1d7c3a2c8190e893f563d38fd3901a1eda7e8c4af0c691a0632d86809f9f182c7e6c5510d413f2e2ac860b0d411ea63fe87a89f9305bc37dc6bf0df53f1e40c87f69f8b04441684fc38cb23f0601780310b0d098615a82609f7f0acc1314fbd8ad63eee3fd87fd0f713ee62cc869f09cd3ede335834d05f53ed600d803107853ece27f812e9f6301ac08680869f5f2b045fb85dd17e13eb67d68cdd07ee335a7d6cfa719c20fec66a4fab85921c64402873c9f53037c07781ce9f4f10341fa8cd89f4b01c433a83e8811301ac08580889f471dec7d0c7e90de53e7e07280eb00693e7632e85951f371a643e387fd101d3e660f381e90cb13e5e33a850500e2128c1f44f9580d6044c21580889f2712b40794f918ca6141a7c7c10b1f1b06ec0e74f8b82163e2603580869f0f042c03584290111075e091814a83a3075c06d81d09f0b03b40e94f8380d604340454f81837e073a7bfc49d00e210641bc83e89efb01ac24e842107d13dee035810f084e02227bcc69906ca202c40687609eef084410480349eeb199c28f86809ee715643504f71903220227b7c65b0cfe163c7b6c7f90f8b20343e24f6b8d321ce43f788109ed316fc7ab4f678cfe3d963538f638fee3d8640c88169ebf196c2f0851b0d053d7632d86670d013d6e16a83451eb30cdc1974f5783d60acc11a4f55843a093233ec65b0cf9) (ReplayFast.packedGroup 6 0xb3486751aba1160d9a8d4c50d0d01469e0a382f0a32717ec8c951a58aa6468e43c91a1867e245283fd07f0cf9467e0f28262a33b026c04c91908fcf17ec04d809501321a5c2a2893d0c26183c461895b12aa15e42fb87e70e7609f48cdc1fd114946663fd87e0a32f025c04a833f031546563fd8680a327026c04c860912aa256c8c8c5790bed41d615a9074a31f019c3be9051202e1de40058220a31b027408280f2a317154429e518980ae03028c3c11303a5461682d8776a3070f4c8c0c79d00fd43760df811321b945fe03287f51f4605628bec03d01fa0924205807ea2f700f41f983d30f3a01f28bcc04b018145de2b08536a2eb0704094817ea2e7184c24051718b4a187a8b7c1c102c145b60d982f702a145ae09281b9032205fa8b4c21305ba0bb28b3c0fb0086114c05851658c521a828b1c1110dbd4586215808ea2bf00ec03f45bb8b6a16ec32c515d8b0e19628adc09d034d456607681d4a2af0e0432c51558efe0f4280dd01b0441454e81e83c2a25b06748965109893a0fa2144c2892211454680d821ea09f413c111514f85b60baa8a6c4230115452e15782d0a29300dc2028453228f01f48a2d09d015d450e0e48160a2833f5c1b2513f80363e2289ec0191f1144ee15882d0a273123436c50eb80da43aa89bc6330c621a8289ac0f1098d44ce19681af02e544c6168912f8c1a0a42896c6330d41437e15781cb21bd3e4e0e58f92a257052c09382eaa25314947fd512786e20f42881c1c700da440a892d03d078d448e2a48698862f0c5c1888658a2430a642d3861e9f270af47c9504fa09e0f5a09bc11b026d447e22980aea23b1d841b2511b85ca196235bc1531f421ada88cc46f222f1274263511586f20f0a889c033078944467cc82129f570a642d38fab0441443e11087230efe0f52886c4d50271442e0278f88902b2054395510988e6030a87ec7690d31438615e84ab01e543060de81cca17b12fc31f50b78842439a859cf9b0b25419617a8358a097042423780c2a08f1a64820c76906cd40f61be8658a02706c43c34fa7857a0d82348c6ad0d213e5e0268f888647060c19148198226131a40ac71d20191c160cc90fc8647046c382431b863619541914225844a204e82783d29023025481e480f80ce404a406c06720811abe03486ae90133e5c283470585421c1212cc09904b1201e04d90b6900b0a9486047fd80d241923fac49120951fbe03890e08fdb025485e47eb881e3e9a03fc06300fd01ee031807a8103018c040407d80c601f2041c0630105164632e85908b2719742c94173812e05ca10fc067043d02c604a80b084b7026412d4175812e05d20bbc09702ed0f5603483d487a701a41e940ad812a02b221ec09b08790f4603483d087b301a41ec43d780d20f5a111c0670445089e03382268443019c110422580ce08920acc06502b1054e032815282ab01940aa415780ca055a0a8c06502a110ee04d843a815f025405744dd8cbe137226dc65f09b5136632f84d884bf026412f443f813610fa33fc65b0cfd1a0e32d868289af197c26b425d813209722cac65d0b29163632e858c8b1f19742c747e380da411a3e9c7fd0fa51e063fe87808e931ff43a447258ffa1c9237cc7fd0df11f1e3fe87c68f7f20344044793901a1e4a39ac80d0e691c2e406870a8d671fd435946e98fea1ba23c3c80521651dae40287868ed31dac3b447578ed61d5a39dc76b0e751c4e3b587128dfb1dac37e47bd8f7e1ef23d5c7bf0f551e663df87988f0b1efc3c247118f7e1c423eec7ef0fc51f563f787d48f2f1fbc3cb47838fde1e0a3e4c7ef0f91194640c86508f9f20643ee475d90321f3a265c75d09951fa63ae87ec8fb71d743ed47a18eba1e823b9c75d0ee51ece3d987ea8fb31ecc3ec47b18fd21ec2358c8070d611dbe403876e8e2f201c38b4699902a1a62405c8130d31202640586988fe3202434c47a390221a6235dc80f0d3119463f8865089971e8c26540158d76005235bc6b700291ace35980148d631ac400a5107865a06bc1508356a01b019c8065033823a0194819508380de420a7efc5571fbd1a36338868c9f7f02847df426181420982063c09d018d030e04e80c29ed301bc7b4422d80de08b2223c0a3088d08d60378234846301bc118422f80de08ba119c06f046509a6050826884c70284131426581420992133c0a104cd0fa603883e882c301b40b0408f80d6023a060c09d018102fe04e80be818b0274062408b80d6022a0bfc09f02fd44163378fe89f07013c7c14f8780a23e1a7abc06f1ead440e15e906c9ecf01b47b351018376408603690208e731fbc39c505d81fa417287fc10503a943f608281cea1f701b40dd8160a1f3184c14650f78a5243d633886888e0b02640d7832d0e0a05ca86cc06d037643627b3c04b1ecd402613590088e5b06640e8470584be1cb4382475b8f661d6a3c7c75d0f1d1bfe40286fea1e7025407c8275008202b2878c031079143be04f81c521bd43b603781bb06160582875c1bb01e543a61f18508a1cf01ac027808a8dbf06ec0ea40d58dbe0352043c04b00d6021a872c04f1f15438e0278fb0a15f42bc54350e1822a127407950df822a437624f80f2a07b40f405850db944e0d3451950d982c2006c7b3409180a202423cec7750d891b6606a879d0db142de1bb90b6a1af)) (q (ReplayFast.packedGroup 6 0xa940db877883ff08e40ed81fea3f319a435351f7822247be0de80f2a3db04448f5c1bf01e5479e7b6867ea3a30cf41b351cb87b600d28d2c06d2349470e2bc8592927301748924927a386249c1c88938a3870e4c1c6892ea38311342258cfea35f341c0b38ceca3531e3c00a51a580e214128c0c113020a3412180c48907f246041eb42f985f2192418051a3806e468622680aea33b16fc11a519b835a04740b951938a4e0f0a85ad0b5096d443684e80aca0871ef44054f3b81fe121c4af4eeb808e4432751c0a1056a03ca373c40909aa1b9c03e4d5f8232047467746e78dce04e26aec4730c1a030a4afc0652085256e02e803492ab077413987269297160c49ec6770cb124ce24b85a507a511662518458922b0ad41ac48c38a8615ac3db87b90f4e1fec26e84d907e2191c33e48a5820e030a43cc3551eba3d8c35448538ab202f40d447e79ec21a923f2c21d1d711e5651c833f16f91d763ae87c28e1b1ef4410445b8d5a1a2a1e5c12502fd06363ca8879234206341e587e4831b468c0c683cb922a1c44386418d922a1f9c4a5865f031a468c405418d8fce252c22d895f031a1ab41e5845b21ee257a386c79523da21e20c6c695122a1e5443c8097012a1c34452818c8e1b1c4c3e0870d0f521be428689150f2a21e422d895f0ae614a44298933026a1374202816e8fcf116c4af852712b61f9c2aa91eb12791f9e46187e712a9256e48a91a31016026c04c8643238524563ca854710f1230e1e583b309cd1f9e2fe895a8f2b154c22d895f0f2a1f9c8fa47958aa6116c4af86ad0d4217ec30686092326230c4aa87dd23de19743d14791866e46a21e5c45b12be1ab41e5445986fe0fa21e5c933079646942a7894a87970f2c22e88c2879711641e584e712950f2e8f783cb026224cc8e0879107221a84304895488bb1834350445988b21e544a583cb09ca1174461861323ed1e6e3e387e08f2b116422e88c30c2647e4499445d8796116422e894b238247bc4998387079604c43c8c65f0a86143c232d1c509b911761dc879112aa1974302814710f224542a391d1232d11661e5893d08b211742a691ca88bb0e1c04a809b127a0f2c22c91eb08ba1e6c38984648f230d048e54465922a465c8e54459927a0f2c1c381311266026c04a894b0a92479c3ca87a9235e13721e5c82908b211948fd86090c260f061e0801f079511de30491f488cb24cc414894b234a11941c889550c1247da232c9331052252c22c850f234a116c4af809501323574775828523e9116649988291296143c2a191a508b6257c04d8095118647f44aa83910c0a119479d8d5d23ea026c04a846b127a256c25984590f224672232d1fd126620a44a5850f0136025475191fb00ba0f2c23284771abd3a8e8fe8955126620a44a588c30a1e466c04d80951a6a3a8c02b8467079547f630491fb926620a44a591f9a34a47de22d895f23eb1ab435051f380ae119c8f8c37b0785479632b859ea38b1eac40551af8a2e214a8d2c54101360254287855310f2154449e84b3071a11643ca87a909ba229609a88529053153c274445b90521fe483d845b114a255247bc5fd233920a641486950ea2025c04c91af122920a63a887c508b625544148097013246948e286970a8a150c49e894b09da0e1c1d688f712660cd42ed864d0b19471632d91a30f7d469632d8541234a1efa8dfc7a70f8a163432584d6a363182435051af91ee46a61a58332a347245419b88f68f270834178445ba3521fe43ef8793105247944a591bf234624f48f583870a86182404d809508b616642ba91c4a34746fc1c391a90ff220a43c991e51296150c304851110021ef42a891b123de230c8d180bd235d47be19c88f6a36346a43fc88290f2647944a585430cb61efc8d888c3238318044ad51b1a3521fe404b88290f2647944a585510a86182440087bd0f4e1d44385809923de21e405e91c1236147be2a191ed812e02540c551bf813646a43fc809710521e4c8f2894b0a8614443ef87a70ea2026426b864b0c9e256c2fb8695237d47ae2ff895aa3d308342cd51e5813602548f2854f09da0e1c1d983b9126624f48f3c4b308b147962a08545127a478e1dc84eca35346a449986630a361a028f0c2bb0c49477e33c850aa3bb19e418f51a98cc646a441486630d0214444a591db876613aa8ecc7a30fba17da8eac7cf0e6522962ee88a4905320a48ea8543129547560a391d510f1475e1dc859ea3ab151c41451d38ab614e28e8c7111015473e2bf85988f231f3c3c851bb8f6e15aa414c8290cc6214c28f85731f761a02414c8290a3e214a7dcc3b31f7120a633188290cfa1fe48dd894b0e1604c404b8095030e472e0a38878905346ec4a580952396156c414854f0a7214dc27191cf22d634ba8e7c12500b6065423380c101b605fa414c4af1052024c2a784e70a7214dc0928525126612cc2ed893d12aa182c24184430b32014c8e6c5810069472e331907da0fa1a028e4c54f09cd471e3d484d8a37704c447b85110cc646ec04b809b01321d443d387df09b2192c32783350d2a470a8e2c09b013211448e1c5f712b5470632791bf866a23da8dec6630d0146ee3fc8680a3731edc3dc87a7236f1fec26c86470d0146d60a284eca36716042bf8034a32f151c8cb51b18a22135c1c391af890646b62578572a19f) (q (ReplayFast.packedGroup 6 0xf622e5c84907d603ac06c807100de36a46c48dab098e38e420582411b3e11b42e58dad25d318ac35045cb80e236ac0378d890c2a169c45185c78b96194c2e352cf8aaa13a2960cd971b370ffc6cd4f0d9e1a102c1f98f169e1b3c341ff8f109bf30fcc787421b80e201bc75e82411e2d054604a8037015e1b5436886c90de21e1c03d821b02a137a66fc81831a5521269678405081e4ba41f5845b00e2212495f92c121763992424c849259e1044974807100da4be40b18de8a5f34ba4967841100e236aa97bc07100da370c979c1631aed212642492ce90ab1c5c1004849880a104420792e909660fac22d807110b2212434187f90ffe1fdc3e287d51ec22154979884ca3c715548f152f39e963ce41dc852c90ab4bcc42888550c2a4bd633186a4a5e719942bb85b10b2208e4418485580e201bc33a85cd0aea16342fe8854a5e3146c28e8858a5df039c06c92ed83aa31c2975c613017a120a974c3f9259f039c06c81d5259d4b9e01380170c1618241e252e5a1aa10ea971c34b1fdd42c62ab90b0a5c30ddc21d5205835a481296fc54f0d414b766208c2f985e060c62e52d981ce03640ea8e70a577182c2234c77a58a32d222dcc770a1a116c294852725624b64969892b25aa1ed47b092bb1fb94b4e07380d903aa4b4a96dc07100d632d41fb8cbca5af01c403592d6a5b3039c06c81d511aa4b4e96992cea5af313c1fb8c48a5ab150c2b64fd58ada3f5426e5183802600148c152d380e21044968c3f91ce54b3e038806b18f20fdc63852cd8c121662965c03d00fa4b261cd92c78ede1b1a6f2c6051bc94b161fc84051e194b0e362877507a14b0603883f91cdd4ac63398327254d45ee1b8917aa15742ac164445b8ce2116c9524e3780de38da952c07100da14227e7c76f073131de038806d0ce2142222dc52908b631da738c06d1cce01ac6354e679ae2058c6e04927844e1bcc0ac48779ee621da22dc52709e64afc22d86871ce23f3c038806f004e005c1e192c11cf239b47338e35256216a44958931254a249a960c06b18e539c607580d9098e3f3471cc0eb01b2182c2634c778a524afc63b80711c723a0473883ff113131de0358c76a57f039c95ec0d903a94aee1a68902a57319bc22d52b7869a3f7495ac36525671da44114caf846e32ba958ce67081639e2957d2a510994ab6632823f18d14aae12082491c5538e6037806b1c7231dc1208e80a45f154c3504d9380de01ac9174c459b2631141208d82a55301c47264e93847a08e474951e58c2208348f282eaa54f01bc03682db06414a96038806f254715f42e452a19f124a7e00e822ca53b1b2c3bd83f907a2001c03e529b8532203a94cc6af04414a5e2a981a8a52b0dc41f783d0a527076c948c2a704411cc60258730a01f0144807528f890e112c21d83990ee21e2a946cf9f07d14a2e25583e89c8f391c11e8e3aa19703bc86550c985724322944c0df01ba1892943c11b030605d2942c29d01f21de2941cff904591e3621e861f0f661e32940c1ad023a056293fc3830cb149f614f82268c7b016c1e283c909c610d231cc6390d3618f293dc195079549e60d98158a2ef154422091768e63040c045425b84b61cc43f4861ea4ef46ac3415275894e0e0c223494582e20cc2438c945026a21c2939c06f045e00ac07952718ff21f142c6526f8cca19f2936c6790cb149ae026808ca4d314ac7fd5267872249962bc858ca4c706f47515261872246fa268c64b09a2164a3cbc3410f2d1e662be859888af17442bb86030b1a115c3cc87caa3e3166c2cc805d23e11e5e30380ab08bf1e8c3cb845ea4bf19e4281525d85be0504178525b8c2602f41475259874a0edc01a50f1803643c292bc34d23a149566468ebb07e63af2929c6170b5d49467568ebf0be23b22927c21d1d8d406e80d807ea49b196c28d85472329492e2a1865f241949262cd865705d537960fe85949a3319c43454d159bca34642258d149bcb11342278de4a48f19bc345524586ee40a2921c02b04594906821856ca47f038c0708362a41b0b54906523d9ec21a9a906c355241948ee2ac847e927f181c49f52398f7e48de3fc8682918b17fc4625235813a0284910c611244136ee6918df5065a36ea912c09d013e155c0a381a6a1d319d4874513d81ae44f21aec65b06aa0d726ddc09f1b7637d28cad1950d753526139826d1a9134ce699826f1d2935b62bc858e9a4702849128d23030635b2691c09d0142348a8dbc543236d48ce35d87fb237946de32d851110161aec3d591b6927f180449f52318146027c2a7853ca45f35ac62082411af937c617481a09b7737c417b8dbaa45b1d240a682fc9be3027c6f8522b8c1a0a3a914c7dd0ea5489e3d187c90b194896050809f1be5488e3ee85f4a4430834148521f902e1a9a906c339241937d604e809f1a4f37d46b981831a4d48763d588011eb9486e051809f0a79486601b807d213a1fb28e3c02901c205828e2d1c70d75135e8e284d6a0ff196c83f4d2f830634ba90bc2b303d608ba90ac2ad2411484e02b80c2a4232b2c560838f156d483e30086170f7e206c8fc520d8c02094c3f89061065d07c60f881f30cb1482e04c82970dc148260f1822e887f123c1bb83d921aa10fa903c5ab07ad481608e895ea407111c900c5510a7147fe04d84910f0d47f61248ec6a3f7) (ReplayFast.packedGroup 6 0x40526d3c60d05a1366e091830502c1365e0f182349a570ab41174cdb80ae02fa4a9c40108a6010c2448371252a1ddc3b78513073121de301858c909319942bb92710cfd20ee2d59290804b01b403580251a5620ec95f8c5090770ffc03692bf1b9115c62ac81a889bf0b6c1784025a57e137c69583ff07e6009473544df9a5600946cb421b8326030203bc1530dde406409d4025a5a60fac03b80251a56086c07580d900de01ac2b881631076212429384df257e319463985a912ba254c1dc84c689bf058c1f5807100de171c43b92e709bd21de03592bf0c5631ca26fc16307d6212426f86a09093009c00b83c707864bf46cd88490afa1fd2424c06f00d620ec42485a9257e3192424c949026a21da41dc06b19b515c601280770ae21a14038806d08b6156c2854571a5a601dc286821b023201c403688490ff220043a887bd0ae215cc2ad81b525ee1a5c2a3850b0dde19e4380883702ea41c441d4d898d4a3d8c34046bd83b64bfa0a8c6bd0d0502c6821857280ef4c4403b80b10436058c22d885880ef0fac07580d91b12131c2248d2b01620ff410d816307fe0fe408c813100de018434188010f7a4c3476b92ef00ee3d346b1848f01ee15c42b981b50a8e05426c4d2f11a5502c610d80b102ca01c403685050ab6116c28d8858996f1ef43b340b180d64afc63a4025804a086c09892d8804b01ac01280b125b632e2058cd2b00d602c401292f8816301ac012806f191a34ac058844908c211b465b9137197a362465285a9047e228a6aac11902a502c61f580eb01b2131a03bc0eb01b24122012c02500ee20c2012cd2b07fe0fe47908d2b07fe009410d806f1d8e417477b83eb1cae03ac06c84c71b4e44da012cd2b07fe0fe410d803907d603ac07480d900e201bc0368061004a1b1c82d8f0d1d8e377c7908119098e1124230846f1e3a35541bb80b11fe209ac1318ee8a5ef06d40a952ef804e005c722c4611bd320a41e14d2ba57e34aa6d3c0e701b215640e94d2b9b4e086c03892ef1c8a34ac6f48e7300e20fac07580d90822131c7364de980e24bec7394d2b80e200e469580f71bd24bdc36a80ad04d64c0e07480d905a14bde0388d2b01ee01bc719813125ee00e49814de980e2039c011818102fe37a2981c6c900f6090473952ef8436369c038813100de38cc11e92eea5f710442058e6d08de3992977d2f710614b962a8847ea5af0d2c9824ff18132077c35845cb807e060c09c421b8436172c6cb8da780d601c49774d9780d6365c95f8c6e9b2f01ac1f88cdba57e31e2625c55509d91fd6038806f0cea17223c6c3f71fe1172e3fa840b0b961e32624c6750a15230e13a80b08feb01c410d85cb118517be30487988b970ffc1f985ef04374c4c1f580eb01b2009c00b8c4904360f0c27185cb07f20ffc2638db48b9701ac1f58027002e0f0c27180eb01b24b5c2638c4c8437086c98985cb0ab60fac01380170fea138c66d83c705d23c5c2cd47f59b2e172c62487f507fe4afc6be47f580d6112424a806f00c23134621846118960ddc3fa8c4e9b2f312403583f907ee313a624c07100d6369c6cb8c491b51365e10d931307d6009c00b84e31b2e0f0a960c2531eb53c5e038806d0ca6142a6d3c3eb04364c4c07580d9098e365c03892bf1aed366e343852c9b2f42ec3438da684370fac038806f00d6365c97d92e71b3632d410d86a10d5a18ac78b88ab0b8e4c0a6cdd2fb07d64b042e58d9b00d6009c00b83c308c232dc2248cbd06ee01ac0378c8d092a01843fac5a925ca1fd26cdc3eb004e005c96083c32626366c6d386ad0a594b06035931300e2138c9608c46a5f701ac97d9319262e32e298cd2fb07f24b6a97dc06b00e232d478984111e2d365e1f5931300e21a7426f931b26324bec6cb531b80d6137c34e92fb188d4c661f58027002e4c4c26f83c308da0fe498bc3ff1e414c5632a850a800703f411e82990f0e257c362800300f54c4e2e593118ab64692987c3fb080e332a78fc3f91e3d4c2e2078f12a5e301c403593091f5a4c2c1fa8ce09e6f4bc479b84131e714bc620492f0a61b0fcc1ff83fd1e854c261fe9308a61701c40358fad19cd4c261fc83ff1e9d4c1e0ef880ea09b0a7c82653058d8641ea97dc027002e4bea981c5d511454c0666c83ef19a54bfe11b929a9b4f138c6d38cdb89c64bf261eccdb089e30f297ec027002e0f1c30783c2a5f70f1c1e1860f1b4d4be665e83f119651f9e33e87e70fed4bc62058f4a9e8f3d1c20784111e953d1e7a384131e9136ae3d384dc989331242088daaa55f1dec8288fa10ef200240a94ff187e2333a71cc5790bfa163a424c8590d023fc4341866110a2176c95745cb8b96212422d92f10ae21ee43fd86f902de20c47af88589b7315f42cd49538baa176c4a94db18ca61422657ccaf192d36b61af83249b4f008c00b8f730295367e2bb858c8bd319d495245cb8b960fac07380d900e217a43c684130816367c0ea8e6e9b3f116c03890bb11874afc732478d80e24afc73945e987e60ffc2f485efa57e39aa2f4c3fd07fe172c1f5845b01ce036485d81d51cf9172e42483eb08b603ac06c806f0b960fcc1ff83fd1b6a36346d384c71c72118423684491b62123c1bb8d8925d236e415385ab0f1a25742f485ef11861a0c4a487f907721f142c689529b130ddc24785a325ca)))) (q (q (ReplayFast.packedGroup 6 0x1a3a6ebc1631bad50fe30591f4a87b15e42fa47c19f36499237ec6fd0f814d5608581a8a4471e8c2bc92228b5f08742d744b989724d529c7c52722094e369c786ba8f0b1f2c3c2841697f74e345fd53678cba4d9aa1dc2bb25053d967b28680a8731eac40091bca86f14745f1543581de131a9f5c65f0a264faa91ed23d0f4950ce19e93a5a74a1a62a18d0190eed50be1938feca85b050c10882f0a7ff12cc9ff542ba2ae1722a14c2c5256d509e2528446a84315f4a105425857608b2a11c3e3086916762be859ca8430f8c9b6541f8c1236e2a0ec6090b413ef67de8680a837506c30385ff1651506e5fa8601163550660d181a7020a030aa0bc57d127950562ad93baa82350442ea85d7156d504e2899408a8232f7c2f08acca81f199c3328b66a81b0b141b2540b8a362eb2a04c9df0a1e27c2a03c44108f121160128844a67b150c99e51958cb64652a02c0d90069456e04f915a9e77026c79d540383aa069287fc1a321fe069aa00c37b088d4ffe28e80b0a7fb4ff42ff860116454ff659b860718054ad695a86a6a693183c9a453fb8f7e1d841b653f9870616629fbc84916654fd630a8636a7e7151c0c453f18c0a2122511ca690c0a288a72cce491cb21a8c72a53ef8d5a188c2e382ad0c6d4fb633b85850cb14fa62aa93e8a7d70cf405853e981720eec24153e7896615aa9f2c5db154d4f8e27393e1870e479a9efcf6d0cf92a2e2ee8a8aa7bb0dec9edc05b07894f662a38a4aa7af196c91953d58cea19629e9c5fd0c02287a9d9c5fd27654f462a3854514bd4f3e1a6935b0aca3f8e7f18366a79b15142a38a58a79715142a38a42a793153c9e3c05d00b213b29e2c34d1ef14f0e1628f78a72b18249ca51e78bfa479c932526f8bfa4e4c2e7926ea78318143df4ff38ab23fca9dfc6030726135a9dec05d078d4eee30b86690d494ee61c991bea76f07f47b753b5897e470a9d9c601160d4a8608692a0a7631f643be5379a6f21f2a9d7c6390b8e161484153ad8a921e8a9d5c2d10c714ea62bb90738cca41ca926c601249947362d0859b077a47329cbc615272d428e851863ea14b429431f53a78cee0c829d2c76921354e8e3388fe8a74304447c282d089af197c26b539f820e18e29cec0a5031d1eb63d686fd02dd4e6e33a83e30a05499e2ed9266a73312fc31a536f8cca4dba063c055018d4e5e1608638a72b1ab431a4fad9b72171c31c8fad20094e362fe938ca72715ec30b85f2a7230454168538f8f8e4b4a5fdcbfb0c0a180c5904bfb965e181c5fd538d8c0217fc58e538b9ed609f252bc5430a8e151452b538980aa03029c3c34d06cd4e16160828ca707007c06053818bfe17f45fe537f821203029becf6d0d054dee2ff85fd14b14de63d584dca6ef46fc91b53758706161a9b9c49b088d4dc60528292a6df173c33f536d8cea170a9b5c37f0946111a9b4c42d00a210d29b3c5790bfa4d967cd858ea6c717842ea8ad2a6c3146c28f89d8a6bf15b47dd867ca36b15541dd91b4a6bb0d1499a4935804a24d2481c02512054d6e1a69334a6b332dc1b65357875e470a9aac4c101e54d4e8508680a32317f48c85351895e470a9a7c66b069a1a9a9a6c38306f616629a5c1f303ca166a998d33110394d261d78798a68f1fe433f4f478afa3d1a9a2c2370b5d4d0e33885290a053d1e33785c28fd73d1c3f5534182ba477a99fc1010db14cf628884dca6773eec2b946c38d861a022fcc57b0c2e17e299cc34b17494cde1d88482a66b46ac7ae5333897e0ebc21853318ff641ea997c1b901e54cb63df87f920f549be8cc926ea657143c2888be8a653198c7b75327a05a0a4a992c7f90cf94c8e012886a92570094495531d8cba4c72990c41f0b8d4c7e0dc81d2a63b17f42bc91d88f2f15343cb52ab8a3e49da43cc66b10f104ee023813a9093173c424529d81fe4a72947c10b011d391e1b9928e9a934aac7234d339a9234ca942c0952509493e2eb924e88af0e3c22b530d82020b2a8fdc06723f50c0607f8300a2ff06d48bf5171892e45c27d5c23f1f554b4e2fe92d28b97046c2e548c38082230a7f8c0671fe14a8615692a08f1b0ffc3c64f37a61a3cda975c1b102ed499e2fe92669abb04246ae41ff807607fa903c497240d447e07d911ea3ef0abc8fb50bd8c1642f28a4c0fb229109661508258900f123c40347fd85461ff2824c4872091470e2ac92eaa19317f48e141c7838e43228cec2bb23394c661a68fdca62f072c7d3516f825245ba8c3c1bf230d0a2608482888fdb03dc3f64f758cb63dd2462c60711890a162358285262e4c64061531b888e0dec2765319803a007c13180f1088d4a662d59298a62f037406f82630066111a989c1e304594c4629284e6a6131cd413d52ff855a08ca09dc4d502754bf696783c4a5f7078c11852f981ee02bc84e807ea5e3195c2e452ef81fa4a62973c37107a94b6e08480c4a533460c94c527d83be49f23cac795066e0cec52252d38726470a6fec97312de14544bd4d2f9a5e37f27d6c6770afa170a7a3cf471f591fae7a38ce10fd6339a7a3d3091e8d4a4633c84ff064145e61c983911569410e01b90428207040c8bc5271838a0f2a408c0fb091a2042886c659207a41762c280348fcf198c3f3504986e6112c21d4fbf83d63efa821c0f7221a01ea80ac0490806162c1cd4f0d8252) (ReplayFast.packedGroup 6 0x54fe174830f296d3c1e29683291e0d50d606d9434a9ef53dc9448636aa7b3ffc8a5513ba51244eaa9dc05d0b3154e6304859aaa6f037c168511f8086447aa97c1e504cd54861bd8034971314445c4540d8a2226f2075c2b504d102ce07590b101655016a4594eb1206473e19e940c96eb1aa47ee8b74971b0ae411740b3a39e54840758609016614342d0855301d617bc04e860900aa08245c6917707d216643298db10a064a940e48f77027a05f487f4b8d813a545ca0280c28167473ca9080eb0bde18242d08553013a02940fb805504122e347bb94fd027a545c0be952f034602cc0ea4b8d971a240aa9ac2bd0c4954ce25483e8aa632e042ea8b78aa5f05e4a9781a2971b522c01294eb058a2e32a97c1bb025d54b640d88230f7e1da4300940d15b948e632d9238aa570cdc1a58366a39f03ac30491ce9ddf2d4c5a58ae129a62d2412984b31ddd54a619b9070aa4f110c23c55258a5a394aa91c52d24bd5486075951f8c12547610685a099af0fc466b551ba2124a2c31c55178aa605f4a889513a84e14f2a88c553294614e4223817d1f3d05ee0bd8538aa1700946528898aa0f540c53b55058bae2c52a7bc63f29ee18daa36cabf09662b22075c0eb00ae0274a36857d0fea538e33a94d9a9fa1962a36d4d901d6015c04e802700620de433a850928da140c16d9142a12b3ddca7e9094a9b303ac3048db900ae0274296855707720eac27194d924260364a0c94e302fa00d2a71c02f03ce51b2a6ec67729ea1962925c609041a36e28f9d4b129b9425609e82ec81d7538c135809d00ae412c0758597041247cc08382d1018603a41d494fd2a0a00d25c6d513171a46f4a834b8daa261fe440187350ed209fc3008bb3212a2e328f9d4e304d6027402b904b01d6165ca8891f30a5a1cc431c86152512030c1d4928b0fd6542ca5c95152a2e2d745f18bef24962e3aa8bc6632a2e1a9c9a7951986962ceaa8bc81d0ff641eca08c5112821545616d926caa17542ca89c339067a2de2a88d04b0772484ca87c10727574a2431c4e939d262f1a075c6092a02036407480eb0c4a4eaaa86c03900f9542ea85950797de2f8c5da8bed171e150c32f9506aa17504c6c454cf86f253f2857d4ed215d3a4e5aa8b8524962f4a3f3d4cf0fcd32966528c811d263a1a5c4c51b171154265e3834b173d541e1a5920ea9c7015c04e860929b2538c08380c305a20ea407494fd2a02165c7bb9505827a0bb49368328aa07540c2f085d514fd538e30494d9209618fc34e863900ae0274a4595012512030c1d494e31eed540e59a85d91505538e09e817d29c554062cd86570afe160417894ff827a00d2a7ec2dd05be00d2a6fc3ab29bd53d617094f4a097015c82554fb860a1962a66c4fb0cb13296a668ca4a9f33d4c79986a31ea153de25084c6a9eb0b8c01a54f3893e131aa6cc20d29b153c63128638a9df3bec664823d1da553b61a68355152d538e0d190ff2196538aa75c025113153a615d822ea9cf144428f89d69ecb198c7b254e59de23ccc1968e18a9c703b431254e18d4a1aac3348ba706962f426c4c6631b11000e0338002a9bf051ca6854d9a9b23f6c27194c0a9b71514a6d54a5a94a43faa6ecb8506aa2d52a6dc4b30ae5536602b80bd0c120f0ca1bc57f0b35504e2ad94a2a813504ca1b9408a9af05f429e52b7866e4adaa6ac34b066e1aa48498332a9a3497417882dd00691f9e3f3930529a60d54a6854d396a6185c5a854d19706185c5c054cfa0f64c143fb834b069a3d845a293bb1685533612182371919532e1a28337266953260a382f2a98f4d2c1344ef7997a3bdc11e8ec6a98b19e41718658a987155c01a813f09d1530617982f105b60ca2a5fd4b11e0d48ee05e923aa97b32ec8218d52a977144459f54b9a8162ed42878bc6a8171444a054b758cd22dd27acc34b1eb152dea298d7a994b3ac47498ca4a96b067435054b396fa0d545a654b1869a0d2c5a354af82be477aa56c749103952ae1a588e6a953049c32c54a78cde1722a4cd4991d62090465254a5837e068a8b9c55922e5528e2a98536a94307540d0549f8aa647d2a4ec2d51f6f08747db549b82561422a4cc23f04923232998d33125e9525e331865d23ce134c9965495a92a145428c8998a92b2c44290899c97c314445f0852113dd524e19e9058a9230e443e0548f8cea1712a46c5092286140aa45c025117552261289487887217da2f9c5790be551460a39450a8b3198ca2c52338bfa197491954858cee1712a40c3932901520e19482eaa9030e445ed4de5871e177c6f2547f8aae13a2a3ec57b0be951ee28583e30a5951e633a865920bb160c82e5477a7da00d2a3ac667276d51ce1d384eca8e313a4276852500ba0f14a37c033042551b633a910ca8b317f40fe9458a76f15e42fe93b68d87198c361537da6fa163aa14c33d285151562fe9454a8d717f4a2c54698a4a13a2a33c05d22214ede2ee93b6a8cb0f8c21654638c16120aa30c7350ec1517e2c193d4a8bb18142fe8b36a8b717745464d6d83fa35b434154598bba51529c6c65d2719515e30285fd1651515633e8d6d9eda35b2a29cc7502c6371aa28c32905d943f619e90fd23a1513e1a68364a89b0f8c2e3544b817215c2a24c52709d1511e33885291fd1400e3568673200551162ac943ea8870e1c24054418a52)) (q (ReplayFast.packedGroup 6 0x2cac28989a4903f1f5440f559586761efaac9c05d1d1d488e32e9222ab230cec05852ef85324bbaac7cc130c06300a822c1b9013e044c822558d86ee123c034809b035a1b8c3c7843aab17040425b46dd80c61b72314c62d0c520adc253826900663f3422355899ff208c2442c0a1013a0a2c442501588964052ac3c1b51aa9561624a9294ab07123c1bb83d0a28f102422791468dcf00e43735581836a0562abfc37107de13541cc557d8a9e14e2abdc0fd00fd55c6ab88324aaf31d44abbc7612a5555d63388920928b0b544a255738a8a1efa409c49703b6204aab8c3430d85047e08f811909b155be16a82faaadb18546c4556b87664b32ab4cf9b10ed41f62a1851120f9559e0b18c78aacb01bc03686570ca60c82ab1c5292349558616a834505f5557e33b92a6a94f15f4038806f294d5576304955b87661e62aacc60d0c5a0a4aaabc2b72aa307c4134554d8b7e53a29f9c33f27e54a76244929ca61b0a7498655478aa655328b9c0bd22e517ce2fe85f2a87b17f4a1e52658bfa49928ebc60f23ad230e07c88c2a55f154caa342078c22081a81fc065207d11f603292ae88f711f434f847a902716ac409883aaa9f101401e807caa5b1c7c365807b000a0882902c097240954860278fe6a78319749e0550784de353a7dac05b1f6a052aa82c04d0115540e02d83c2a9c707dc2ca51aba35619faa6fc2b123d9429685286349b33366465d81631bb9500e04f809d280552fe04e80a30901335e79b8cd119ae339aa5ec15d1b6152c60ae85092a66141aa55c15d0641528604f809d01ae0384a5054938c424db2a45c6230c7150de2bf83ab0b31501628d851f108d46ee2a991ba8b7b16f432c53ff8696269a8adc1cb06bd15c633b85c8816702cc2b8820d22b54d2e1df94de834b40d40de81c303494af61a692aa840f1604103859aa3e342142e2862304d1456606e9158a377486ca8b8034a2b71824148934b1e353f662c095389023010c4084f419d4e339c11c8ed68c774a2431d4f1b85220a4c16682689a8b084484a45718aa615c42868fd90ae250243048f1b1b7202cc2a985710bde15f4104805d29723d04331915b075235145c4847f0696130c40b952b0ebe3d843538615291e08240ea80ed2a2a08b240bc1a9034a04f440b515b8cea18246dc82090bde01742be83c307ca4db42e48623045a443616d894a9e3715c428685531fb215c4a0485712972504483d88030ed23c6a7a0c51112553c6ea958b889deb094c3c84e97861e1962749c25304f1399e2eb8bb09a97399c6354c2b8c6a44ec31f4b758c0e15249e145718ae2154c0598147034e06a40dc92bd0aa6051c8ad84ed07722dd41df94df0412545c7bb4b75875613b23f3c6070c022e5a330c6070c022ef22b8c7e7126a154c05986090ae217bc6dc8211041254bc33083a91a8a11fc5ba852d226e352c174915b2a9a3dda5bac2110afa231ca714661842215f449a93fd1d1a3ed48f883c3005a2dd4a51855b0a5a198416d82e506b652fc7494661a82e44341ad8e9329621984615949296eb3a3457f8b2b161a2c64591865f066e12cca5187bf0ab646ea2b8c7e7126a154c05986090ae22dd4aa7848096eb15c43f389350aa602cc30485990b4215fc2c082111d2e553429e8817813e00d22b8c7e7126a154c05986091dea205c1de8b75041254bc6a2847f0a5a130c89b8d4b05d2069c78d857096eb5404050955527fd205e3f38ef5126a18249fe8e8d1e8250142cb94a30ab614b440b833d2a2a0d6ca588c2b2a5a2dd240bcbd3178e2f445c293bb0cbe0ce440b5405a86e55429ffc52d1a693d067da80a306f63ddcaa84ef595fe2c3459b8b35069619a430b8ee78d4e208c770c7692a553a362a1854517ed354e7a08f289a973b9c77a826f1aa522f630384b30a8a02c23f3c0b30aa61f9c45e8211041246f440187691a9635143048e8d090211fc1d484c327fe04f47bb809f1dc14ffe0d381a91e3706e40ea4e8d8166154c29687e7117a084410491bd10061da46a58d452a5e196c0c08e8d05d249ac7918f1b1dce3bd46a98cbb04de09245408a7914e652f453a8a770bda151419b93fe9d1b02cc2a987e7117a084410491bd10061da46a58d450352528c2ad8d890ac2185440c86389a8b1824aa78d449a97240c01294ab280935168f8857f1d2d22f63048db90b36195c2bf8581285a14b41788d45027a49aca458d4b006a339c41a888500f222f2699cd331db6350c13a8e8ca807035c770c0e128053a5e223954d1f3d3a3e05195209a8b35142cd4d4baa065414a834d458b02099c69acd351dc2352c1398e969a6b34d413682751a8934d669a826f1d1d554e1a6834b15bd55261a58330aa6353d49364fad8a862c127a2c5430ae53bbe2a18545176d1f9e2a980b30c1254dc9818f450d4244dc23f95550fce18b42f78db91f5a3ed41bc8f768fcf44ec85c955508fe4c0caa291bd0cc61fdc7b095530afe528c2ad86a92a2a1f9c777931906965522777d53106aa3bbaaa9d5532aa1555606b80e305a1554e7bb813d211206a2aa8c59b0b42195ca1683c29e8b18247a2954faa9e15fc1d48598aa9f028caa68f772399553609e954b82fa069a7a2c4470afe47c27a0cf410d463d12aa4ca850bae2d0aaa3c17d0a7155161558264aa6f03c4a9b554384a60cbaaa0c0510119) (q (ReplayFast.packedGroup 6 0xd64448834511af44c4651888490db038c07083610492008407280d72486028c0148019013e471c4a1855b246230c446e8c9f0a7a1ab42a981d321ee052c46d85df11ae23a46dd886c91bb237448b92b711f130c691891c701c603841b0802101ca035c92180a30052006404f85a30bb214f434e855303a643dc46b88e925da052c6dd49438146027c29f48e18d5a34621a3c2410492091c7424255915a258c054824100c6039407180e10042035c051809d0126028404f8925068e490c4708901238e0d641a28eaf1c0634ec7668dd11d96095c12a80f7006e06b408e848f24890d261298900868f249461888ad12c602a4124824100c6038c06b80a3013a024c050802b186624044a182d1118e094c7558edf1dba34fc76d822f07fe123c1bb80f706920d1c2d19052928724944808337115a258c12380e301c2035c04e802b013e30dc6d38f1b246a250c8448df0928725642fe8fed2806051c2a0855912a24e344a14c37813a02849154c319202220c45680a9049230c44b180e301c2035c05081d3246a0b4446382531c7930c64568963015209244ac865d0bfa24943c6c54706764fea054c78d015230c489e92350142400c4b188ad1202231c1298c9b058a249261ad23505a102a60548c31aaaa48d43c640a9a47e02a2415cc7d105630c41368c34905709bc1398c7e8153028c04e80930142027c89e92f1105623844b18925238e2404630834518be327461b8cc3194e316412a825701f2123c1bb81ad023a563406a9029207202a40ba56238a8e02c2978c78d01ca038c64f86250d5a182431b4c9f81c618249784c618142027c64f962318c14bc62be866f0b924c4c6dc52ed90be21ec2ec886c994702740508d329943195497848db813a027c0d088db10ea36ec47a4c5d99e6162c67f478da27a1e32466c34d11991e363c68c3381c603841af492989c60f1a3c6d2ed2c4a589c072802d01ae028c04e80190142027c918878d18ba30cc650853d0d3a154487b84c7079224a46514c5d865a027c05180e101ae14f42a981cf18b91e3691880e5005a035c0518019013e14f434e855121ee131c1e4878d11d1589e0518cc3013a30dc072802d01ae006404f853d0d3a154491890f7098e0f2466289298f1a113449456259202038406b81d5124a0d2c6364c7d986631f413a8c9aac470cb466052ed81c2035c97651cd8c1e4732b10c60f0b31587e30691f4ac3b17fc2a687beac37151c2a18a38ac3300c48c59617ab7214da522c54714894f7e9ef9264ac2b150c53356138a8e150c53056118522583e08380c09dcf0d2c773560d8682151c3df560b872649927b6cf6d0b21582686285c4ac0f04640aa47d78d821f5a3d7c7750f5d1e763ce95828997132c00a56058d8a01eab01c79d010158063ba876c88df11bc8c455ff83663552afec577244d553e07f954e8f8317f43e051ab8cce46aa995d32b17b957ee28f89ecaaff011cabf55f98cee0c92afbc66b06aa0cec90f45af8cda16baa20d44125fe18da6efcec71bbe0bdc7845385866e0d147ad836504a24e12a4dd49b291957d602e805b298157ce0fe8e38a4e3462c93885369d270ce474955f1a37e4c92889c01d222557be16e82eaa9bf18442cd4eb78aaa0ee42734e89895a537a657c21d2add2f3e5848bcf04a62e02643ce89195e321a744ce89047a08e474c4e899d12090c75b55ed81fa0924ada4233855a0c2c1198675250557ae2ab84e6abd3016c27355e786aa0b5419755e58c1e1682af1c1250a7157862ab84ecabbf3c0c2d48eb8abbb110c1c255db821e1f8a112c5a9054a0892706c099012e3832aeccb8106aa2d4294cc49725314b2601e8373089e4b24aebc0f700fd575615b8268aba73d6c1a28fe4aba3155427755cf871e21da92bd34f2566495a6fbc65f0a961efa694cdf7030634a2921d24301e557361248082ab9708cc117830d1ff1572601b80ac808300dc0208c86ab8f04740a955c5823a05d2131c1f104c5570e01b807cab83126ca0055bf887214daadec0ab134956de00d95b6ab770b5419855b9838a05fa68dc099012e346aadbc031078956d614b82ca8daf1dcc36b5161821e4582ad9c6110b3156c608586deab5f07ac159822ca1ff4c4c02780dd1f11068e87f81bb03454a4e2d392930e461f6c2f255ada31e0f4cad5c00d0026203aad4c6010c3d569e1bd942685ff019403382feab4b1a6c1465441857608caa1cc5190a9646528c9c0fd215601fa84ac487096d2c762a3924094f319c4a2048bf8ed20daa3c0c54b026a137220ac8bf118229e4ad484150f022c8c2ee85e1163a2c3ca0f85ef04220e1c1d283b329fa425458d8a1b0a960bb4098899b0a3250e426e4781882a4ae4ad44415ab5219d4ad48a79082a2c8c2ee8b1d0afa446ca0f4415ab5229e4ad28415163a177cad34415a20a14344cd8b030d5a29e4572857d283e17bc3048211070e56ac5878079232618dc31f86150c4612bc989866b069a1a9c2e4881d079a1e0420a5193a00a17241bc9192ab5718242f7941f0afa44143568425083618fc80285c8ab5329e458f85d70bb22c8cad3d447161d5696ad290031645569653c85d70bba2c7c58e95a38afa5452ad0c58307ca1722acfd16f0a15567633286170d49566e29c853d0706509a3d6c7ad09b94e1e19f9386ab33147c288899cab2f) (ReplayFast.packedGroup 6 0x1ac667b8cf319f20a2c13686b08fb3042c67846b1848a29f22f1c371211e12241e8858b00920dc43bb876f202a178c68145e5848e0914616862919f1178e3bf86cf0efa1f648478933185a178c31484a719f21ac42f2493381fe01fa358c5a51a1a16a467a82bb00de1dfc367905100321224034810122fa40a4616810b01e606ac0de8779053633f2314c42d1a0e3e1c67f90e319e601242f18371211e12240349089037206ec6778ced012e04741e887770ede1ac480a81dd1a0618a467b45e3885a341c7c38cff06e2423c6868e3d0b4a24cc67c877d21c61f6462e85e3214f19eca60442d82160f34257850d214e10b404750a780a23e2a847c3f907ea0fb461690539a0e3e1c67f50298b46026c681809919ee38f468682b7094e189280dc30b19f50a8e2d28cff18ba0fc449993b10bc9096e151825a9feb0c1c67d4fab883a02427adc099260d3bde11f8d0a9dbf16ac24b90510e3a0f4c009883a9d970404153823d07f24a62757c4612b811f6e6788741837e3422165c0c90b4e08fc82687230fd20b2c2f88ecb1a050b2e1a180192242125c24684991a02341468480710596077c67b82b50bcf437467842cb8b4e08fc14c8fab04421c8c3ed85e71fde208c3b4871d0e8247441654c618b4e3abc6304ecb83563b2c2578ecd1dbb46046784ecd894601c42d3823f1d4633dc0ef904d1f5640bc13686c519e64dac2308cff22fa42dc6164ecb9d9a3b2c67e4ecd836e06bc684853519dd3b2e6828e3d1a023b2c67781ad036233b427f8d089d9714d468481b519da3c3467d4eaf8002002c80d4eab99da46bc8614e85848633ca71ece3d1d0a3aac9864e859d0a3aae1248245185a3a7667990e519e13a1671e85a507ee0a74080848900d2305c164833d1d0a0f4c3be90510fb21ecc3cf85e50bce45c4ad4958b0a8a4f043f8881b0f9e23dc3bc83510abe3fba742c29d020238f4164833d0b4a0fdc2448069001a0f5c3be90510fb21ecc3cf87790bce56a4ac583510abe15147b84e3d8b4a0fdc244874120a20f5a701ccf121f604a467781af06b633f26fac11721f537c6685823b21c633ca6e8c6a31a11373694090a7233536eea048daf8a36539a6d1c9730a2225ea6cac059029536362888bc09b0709241218ea69b034ce45e64d7b97820d2c5cd4d719ae22d3c1aa8b7e9ae30d341a58b40905f57641a6882e89ef13dc32c4d6faaa62b841aa8af089fb13f47fc4d699ca6352663581671b8134fe8f98d3f06960d34a5d4d3f8a2252ca69dc16702d23592689c2591fea4a02687cd0f04e609b46894d0f9a1e09bc6e64d2f960a14445864d23ab32565a661d4f523b9328e0af8c9f8cf2141a0bdc55302f532762ac8478993747046d14c8b991636bc2278d049917114c2258d029913144c6064c8786e224ca640c3e1292531fe02e83c898fb03dc90c4c7b88964252630c2a70482434262fc511156d311684784b69887118c9b54c35867e588a617c95f08fa253600883d0928f250c74e8ec7047232f24a1c943048208ec64049439d0e091c646492da9323bda478d3ff135123966a492ad18f1237611d82411911236e71d823918f122e645c8e1b0482318a45cc2470476319244fc5430a8e2822437d21b01e521a66228869189e08f46c6486991b608fc6214347990e21bc1a38869190e21bc1a38c7e912f08bc1924891821e5412441c4d507de275a43dc34d2a3121be6438245048e08ec6454869847e31ea432c33f066e28d2430d3590ad9217e19e833f1431213e1a58d26905f0d2c5a1460f821a023a12ac01d00660f1a016c65b1ef1008630789428033225c04e809f003200840d04019912e008461b802d10d221ec417885f003220cc2ee884f246a215c12988348033217c016889704aa317c918865b01ae027400c809f10c221947c4889f185e17742f085d70492251c496894d06da48d49a488dc90cb225c010923101ae027400c809f1ae235a41968f89113e349c6208241060e35aa430c02101c6038404e809f026a35a4196835f1a4d217e0168897004248c407180d7003223c441e81351f12224462085dd049223d461a8d6e84ab008407180e106b209546fa482f805a225c0108869246220bc432886f066e146442f935d10c121ee0168897004221a49188d23105e2194437851910be218443acf5d1f8e3d6a42fc85f05b600b42ee85d710ea505c43d486990d2348c4728883246a247412988b89107220c0164917897e245a62fc33f0676239262ccd2f1af530de04e809f246200840d08c318a8e150c43749438aaa0ee4a5f48e9813a028489748dd8ec21efc49f88c50829225e07080d703a9220e48885dd112d02a67708698805b038406b80a911d2237401681cf0aa6486a016c85b246225442898883004348c4010809d005a00a400c802b1286052a441c09d013e06846bd81351105250e2a98816922f028c04e83af08f523e6305939891d302a40168029003200ac4749447251923a688280a911bb028c04f84f10a7d236e12082491b05235e139826f1b01233632a86570b8521b60b18d9484ab0d2c46640a981520954801886d112221b447088db10be222c44b80e301c20d141ac88d711ba0ba46fa48dd81c2035c0e648d781c603841ac886d112e222c1a280d7013a028446b48db9116225c07180e101ae027405094a105d2))))) (q (q (q (ReplayFast.packedGroup 6 0x40a61fc90291859071e3ec85a3094e340c2568d09095634048728295022e00bc03d826919ee0a8467e8363038e0bd48bf8cec8fb3439414a8023005200bc03d80f304d233dc1508cfd045e1f6481d45bd8b6e16f2872ccf500f60a9467e829f206a33da868c4a7240540468088cfaa15b17c467b509fa25e03ca836c2e127d93b362468497092634146808d0301461fba74bc2a119ed318611e957a8fb70b8c74b474180f60d6223ec2b120d9089623e83d083db043c047407b80f630b40f683eb044901ee0f6807b1a0a18a62088d0a83db01ec68281ed09161f6a0f6ccf100f63414407874103da33d40d58629037206f46168cef19fa025c15290d118bb0904685480f81fe43b23a0d0ed0b4607b467a81ab01de03b468582a70c4a3432358c3ed224d01ee03d90ec844b036c047407b9a1601ec07e8cf91d9a18bc68641d985ee09042d483ff044a004c827407b83b207b467a8241035601ec68085a907fe56b415291d080f707b467a8241221e34240ec81ab18c2340c04d807b21ca1d0467e91fb0e3a1ac427c8cec8d630a9417b821f001e418a03dcc611a06026c0f68cf50482443c68481d903561ac46868c5d203e42b403d8cff19e600147bf85a3101e4a6c14f909e98bb07b467a806703561b1462e91fea3370cdcae94c6183da33d412081d9035647041f5841f083233fc01e82a71a1a318462ec29918b9318687281ed19ea019c0d5900b012e33bc0e081c323350a9e12082a718c147061bf81ed19ea090407780ed08b23e942d191c119fe00f4205807f0d8a40bc826955119ed07660f68cf50482443c68484911a0607641f5840b24310766065910f1a12125468081d90d8a1244681808300fe439401e841f243333fc8e0c4612869466e7558cfc83b340bc06981ed19ea466c2d1904d044233dc0ec91c0a3a31d0467e51c181da09a28cdc74119fa1f6c06580d303da33d40d580ef0ab61244681845906fe107c75581c1240545c634f863ea27b03f4876ccf1054630b23a0c1bd19e107b63a0901b03d9357e7fa8cfc8e831d047668d0c8e8333b40768741045a0bd42ce8c2d19e206e40df81bd19de357c6848cfd227a56023a0c0db003a3e246168cf10e82078c679803b03d633dc04c90ed035633c40dc81bd19de33f419682a122e218bc6858d05082203fc24586dca2e333dc6798cf9051609b4539513d8dde1bdc394877f227a07640f181eb19e633dc12c826b04da3f1467c513d845e55342d18d011a1612541ff83d6a13f33e484f8cf6a1db44f467680db01da43b46168f89003a406c11650eda27a33b40768cfb21da0c2c989513d81da45c417a859d185a44f476680791a1a33c487681b9037e078c9048d5f1a1255342d18d012b02125437b877f07ad45c606d80ed045a00740f18f8921da30b289ecd0b185a06ac0768247049233cc67d8cf926260c2c18382f519da33f467881b91f8a33bc6af8281206633dc377832d22431c040bb510f837e33c2876ccf3048e342a872d1af037633c2870c497093234042788d089d9b33c40de8cfd037e37420f6c0ed03da08b2689d5af013233da62ec62f19f11fa617a822c8d63018c15385a7101e1e1c0029604859701c400c80f31d460a5415c82af19ee33d467c809903be438411080fd25361c8c16587e90822448468285f11d9a340a2f2cf891859178e8978cf88b3b0a8c678442d822243aa151c5e51a2634043148d0b003201ac2f18d07085a34147bd8cff06e233ec8728f8b003a006c876859d0d6253a41518d0c8d6308ac86e85048b3b3e2c00e8d0b1a2634042f285e31a0e10b46828f7b21ca317431495af254208c42ce86b08bcb344c680862922e233f4685801900d6439467982450bca33e468282ad0c5e4374829cdd11a19344e685862900d6042c6898d09037e006425480f30576431404784210c71344e689862903da5532689cd0d0c5245c43518cfc8c5333d4685810b0c5234346898cf921c6023c7c48cf307d6014411d90529a27344c6808d0b047e042c04790e507d61074679905398ba4a4a314ccf51a16042c3148cf91a26340489e808f21ca107462e941d0d61344e685823f0bc6341c2168d051ef633fc1b883fb0b520a648728cf303b6443a2f1cd0b0216458404790e51a0a108c67985e31a0118a667a905305ea01ac68580190562042c7e2862f04d634143148d01095644f48fb90c321d633dc67e81b919da077c689505380d6342c00c82b121b233b47e2862f04d634143148d01095644f48fb90c319ee33f40dc81df05ee344e6898cee8bc7178c2169052a2e333ec15c8307253e3e2a89ec4ab021601ac0509263056e33f407990eb054a06e46768cef05ee4a0437a9017227a076c10f823b1a15438600c85a90b4e34048708d0ca27b439467951318366019417b89270ef2418c38e800f044d249e004800b124d2f8668684970932124c6808d091a0613c468384f107c64dac96791050c322f845f7850f18191f6689887d9185944c62df8d011a1603d401d83ff048e01fc366912f0e8633e414b826d059144be0888cf09eaf1dd47fa8f691eae34042d183d707fe342a48ac1cb122940ee67d903b19e5430e035810d01e542de04c82a10ef1256e81e895aa0530fb467f805107d6023280ac5a91a1538f60859181185a423c121803b126507b60f181ed05e1) (ReplayFast.packedGroup 6 0x3e4c1658d0c84bb00c41ab83e9025a0bd40338ced038e008c01484931a1213c42ce8c2d235e097406881b319e233f48fb8cf9122a33dc6168d07101e0fac60b8d0b2b9a092436686cf0e861e84af682c9096e181c2b490fc84bb00c41ab84931a1213c4033859d185a46bc40783e907d633b40e3811702a60a9c79d8fa11a061b2c12e80830e0f317467a4493901e019c67681b509160a9e018835707d204b417a806719da01ec2498cf505ee0a9c67e8fa71a19124e017823086af04b417a806719da00bc07880df046a33d417b8cfd0e7e33c2153c3eb0b3a0a9c616412d825a12a4684806719da12140da849d1a0a203c08b81c70946340c04d9062825b04b418ccd0504b301ec82f8cf0825b00c418c83e90b46019c0e3880f025a34242788d070b3a30b42498357235e103c67c86f51f42096480b86cb19ea01f40028226892704b468484f11a0e019c1ab8fa1235e103c36586f2825b203c018831907d2168c0338ced038e045c0da848b20c6025c4938cef19ea04b42e0431980ce0fac18c8fa10d961674616849319ea096467c86f3235e106c24cc49919fd1bce89e95cd1a15186620f8419235e342c80f8cfe84bb019c017848d09163434684919d05c614d40974259805e01ec12c82ad04b9124e2ce8c2d06323e8436586f5202e0fac0e384ab092633e4065825889270fac0e38c5d092601fa255c23d18c2124e002821e8633019c6768319036a342467882a3185a0d5e0338ced022e13c48d781548633019c676811702b109660338ced00ca071c08b803104b20ac415682af0556343467a8cfd19ee06cc04c87070ef2203c6828319083e342c2d3927d202e108437a8c2d235e45b218cc3e90b4649e412fc6f324f90966011802900f6427a06ac02900f6035467c825919ea0c6489790c484bb3b3468685bf045d096618c806719da0bdc0ef80d519f206cc04c8065038e045c011802900f61c1c395877904be186468682b1213d03560338ced0366026403281c7022e035467782591a06097467a82f70e0e1de4243849119e23414684817d230d097612e8319895212ac829425d81aa33bc09685c104b2340c04c8031005e0fa418c83eb0926097468682f52339096606a8cef025a0264018802f09461c6c67a85c107d20c641f5825904bb019c67681b3038e045c93c86ef0dea3e84394875b0d960d5c67882a3185a1c7c12f825d000a0b1403f471f8c324784686471b80ce33b40d981c7022e077c17b87070e561d643938357058a403438f8fa124f11c1e378815881ab019c67681b3022e03540bb431980ce33b40d981c7022e00bc831825985ea08c206ac06719da06cc04c8065038e00c438190390d921bc406a812919ea096415d8d0d091a341418c8f7f1efa33fc2f2cc2d093345f4685431985762f8212cc48500ce33b40118029005e01ec07982590b7e34342468edc84b308d417a928082531c1c3ad872f0e061c740ef82f704b2087c162910680cf071c08b8031025233bc04b83192022126468682b1057a0adc15d8cf919fa33dc67a913d065a019c2f28d0109fe34248688d0325d6124481545e58632126468682bb19ea1c6c15b8cf703be071c00d80dd056233e42f290150441179611e85e48e370c6424c8d0d025233bc15e8cfd056e33dc1969011022e1ad6890871a89330c6424c8cf905560ab467b8cf50d6a1c6c41d85a3209a37c462e8c2c90771ad438d8319093233e41568cf500ce04a467782af19fa0aac67b832d03be404404b81c71d2e1b6c6e88d010b5620ec6f88c2d00ea27026e8c319093233e409482af19fa04ac7d98dd08d6b04a46778319093233e41578cfd055633dc1969011022e448224cc12b005e126467a86b51a0217040ae82308d6b126467a913d1d3a30b476f8cfb025233bc09581c7005e0c2c35a82309dbf09246854e9d8632037489f44999dee44f476f8d090932470487646bda27a16ac35e8e9ca3834044033812919de025c0e3877920a21b8480b91c11a0216ac41d801307b1470680882a71a1613e48c5c4131a0d0a9e1538d0a9dbf3a5c89e90ed2022019c0948cef012e071c3bc84ff1a023b7c1fe84f51a0d404618c80f101ba04a467781c7004600a406480d1036206bc6848cf119fa3e4c15191f7057234346168cf919ea08f48088d0125323b2c1f583f31a0a33fca7984612315404603d82cb1a15380e847929918590c6618c901119f90c6618c9039025233bc01790e5035e045c19681768633380c887812919de06bc18c8cf500ce025c0e38023005201ec06a848501e6470468491fb091213fc68051fb9c0604a467781af012e071c18c8cf500ce443c06a8029004601ec24291d19dba03ca8e0c48b1db9443e011802900f603d440780f309423412701c023005201ec6868e0301ea203c0798d05093e3742872c26919ed380e686812919de06bc18c8cf500ce025c0e38117005e09a467b832d1d2e380c06a4e97825604a424c84971a123ecc6804e03a07205da18cd01b063117062dc85c10cb11ad62de8d0d092e168c04b8d0b07fe380c35a47d9805e08ba18cc02f0459071e8728295005e08b487281c71a1a0aa46af41c7a1ca0a5408b802f0fb2128425584ad094e34146808d091a06071c11a82f520520c6467695811f46560a18cc02f21ca0a540e3823506320c5467e95571d2d)) (q (ReplayFast.packedGroup 6 0x8f412e849519e2460484782350956001c8aa8722854f019c03d901b02c10a8e24a877504ba167461683d707f23b72140c03d080a24ca12fc06700f605841828cfa84bb01ec0ea8cf0846b0fe449942279ff208ba0e3c07b211233c20acc0511f11055e03d84a902ae0ab4897927282af13c4683840f19f213fc27e8ced235e1bcc36286ed046208bc17a82b902ae06cc67e414f807603d403f8cf10486044467c412d99da06cc755412982c213eca7d40d588162612041c11508f9019e0418d0101aa33bc0338495091e089c6844067804600a403d81291a12019c0968d0d095a03cc76e8cf1010634040a78cf5211e00a4011812d1a1a04a46848e8919f205641518c2d202a4bba0acc12d1a1a053c67a81291a12008c0148cf105463a24616823d19f104b6678812d00ce04a4684802301aa33bc0ac8cf921de34140a78cf5038e020c68085ab00520a8c8f6908f185a1294a9b92070472340c3be8cf30f660a04856861e825b019c0948d0900460354677815919f243bc68280831a02053c67a812d038e33c41518e0282b3020c680814f19ea04a46848067004600a467882a321ba30b47658d0480cf053c67a81291a120354677806719da071c08b85351a06026c0ac82351a1a0af467e81b3217d08d60ac80d519de04a468485351a06053c67a80831a02019c67681c70b5644c421f8cfd0be20ad467b415981e204a4684806719da045c064880f227a341467c82a705620aac0ac8d0d19ee1bbc3c48234829f04a4684806719da01940e3814f05660ae415682bb19ee33f467c8d0d013206cc89e86e30f1e08d606a8cef0106340429a88071a05053e0a780831a02019c6768117005e167461683f90fb2168c1eb877b1f4208b417a92791abd089e29a8d02829f04a468480230052179c682412d804600a403d80f5101e03cc24f8d04825300bc0948cf5025a0ae43f4812919ea04b415c806719da06d40e38117029e418c04c908519ed053e017814e825b04a467a802f044e04b489e8cf9055a053e0a785a3045d04b667e811700ce33b411395810de204a467a81b500ca071c83190b719ee0acc0964227825233d417a80670106156c0178c49046104a60338ced02520bdc12e8cfc825304a467c80831a02089c68685ab046a019c67681b5038e045c0a7892720c509760948cf9010634041138d0d0b5608d403d9064846b019c676811705560abc67b8cfd05ee097cac04227825233e40338ced036a071c08b807b0562443c096906305ea0b2a096c02f01324392094d0ed227a019c67681b5010634040e3823d202a463cad583d881ab03541138d0d004600a403d82b1221e427c1138d0d00ce33b40d680970106340403281c7090a129c25086e31a0634143bf837720520f4206ac06719da035467a812d05ee33f417a8cf902521d02096ccf90252020c6808023005201ec0968cf9227a019c67681ad012e071c08b90628253089c68680d519ea019c67681ad038e045c15e82b719fa33dc196812902ed089e06a8cf500ce33b40d68097010634040e385ab092e08d412e8cf9227a1af41138c2d05ee124c67e425d846a020c68080d519ea019c67681ad022e0aac1578cf719fa0cb417b86b50ff908d60418d0101aa33d42d5806719da01ec11a825d029e0b2e17b835919f909760338ced01aa33d411382f719fa08d43a042278106340424b806719da06b40e3809700ca1b8c3bf86e1202e035467a85ab022e40fc40682271dee004c0ed8cf907a633cc1f580791f0630b211ac06702e209720a7c0831a02019c6768117004600a403d80f5101e03cc682849f093634248bf8d0281ab00bc06a814f227a34ac67c414f82e2035411a82cb05660ae467b814f19f90b2e06a87d8846b020c6808067005e125c68682bb046a0976171812e829f019c6768097035a045c0e380650db61c04899818103a233c2096c4850912474206ac067010605c406a82bb0b6e00c400d8023005200bca6e822c81ab233409740838b3a30b412e85a3025a0bd40338ced038e008c01480d519ea0bdc67e82cb019206d40d6814f1a1233c467784a920ea47dc67b8cf903be08f4110902f0d8a020c278918b1a150b2e0338ced025a035467a82f719fa167461682cb04ba168c17a81c700f60d64249c2af056a33e467b913d047a3d6a06ac59d185a0b2c09682f500ce33b4032802f210656bc1168d0b19f233dc15c913d049233f40d980d524160d143a195b4859743b409682f500ce33b4017807b09260b2c8d790e11a1a467467a82f71f4e33f2249c485025a0bd4014802f00f6124c06e8d0b0492090467c90c519e9124e116870685970b2c06580d104ba168c0338ced038e045c04181531f4254b467a85bf1a1a342c870918a86af4c5c67e42cb822e03440338ced0d8a1bb40a942a780ce33b4011802900f6124a12ec06719da045c018835707d20974682841f084230b48d782a701a2032c0a9901d0c310a9e018835707d209746828421185a106467f803d083e019c8d78d0b07d633b408b8023005201ec1658d09036a054c1538fa101ea03f436580f319f20204156824119e90b2e12e8d0506ae04b40338ced004600a403d82cb19f2124e86f811519fa431417b8cf4859700c41ab83e904ba34142108c2d1a16019c6768023005201ec89e8249054e06cc6788cfd2302) (q (ReplayFast.packedGroup 6 0x72629381c90d19342633885270d11341e3a482fa9a0b1fc483095ba995f19b465747bb845e48542c0859a8f5b04d43d647858966573c1c787848f071e0c3dd4d038cde3d1c9518db905764c4a680c5fb1fa133fe28992d483eb08a40fa4cfd8c9a0bea67dc54927710d6632f835899f3196c99645af8aee16ba67bc4a100f533d61e08da499e719742e885770c063e6cae74cf1877217ba677d31925664e1a676d3c9222133ae33a850899d317f43028b0a99cb15ec929417b8ac605ea13fc341015615347b5827e97bb197432f8bdc999b16141344c99841a5302634c6072c19318e1d792cc9253016c494477d8efa343c6884c61a2ea202262ec57d27a9315e28481232919311e18f83210572089a616c541287d0df6193914e839313a4273805b078a00c41be83790a0614240e481611b3649b260bcfd705f528762a38a1c97c30b543f94a338fa616ba25bc489096d1b5e02183990dae02ba50ad0f713712456032806302d923c68de8ee11005237628f91bc91b7185ca3e48b98c9a521a096c12d0b8920ee2a293e6901f18b48b2480d8cae0b8c17092592599201e2fe94908ffb0ebcaf247e9993e497c0ae91ca8fb31f6450b833714291f6619e833914651f5e1a0833b15fd1ece03894ce88cb197c232478f999e113466647419a2a378a397c72f0e822b0a3bec0a51a1e372c13a8dd48eb70074017814a8eb303747c24741a4221cbc1c68ab88e7f050c09e905c8e5f45e4908472b820a0312393c55109051c8e3bb86c707a2032c03e439d848e162c04092c707391b9e08d86e68e4308d424492c28e3f016402a81a68e3732bc3eb85ae8beb17d4914832e8e0f0b6c88694768de746ccad946e9841a5342370c05326fd1b6e08286bd80a6030235ad11b0d1518a6288907e8c3f187c3148c69047238aa314c243046e319230fce1d18c608f470d4619805e006c10945e7809e02322f2ce270b1639a22f1c5fd244516fe2df8ed91d5208e467545bf91ba32641238e8a8b3b22e446d8e288ad353f417844fd872621da255c3bb1895127e34e84828933082c249c14305e1121616d82eb23ba082c0ae803488fb191c2a591c4887f1a0c0b586fb10010f662c183e50b850f567848ee9065a384a1e9c3e325450d662a5813523890d5e28895fa84db028c25291ea8017002c6a68d3704da351a18cc1b920cd0c366cc830d1ace05a462b430d82ce0594623430593c214444f4430399ca33a43518cc684b301bc12c42cb8cc620a4276850d070e4f7a159c2df027a1e4a153c3ad2ba10a8e308859e85331ba409c429784a60b541aa8339065d0a061a691ce84e719540a395e105e2097e1c394e284bb0e1c9da42218aae13a421295e0843f4d2405941eb803604f4a0c41c78416052417841578a8e58520a7c613247504b632b8653063901fe24581b70f0d01ee15e91ee80cf23c41a68355136d003e026914c8017002c77182731d31002e13a826f1d21002634e81a8800333c4000825d022233e414d8cfd052e33dc14e8d0d053233d4069859d185a00247ab86c4801309740888cf900123404000829b19fa0a6467a8e3d20750026000829b19fa0a5c67b829d1a1a0a6467a8ff51ed100060a7825d01ea1674616800100163404033800919e24604245848d001e34246868cf509e204b41ab4009838e33e42ce8c2d047a33d40e38cf90002167461680091d09019e12e912f00020bd40338cf50632122c684800b1a0203440a78ced04ba03d42ce8c2d19f208f439084f1235d019e12e8edd001f002c680859d185a122c2468d091a1a16fc0ab400b84ba122476e400983c6097406e859d185a08bc0048edf19f1002612e80dd00f604547668d051a1a12242df8d008003000412e80dd00f60d7a000c25d0bc600042ce8c2d0012090c11e822119e6078c67a400984ba03d42ce8c2d00c6053c6768cfd036600243bc871d0de2002c67a82f7043e003c93c400b80021674616800b007633cc0f1825d01ba08b2005c001029e33b467e81b30b3a30b4031825d01ea00243c386c501ba33c48c0931300fe33ca004c00119fa053c676825d01ba036403380990136002c67b8d03001233cc0f2959319fe08840f586c5205e087c9898cf4843f0bdc10f422184ba03742ce8c2d047a08b467a41eb84ba167461682811db90026000814f19da33f42ce8c2d0486002467a82f711110026689800199fa09741108cf504be0a8c67f8edd00ce026467b81eb0136340c12e80d92b2633cc004800105ea053c67681c719f201fc36286ed24f101fe2ce8c2d0486097407a862900fd0a8e12e85e304be026467b825d01ea167461682a30d9a1d0c6858249059209ac7df42a38b3a179212fc14f19da06cc12e80f50b3a30b403187870d8a0c640e3825f093233e212fc14f19da06cc2ce8c2d04ba03d406c80d700ce071c67c8cfb06060c3412c8cf30076090c31486dc84b3078c4ad4221829e085433c82db0649053e12e912f029e340427f8d0909f2341c12c85671a09053e67c82a719ea0a642ce8c2d047a053c3628775205e097c80a822100260f5212fc14f0d8a0a9c67a859d185a0ff4683901509ea0a8c684414f80ce01ec0b0859d185a33e41538cf5047a097407a80d901ae019c17a86790566342427a8d0707fa053c03f8cf3007a097c7cc895b19fd0ace14c859d185a) (ReplayFast.packedGroup 6 0x1bc036806b061a4afc6b48e2d25521434279811f0b56224c46c45ab80de01b418d955f068616ac4a4411fa57e01ac036811f09e635a428687e50d8601bc036834306363e9c1a688c8823f156c08f87b580e201b48ef411f80d64afc0368d6918d6150c28684f31ce204c48dc857301fe37040da92a9092a01bc71680e901ce0d8472482a505ee0764413868320c61fe43d3811e89e74afc036806f1c5a0c3434587e501d2039c4a78dc109e6156c78b951511be0d8417b8e4889e701b40358d691caa33fc27987b5254e3d8498c88de861b039c06c81d5004e01b403585251ad1009e34587e500de01b40358025126a009c1c392bf0fea42c49918845067e38b46e08d49061a235417b93348feb2114036806b0a5a35a22d5c5ab1ec90c36012806f00da0c6cab28343061a1a5419e88bb2abe453c106893103ee4ea4497430d804a01c403783670ec61fec2b886810cca24c2013c921004a01b40358027125e233c1868d6910890c363458935004a23543f280e701b201b40358845039a0c340a3806d108a199c037892b0a321fd43408ddd1d86200c17b88be8feb0b0401288990fea0b1410688ba919f1a2c49a802511aa199c3f2850d0d02200c3b4952b11cd224e1b0834d1c91009e2c48893004a235434589350fca03a4073807100de0d841a680270bd24694498855b2bbe4c12013c02712524b644224893804a235407480e700de01b475d8ddb05ee0d84780468ba5621a2a3fac06f00d6542a345ca7901d2039c1b087e500e201bc01288d5069a1ab4483868b0cde577c49847e5919e07dc44987e5122601bc03889030b8e246448286630fea01ac49693030c5e492c21a890d0a1a51aa467c7f500de01ac4a388928fcb01b43fa806f0fca0d0c18d88cf120a493c44947e58fca233c3fa8921aaca54523f2c2f501d2039c1b087f500de1f94449490780de01b46ef490592421ab43fa95750d1520fe1a1806f00da0ca416d95f88feb240c038806d288e45e448194471242198c3fa903f0a4a41f448347f5920612fc4828545095e198c41f89070a221a047de87f90ab6469478b84250fea4b34489890d0b9e33ea41fc663120620fc7de855b0a4a469241fc51f107d45e62ad91df065140fe035903e944b0ce419d8a24a2db45b48bc8c110bbe2fb28bcc5d90ba62fa28b6cabf15ae174456d51658cae19542e4943b1199455602e9168a29b12ec261886ea2830ecc29586890d3a139a89fc55709dd3ee6329852b1f7144f68978230a14718d431b90a3272144cea548d9aa147037407884c7214544be2c081e30b3537ae22687ec985f4214145473b813e4cba112c1fd0e763a4a006cc2f001a089268bc6790a11345632e865f18111d0668a87411bd6345a87fd0ff009e3e2406e9209225e44c616d85bc9bd7114c6f5512f809e3e2408790e30c7144861a6833f208d42661439098a23700fc0c191a090db21b465850818cb64202887c4a7088d441e358918522cd43be7c8948ea027025c80950ed97ae2fcc1c88bf8a15703f412490ab22f93d8e7ae8f63269d43968728a110b9e2832872c5d30bba29b2826d04d1f21438673c85671cf9437602883c8a1b7123499f48d791ae000286acfed06b543461f99127007a580a863cef721aa560a107c611041e081c92c44fd8a920e4c9bc84fca18b195432b85c499b711fc66d8478a17f42fc5fe8607166142fe3028603164542b6a2e8b310c02304a60bcc1706cd427e1a2914129391f0632e87c08e9f0d143a7508f869641fa845c245212d421e52885d71409148628c8521149d41fe1b3908b20f5083e1078598a0cf195c832c15d025d414e82985dd0bc22eba829d3e515594136a998db0841f46cc10785a0a07f01c421a89029987038ca7a8cc29fc70d347f15031a1b60d2c81f4cc38cf240c4661503f86aa28a281dc547208d40de3de8ff6a05f04bc82e502bac36151425590298a8e28da610cc21208d40762a38a3ea0370d14add50159bee1edc259850f0ae54046522834b2c353fd66be8fe7aace3722522c54314893f865e1861717893f4654f85fd1545318663085369f9b2e846858bc89f7f11540c74c6198c214e27d9c4251efe36c27d3c34b0d853e6e27a91750a713e160b891d29f071954aa84f7d8cae19540f891f09ed7585c29e4f6986aa3f7267dc60319f533de0898cf699cb19a46724f5b88865862749c6011d253d5e07e95cc9e8f06fc0ea4f3b891a562a709c02f1c253c4e11e91fc9def123c9704dd1883e37426a6c4111a991ac624486b09dc7184c7e643d98cea0f62141c2831fc13b7e0dd905e9dbb1554a394ed9813a431a766c0f72b853b2e01b95d69d5719d4ad04ea382ca561a74ec52523b53a662a785368db7066436d4e978856224268dc0951a3511be084846e9d2317f4a4b4e8b80d65482742d2f529c138f63068f1a9c4f180c9c64e1d8d2e4d6a709c01b2a2d380e19b95489be31544a934de38bb64d8a6eac37909d9374624e88189b9704148c44da58832445a10dc1050435366e02c8fe69b3306b4ae34d6784de57226afc05706f6119c1e24d4d8076091c49946d383863a8a15bc2b7233d03e607c86d30159321e1f88c8698ef31dc7894d47828a04fc82e4d1386f240da688d0870b29343e2a283930a2257c2686cacf0bba301a685d52b21162372346c6650d01)))) (q (q (ReplayFast.packedGroup 6 0x47da425c003219d2126001918c908b000c7c9483f8006437a41bc0031eed03ce00180f2806b000c01a4831867e0db2416c39313a920ae42f8a4106822c02413c33706762902412c6030bfa2f62409c003017a214c8e19173208a069a402ccfb26491f961c393510ae51ed628c868c8f1f2e245c7477d8c0a17f458b47218c2602f414847158cce420235fc77f2b051abe2ee85cf15751a3667d92368bd30ce419b8b008a572f8ca408be888b70eec273442f87262eb2180c6bf0ae50bde001814329fd0b4600180bd0b560b34167855910a6069c39d84bb0882053a111c229290907663c78c38839b0dc41cc40e986e2204a073c20d0c22492206ccfa1253901c675c8cb104823c22037c665210101b6331806b8a9a4202030c5d31b3d00962a784ec80471da48e740079bae3642002c82b1a6a059c3be400381d2036400182d10045000e0038023000a039c844806f0006364c0e68071041a018401288710bba220409a894e804b0184002802301ce4224037820d00da001c0358003104a52dc01281d90a4a24ba0ecc00700460014073908900de000c6c981cd00da01ac41294b70bba149449a41cd80da01ac7f340618c1a1ab496f8023000a039c844806f000601c46c9944700c101c6002802301ce422403780030c1a527c038400385d2000a037c06f00d61672038c0e90046039c844860d29824234004922e80c3001c012886b026a24aa011c00501ce0364037806b002f0754472400780062114003832905b62164037806d0cf20c941a180170ab64a9428686c2802f000c42280070f6a0ca2003c45b0ab6558a002c831039a018401194eb085e076428680e701b2075400284af0a4a001c09880170ae61ee48dc87fb0d1a252200bc5431139001e0358071000e15cc2a189490b52005a003c7b90ff6001c341407180e201ac9798c70802f559c6be400581ce03640ea81cd085e01c4035800518e231e4003c5a91145001607380d903aa018400b8181004a058c00287150e2e1dd437f86c71d96001c6bc8d2d032a37ec0ffc1ad2b89001e001802500e224cc003803b03fe35dc1748e2283ff12241e8400580c2058c0ec94eb0a4a039c06c81d5039a000c01285e903fe004c00281db0e4235e41748e2483ff073407380d903aa14ac0ec94eb0a4a01840b185e9000607fc18082e91af2122411182f68603389424482f70b5238a217bc1d929d61494011842f004a413c17b894883ff073407380d903aa1f9429581d929d6149403081630bd2008c217803b03fe080430293f1060225242a193ea8bd3008c21780030fca01c46bb82e91ce6388c0ed803b03fe080419e86050b9e46dc4a4452ba9d601c403583870861073603080e701b201bc03581d518ca058c6b581cd1c6a039c06c81d500de01ac63280711c66008c00180251c760ba470d803b1a9a0c0439086c70b9e004c42a41cd81ce03640ea806f00d631940388e33004653ac0ec850d004a12bc2128e3b1c6200f41b881cd0d8a1b1c3ba876f0a5619942e78681105a0e6a295c02525cd073607380d903aa01bca7581d9084a38c471d806b18ca005c0128ecb22fa3484715819f226d0186037806d00c2039c06c81d51b7d018621788a301ce0364038806d00c207546e1406181ce03642d481d500da3722011c8ab29d614a40ec4017a9d610bc0ec80e701b201c40378023002e0734294852502962174030895d10b2253c09a8d6b1aee088e2d48d7c80c353ac0ec885d0a8e1f9419f8525085e143401280610cb6088c295866526a61a043fc880110061c2c3de8769232e3fdc2b983670916040414d81b70e7a31a436c452b90a204d44a44223a9d6076442e85470fca0cfc01180170a4a052c07380d9039a1434012807100de01b40358d65188235ac6bb852b23723fdc2b9849501fe17a497786af23064d4c33382228bd30cfc33285a90d0249dc3fc88050e164fca295d4eb03b2149444e442f804a2264453852b085e529c450452b80de01c400185c70c2a1f94295881b085e0c9c9a78886885f10bc455452b8bfa197421781d90bd21efc2a188ab0a5622722f4c7e5066e2232217c0030cf620fc03780710b8e18540ec850d1ec907662178827085e009407380d900e201bc036806b03aa17a449a88451262147c2e38e371cfa371c63a8e6f0c2a36247b2849503b117a6217807100d610d425784bf0bd221444ae893b0a3e2374416c5452675209e0129105288e24c2217d3a3085e22aa412c06d00d61fd669d8c5102ca3102217c42f0cca01c403587f50ff21a04a7584330a22147c42683b310951fd601287a70fea2264038806b08651fd6217883129d622841d9889d070e146407380d900da01ac0ea9453267910be9b788010f7a20c43fa807100d653ac21784af097e226c28f85450ae51fd62e7857700064dbc3fc87c510621e9c33d83870b22212443b81f70d260ca4a75889b05b60eb4178889d0262146426e468b848608dc64745ab817a184c14944f3996e0daa186c0c900f90bde288921d2679047e3018d0e804f180c2bb95688007047c001884b004e1f94038806d0a4a20a48d28db12a2a051c2ad883719de20b2001c11f0d16216449085110fca047c07380d900e201bc036806b104a075441b8dc11c9a38b463586671eba0bdc83e8803092a06d43b4800306d5047e3f280e901ce) (ReplayFast.packedGroup 6 0x8ac0428019098a158c0794571810a04b400c83e30b8e15c465086230ac603cc2628d2122b657e2690c3e30032057427a936911b1121600e848499d7016c1784c818b7216dc21a93691f6218e262fc55303a1121610582f10627014c71e4085825a19dc00c808501e203bc25e8c810c42330c1af86390b0a160c6a484852a6d021609683e318be19dc04285b7062532de257850d19474cec8de4313862649b2042c67707c60c4c114822b268200641ec936d006a3524a57830b01e61314042843104b2453a189c3130a15317e09683e3268219ec00c85c70ae2188c46c94af01e6131404295f508611216185848497ab18341494825829232da28acbd5104a2f9a181ca010bba28ea096c12d0c2a0c0c28a8d891eca156c1a1913105b619dc00c832502ba54543838149095649d474c43158bb62a7a096c30307b2351409684f10b8e08ac9b685850ab6414c16d85150cf600643318fa7062a317c383814120ce071429a853109da0f14305890d0c7211fca6081072131317e0a481c709562fec815919512530cfc3ec4315828e155c8d384ed294a01740e28535078a084c486814e825b0b6c33b812d062a0c2c6a49514862b414c1818d450a2a46f4401876910021ef416d85c709f257e41a1836706d61a5c16091ad0c7104b618183d9025a08a433b80191252317c9a0850b006a0c5465181d11cb1328e2ab91b5028a13b402b81a91d32432c2234c5f8b7213da494c5c10a0504b633b85c7218a34ec6a383211946057409643038a2a0c0c2ad956d0a2a0c0c62f82290cee0f6416d867b003214b4494830b1a1e0bdc7f64c5f85b619dc690492998be33aa181c9290605343e0e88e5292530b6c33d8d0e8607145433d83031a6a19ec29681d11ca639fc73d8307125134d611483d90cee006417b852d1fda0c2c283430387b2145482986770cf6523c2c2852d1a6a43bc18181d11cfe39ec3518e5306123982181c01b05b6198c33d801905ee3fb4a6083090bce232410583031aa6102c2f488f126a62a641628af29abf586c7e893d69a9b0bdc0d44d498b72142a6a3c6770b8e431427c83209a4334842e345158032143428a82db0a9e20a4936845b028223626a2c3d900320b6c6a28d470282236411180349a8f4bf42754d358cee006464f850302ba236469a85c49a8b05240e3845b259e1a7c34e90a297ab20942ff8bd49a77171c86292909a6b19dc1898c5f8b721962096c3e70032523c46c812d01e6116c34f869d1a5a0b3c2aa90a288b757a4274412d81ba04b431c8d2d08b6445a28ac67b0a2a4cac2ee8c5e8a2b17842ed8515159534b634f869d0c6d34862ad84ff2ae1343e2dd952299ef24142764cc38c420f842e3427f8c0e09fa65bc14100690abe1629096825b19dc15782b10259319639f865898a30b6c00c873f27a931061148570987b05f40974c3b827e13b25f8c5450a862fc261cc6151ec92f9628f866311ba4d4c40082491f912f8e46c8658970f0cfc6fb4a4f824a052a51ac5430a8e293a4a2ca5106822c52494c6a31cc1248605b83c49027156440948798f1e2e3c5ae8be9176a21e452a83370cba0d54490903a90f31e3c5da8b8f17d22d7443c8be3176a2e3c19b8b8916b921e632e854310f224862fe8bee90f30cdc1aa866b0fe24164830855b0aa624a429c478f8f1e2754413892117ca21e44a28b890a3e271a4a2c8790a1a209c32d8b8b16f228d481d8cef0c06156c5c3854f18c224be1d391c890f3209c8de8879125d24866dd8920925f209c9ad8b78924327541ad8f0690f329e43fb48098a1a3f6a3c7c80917ca1e3c91281471052143443c94510ab61954a51892f124120264ea8be50f1e155c5bc89b90a3e237499a86c31c3a20042f4855b0f7a18340a394510ae613b416f82dd294612bc44d93e912411e3e5f2866713aa1e3c4048c39297221e4340855b0ff21d442a989450a7130e66dd88f090130cdca5c880910f11e3e4ea878f0d8620262ad85530a72528c296916f0a0a20241f2845897cb2cec5a48d0b135529e61aa8f6120c23f742ad8a792b752e267f1874f0ab629e60b8957c949b19ac3df90590e8e206c2ad82fb05fa1a9c10a814d0c2a43ba4eac87b169221ec1aa8b7892bb07c4133495b8cba489a4a7c605286525262a390809277175c5f2493584a650f2498c579176521962a385451499209e432882716f124be32b8edd0956233a495c2391c3d07660ec8c3d0896114c61d492982e2406a490c55709da357c0d490cb263517a62f48b79067a2bca48cd16f0345244e3ad82f0818b041c0624003800644ca39dc0030e752436001914c920f000c81749058006366a107c003041d240e0018cc291cf000c6a348df800633da369c0030da51ba600186e8901b000c4064569800615a2379c0030de509b6001826c890b000c24248d98006417246ac00328f11cfe001873e8fd3000c3f448cf80065362383c0030e0d2326001895a917f000cac940838006020a03dc00300f522ee00194dc9157000c8d9486f800621ba453c0032089228e0018e889143000c8dd489d8006540244dc0031d1d22660019530902f000c40b489380063512446c0032985221e00194fc9103000c9a5487180065342435c00329e912e600184b890bf000c8e6485d8006496242cc00324c5215600190d290a3000c8f6484d8006)) (q (ReplayFast.packedGroup 6 0x29dc8438b9528220d046fd4945946a2d6465b894517be199c28891948bab0c5461585d50cf63dda615c0030cf61abc073c32901cd2cce2aa860b0772478ca0e8b1f828230aa506c6070bfe2cca2f0cbff163e2d8a2eac5d50bc20c5471b8a7f0682283271bce370cce0c547d94e378baa178418a8f92972b0c5455e85d717d52c7e58f8bbb1c6e2e5256ccad9152229fc5508e37155d203632d8681101a1fe27d9c5d50bc22b6453f924d14193e4e0018a909eef02cc3574f17862a1aba72ac0031512175c5ac43158006389418a4e35990220a25eccbd9161e17fc58b4bd98c02181c5ec4315862a38d23bec77d162618045f34e3387560b7441243159caa492c18a4dd7850e375a18ac5db0bc238cc82983150a36532a72ace711ca93c1e5a789b11a162d02747cb0717960a5c5bf4e8b86822c1a72ac51b0bb617847198f5d1f8e3952744c545172539fe30a8af906aa3d9273dc329112539c60018e25a83e17bc02e857d0cea389432c4e6786820cfc53a4e61a15e1a9a72cc337067a2be272aca7d15aa0a5c18a4e3784a621d271ac0030f1f19ec3c74e3380062a3c2f08b569c5718841f385c69c4b00648b283e5110d388e2cb86589c3f0ea4b104d6ba42e35aa70ec05500b206a220ac661082a17fc5854e1b8c120ebc3934d2b875634aa6fdc6012329378e9c9855b2b7d376e560854d141137062a48a069b1315fc6bd4d6b845e0ab41464d2b8afa0efc45d46e9904a1ba267bc82509d92f5e55a85d717ad32de5f58601162930aea1b80190b32194c67b480d8f7e58743008414810b3ecc31c40038006021430480191ad620341d9956b286e50742c0820d104a13b434e8c2b010a1824001880d2ad616041d98019286e20942768541196e13aa50cc0311c25203604286091ad619e400c8003101a370410882091bba05741068ddb1432377c65184af1a5603bc6c44ddd8032378a6e0c085000635ac00c86090b420edc44e859b143237747ec815d1f663704304859b0b423ecc3298019101a34ac07680ef298e0a446c44de390ba22ac2cc4ddf9702150c2a285d7158136b63d387bf09ba506a695cd2b01e208bc6d64d2b8032377c31c884b1a55377ea7490690649377630480190b423f6442e4ddb86ae175c6e3c5110a3e2622695d53d1a560c926e1c2cf0c713706a8791889b1303b485c94f08b8b19dc311822b0b892e36288941a94b713c49574a1998c616042bf83af097e1ff49a48019101a182441b8211041a1c9c0438a21086e0bdc50c8c3c944302fc82a93aa9433318c2bf865302ba13e47459332826719e4a5841019442181c52d40039b1235ac33d8085016618243318dc70006364428f868110021ef46ed8dc30202021416d9437003249b42c08d77104a377a080c6630d02200c3b487f90e160b6c04282f5171a1e4c50c8101232e04ca5c6c4e305d25072001c0851b8e35ac33d80b31b2202143048d9303a250dc00c8679000605746e08f99279200d2001c609286e00645c68a410006352a6edc5e10baa536c5624dc79ad6362433d80850166182400c94111b8e36446c981d10a5a0b6c6ed857f1bba52dc6efc2f102ba20da6eec2e92a0616826edc2db0b3654fc32c4dd788de18e26e3cd6b282219ec04280b303a254926e1ce67154d2e3632b8b8c9b8300642d0859b077e22aa520c59b0cae194c6234a199482286484d8a049b7f006445588c92599369e09182f09b27179caa085a09b2336442eb85e113b536464c285d513192e363298b8c9b1336246b580850c1200646c9815d1b22366e41b857f2a29364e6bb95149b2300642d083a910bd362633d80850c12006429694370772478c2cc8d7b8b0220925c6c321171a0c7a6bbc57f2099130e15695ca8977130c25d80f2971b44bc5c64d6bab4602126b2c46d2361354e19e833f143d351e30a82c11a592fce583833916fd2e062a1854517e52c265848339170135167e094c48203465c0804d3b8a2227aa5f2c3a311192376301957282db05c4900413391ba200c3b488010f7a1bec19f8ff710622f942af855d04920b0c163813320c605b2080c8dd10021bec48a88030ed21ef43318547067e3fdc8ca857326a60d9c2af855d02020d3c36c86070e7902160428ccd9a7633346a285d71f99351654f8d0b155934ee2e785dd154226346858aae9a6b34d42e785dd0a3e263269ac51f199924a65e485d715591f663ec892906760d045784d218066007c1094d0d8b9e17743018ac4999b262c2eb89f2998755f42528c8099432fe42eb8ac292770d5c2eb85cf0a3e262a357cde30d5e378c49d8ab8862b0c5454c4c818a9e31467b581250a79170e2fe8a80825b32c41238e9a810b0b6c04286770032170c042812d0a9e51a22e1c14902822f8a2dbc4bd098a03ca2b8c69d08f10ad615a8ccc810b04b433b80850ab615c407880df097a18841f08cc3094a18e483685c3119a369c2c18c810c6a143434e80f101be369ca9b84bd090a3e7c7c48431070e43c423f814f211a34d22b8c2db24da04b46508571190214342db8639010a34841f182290456156c00c8d3b01b6071485c84851f12241c218813118a20e1c6864d3b8cf616dc31c8c810a1a156c00c90c31db2212c21883872bea236410995471a6b0bc40988d0d8d8640448de87f90f4e13746868795246635ea650c12d0ae2) (q (ReplayFast.packedGroup 6 0x170c8418eab146b0ca438c45c3805a170c18a924b1bb618e430a8a351ec9170e01686c3062a2c7c102820b164a131400c80f30c46170c1ec8718964b1b0c58f8003005a0814076822d04161b0c00c85c31d561c6258fc02d062a000c33d801929060b748b28e3d07ba02dc4434a358a1a000c33a83e314692c26001867b01cd1b0e01680030cf6039c666802d062a000c33d867507c6459419482ed05d6082c0a58c5702461434285855b1bb61b0a57dcb09067a0cdc57d4a8b8a0e106c2854415882a4652506ce5917e519962a18bc084e3000c8ca86470cce1994a078a8b277e2db2016c271005a182400183150cf60064503942d113a08246ee80311cf5281e32b82dd05be217642e92cc84e309c46664929828e51a22f0c5e1153e173c55045e18bba175c5d041019aa63a2c523402d805a09c418a81010a1a178469a480d9252173c2ee8aae8bc30064304956b286e35ec8ed4101805a09c433183150bc218241d9941d101a281c2a087d90201281e58f84ec8bc309c433183150bc224a46a98a07097e3c2c0804a079aa6000c6fd8bd71ca925167338a03067a27f2406c4bf1a5d178600185cf0bba2b62080d3d70202175c2f0880d158e181c54045e1940e17fc5074415941a1782016c7d9000609c418a865b082a24ec4a28d2f14ae2e3434c802d0eae2dbc2888a4c928b000c20a867b04e234fc3ec8663062a196c25f8a57171a1efc40d86a7128a40ec76c49458a223f8220ac7d904e20c544a28ca31a5e295c138800327ae10546fd8b250bae28345b14d2f9c3628843fe4ca3862a12bc25f8a5719452c9632d8ad9215e2a4c9078a70928b1f6400186631a5e25145924d2f8fb20c5425f8a5717f64f5a510c05514412ffe28f8d3a82030404506880d17fd170e33d8003065109c600185c304e20c5433d801918730ca4450c14721620bb42eac3b50746221a2e1c5c3283e0c542f783a504e24d2400c8e13106d170e61c850d0baa150413883150006006433a83e322ca170c28486590b06161439f8e1311420bc487d8e1c8b870c5461c83e30a1a17542a080030cf612fca118d2f06b6376c4078d23010e0ca42e18ef295db2bb44d44d918a922d2a6afc5450a862d7a61cc271062a376c61c84bf062a000c33a83e322ca19642c186c326e6504a61ccddb062a000c1f18c391a5f4ebc9b64b338672265a58ac2eb05e6050c4434a7d85ee0bc238cc2f7110e0bb22eaca7d062a000c38c8b8d1c4a19ec2ea8b151abe0ce4697471994fa09c418a80030cf6006438c85ef283e0e9473d471997f61c643338681232a1fe458a87511abe3a3c19c8b32996f18e480285c6972b2e5419e833715bd2e5659c833915c12c968ca8e55060500b632d87f11ec219ec33193d71a7e00b49cb86a694fb0c549a48a7d162a357c19c8b94962b0cf419b8dc094fb000c18a9349097e17541818b250a22395238ccb151b220ce471b427184e2150418a8a7d2aba1c647854c2b8d2e4f3a38cc0190c1612fc1d684830e3210c41ee80250292221c05f85bb273d29f6138831514fa4d2452b4a7d84e219ec53e8cb70bba39c253ec271062a12fc53e850d128b1a5c5228dfb128929f618a8a7d0bba30aa4a2c54312893c2e9e685dd1dcb15142a38a069ce339c47d7854d14c139c62a5854914b109c673882709db31efc3b0903106cd39566fd8a7927ad29365268b049bf73d7440187691ec64e5ca2745c38b86541c7724b6f980e2d32576c9d1132e0a5c4db4a7994f22ba42fe8aec94f318043028b6e949b2df414b8bc494472dec14b8bbc84e3000c33d832904e117566ed93d71ee214342e4c55b27350c0e67493b3179509c61388a231bf6199c001865b0fb240c4181919505aa2932138c2710baa1f642e1800306b60c546ed8e551dca172453c8bfb097e3fec31c850d187139fe1298a748bab000c1ad87d904e20c546ed85d50c2a39fc8948bfa8bab551477285c90fb242e4a9b82c104e20c5478585d514f217ec5fd84bf0aaa0eb424190551db243141754a798cb629e43f845d58cb637046af8f790c0a17ac5d145c98baa3642138c5c90fb2170c1384e7f8cb6198c6ed921e8b8754bc7be82ea84e3376c001835b062a395471b8ef31dca0b5478b8bfb164a09c425f85c30c7217742888e7e9e2f198c32d9195149b14345264e558cb637046af8ef31dca09c481d45d58baa094c58a4ddb800639548574d5f952e17745bf45c98fb2000c1ad81d10b9238dc1aa8e488b931f6485c83150006376c16e82df2106058486285c90c2a357a6edc2eb1bb60bb26afc0031abe3d9472ac5dd1ae138de2ea8b15128a18046034a23a7a6288a6fdc00313fe17745174ddb8c3236526e0ca730bba2be2489c2dd12251726286867507c636c42e44d9180062a142ee8b40980f14449eb4a8b80062a2c5b04b25a8ae2c943008c06996f376c2a58dc087a719d41e94c69977215345234c2b9ff6584a5ebc0030a8e28ba53ecffb113d170e2e18a7c972b2c1c599c5dd14e92c560018ae90bba29c251ad36922ca519481e83c8928b000ca2d8b648bab000c5b785dd15250c5618a867b1eee17544a283151856196c8438e5517ae28d42eb8a7718d21fe47ba8d90946b0c542ea8e55128a2f5c8438c2b0cb62c5463487f91eea276a4a2c003062a30ac2ea8f171666251433285d7146a) (ReplayFast.packedGroup 6 0x5302495d0b1244a0eac4494917811e1cc49359354919b200c3b493869137087467247f38cf6132e19484aa809319ec1948049005a12ae0e88e56862748d41068c9923ca0bac7198312882b0eac4434049809219ec059867b0652012440288a101ce199c255952f041200b4774893b25f63b1c26587f3249e1052402ce13122e224a20acafb170210523f9c8cd15b1133e19b833d14e5132e5e7821d1cfe2a5a255c6090cf60ca49244445828a04fc45543db8aae02cc10783b318750c4ea608913062644aa1c2c33f24ed0b7e8e1889b029d048601686670cf619f4401876910021ef43fc87c506524894a649451216222841058887070e0e9c3c78d711a1e0d9a08fd4c9028e45548584049809219ec194802d06b635c47844049805a17f4024811f02421f6438a82df2996586a16fc5fd024200b4024811f0cf6199ca2a81f70fb21c5432894cb05be3874255948285bf151454d81fd15e9048608f80490bfa199c016867d0ff21f1471c87d91e2e285c0fe8a02823f0124333867b065200b433e87f90f8a38e40fb94c105d60b7416f8e3d013a014c01a811f1c3a030208fc60d01ba0b3c7c1828c809319ec0168667023e51540fb9483070a4f7c7ae87f905a60ca41c390b10f8a01242ac860b297e2c54090926710f20dd625f8df0824317f46a98c2b163d012633393df1eba1fe432d85790fe60dd43fb85fd0092201426782ff0e2901267ae87f90fbe23dc33393df28aa01242bc85fd1aa61c540908a3503fa2bda1c2c67b005a199c08f945503ee520c32b832927be0e1c8588f5d10061da43fc87df0ea2183472c938511d2303c58a887907b60e1421c8445232205ec128884b0519047e333867b065200b433e811f0ff21f143a887df1c7207dca6484cb1e1607f458288051605132e0168e3903ee532493283870cf611242ac860b297e293458a926710f20f74265411f805a19ec194866717ae15e42fe867d0ff21f143ef8e3924ca07dc1c394832982376c16982dd1c7a021c0cc8f0b1256272408f89ca92570d6c333867d0fee1d144958bf3100a0d545bd492b85f624ac6584bd797ae532278bc54724713c2e555880515513bce129861728793b666ed8b4a97c34aac4d14a238a8a2fd243ac02d0a8634bc84047e58fca2e8a2f9c5ff1605132e511860b097e327421c85f32322185c5e742ff866e0cf457a425796060ce45bd41219eba1fdc3a287f90ea2199c32d82d52a5221d412b8be105fe04842654e8f8caa526c1ed88869d17267c96089be9cb317f472c4e7ba46a18442cd86571c6d39c63ac88489ccf2ba467d8ae49cb351542bc93df1cab07dc1c38dda9c6f50b444e4e278566083a513c33f066e289a509c33f067a284a70fc6012c1900868eb80211c3d38963f38afc9c3f36248f146f3a4ba1bcc1518657038d1ba691a8611286e081c2d083bf0dd1249e07b89269aef15f46bb4d498ca63522346c5110d191abe357916c9acf03ec88d40cf81ee359a066c0cf0199217e709885e9103220485848a1a44a2282111c585044538762a88f5a9c37044c7a34e138afe387a68ac65b1a291c6e336871a9bf7018c80546418a8e56420e4c67103910e7601d839c88fb190423e46298a8618a214ec29d21b5249e02191468f770ab43dd46e782d21b9a066c0cd124d377e2a892709bbb152471346f3a46a1bca449c8931629376e390948922e5370602d912a9af70cf419b89949aa7354c582833916f9354e19e833715ed343e19b8d0f24ca536c5c94d0fa9b6343a69acd35067e0cdc4b54d3f92da0d044cb4d0d94520d0457047e5866e1a5c34a802d1a1a1a348df87e5172d34ee59c833b145134d64b6833b136d220691288809a5f290c58583391705290e19e833715f9286e50d8a4306822c0a50dc33d067e286a687cbbd066e2e5a686cb9d066e2f1251bca3716f60cec5214ccd999a2e0c19d8a48999b0cfc19b8a3c946f0cfc19b8a36998751ec7c84cb79e5a33241f98f2a8b9b19d432b85cd110d328e0b180669903320422380ef0796330a650c05b079130e61c8838f13c130de33a83e30a4a5232607c391071e2e42511ca2316052fcea59834d1a162cfa328c0d701c2075461b425f84be42c2267c65b0af2479c267865097af07dca2a4ba1a44a42c42ea91a6971b058c6f745cd87ca17325bfd21b11a92dbe2a38a6496c73b742554b258a862d92255c2dd104a12ac4434b1f805a1c52584c02d19f1298e5318a3b067e2dfa531c3370676291a0b6c55b02d924a62ab892892eb151c4ba43dd8b060f741d095dc946b150c2a28ac092770f4ca129420875b0eb427648cd8c2e3d8a452c2871149203634093530ff20b04385939d05251b0e00c916507ba221a2e1c5110a3e26ba18ac5430a8e298a138c9750a9a278a016c315000619ec00c8271187209c418a85c3000600b458485250cf60ca469a8d0e8c43149427545e1876650722e1c271062a000c33d80191872170a2ebc1d11c91170e138802d062a000c306955b0cf60ca40e88ddb06b639221f0c82529810ec632a9283218909c613883150d8600b425f91c307620e84001867b0032221ca418205146909c61f08ddf005a2c2449d880d0bc20cdc1388d0d194217fc56a85d7181d0f8618a80030cf6170c25e862107c232dc46694828b871b0c0168b1f04160814001867b0032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3af41fc8ec094473d0c79e841119a1284e02d83c6800f284c11e80069427362c0b18dd293ff11b48a949ef88da0f02445c88b1ca126b6a3783c68be317c47a9499d8062007c0a5499b807200dc00042f380b6017417949799e6e4c0243ac87512f210442018cb292f332f42028f10916331dc4588df9197125a64b48cb907ea32d24b4c3fd2615234e93585e705e5233641282ec91634b141f68cb29117101472548078cba201a43acf211972102c787485fa3ca08346e082f28dfb1bf40b748439156226241cc06b06f614f2404ce1d10d520164a588d911750aae2d58721055655423f9c69327264eec21c941287b7147c1ed47e58a36536c7dd8f5e8e2b150c57346f3944e34ea33fc54316dd199e2a18a2289b71f143d3858d0c96136a2e1c0a1013a0a42269c57923ce395471c442f871e10ba1bac5111aa5083e10780b2862717fc57a42718a8a2e4212fcff71f0a4fca0bdc2050ad101b6709883710bd01aea89957c80930124035806d0a3e26d2036c06b0092097c036851113dd01b6035825f009214347ed89d112f2199c01688cd0cfd01ae024806b0b8601ac12f89a900921434016817b1d6e26b42ff880912d20cfc036417b80d6097c024850d005a26c4331837480d7097c035817b0cce012401682710cfe1fe43fb88030ea23d843b4831309a64b0403391cf1301134ea4a934f0c2a185ca1089a0862701240bd825f04e2199c016867f0ff21d443e283130fca0cf4300871509a61bca3f2c02d133e35ec748431382f601ac12f82710cce00b433f87f90ea2267496089bc84e3097c0bd802d20f61fe43a88aec80d705ec024850d005a097c138831300d6172475b878f18561c523c7c6010bfe266a035c31304e2097c0bd8667009200b44cb896d1a7e18042868eb700d62722189c809009109c612f817b0cce0124286802d062619fc3fc87c50ea22024138874d070e1bce9328e8a84e31724333802d17f609c438a45c9867e0cf44b3427184e20dd68f3838723910c4e12f817b132e2734a3a898282f719ec0bd837506520c4a1bac37504be05ec024802d0cf6368c5ff85fd07b60cfc2a3871487b714444e543758cf60dd410692350de60eac1df888729050dd612f817b0cce0124286802d0b920dd41ed833f0f1e1c542fe93608f1f15049f1897487b7146c4b743758cce44a41ba878f22520dd44b8854507b51e3e19f89488b9325b44e685470bfa0f6e3338d3521010dd62fe85ff13c505ee12f817b0cce00b433f87f90fbe19ec024850d1fb636bc1ba8bff0bfa15e48f38f6f070e07dc6ed83050726151438a833713790dd691a820d29820dd4a41425f8a3e01220bdc049005a05ec12f437582863a3a12fc50d1fb6502c42189cb0cce41ec3fc87df04be389c4e6425f8bfa15e48f38f6f07260e1c0fb8ddb139105ee024850d1fb6502c28c802d16fa52cc1ae93050b923f82090c34523550126024812116a62d1468589b48243012409089d12996270a090c02d0fe601240bd81211486097a090c17b005a199c33e88030ed21fe43d38751009219ec19481210c2248d4495820d19324794449938502620e1c1d48b9d172e152426e412182f604849ad425f805a4af212ecd0b172d0486024817b005a199c33e88010f7a1fe434a83370fca00b4333867d0ff21f1433d832904be04820bdc667009219ec194817b1a5e047c5e28b0b0cf6097443a878f0cc109765e5830306e9047e495811e82f7012433d817b01ce2f2a0bdc0490cf60ca412e8049005a199c33e87f90ea219ec19483750c062ef448e817b22ee212c5c1925b04a2579a1bac02d0cfa1fe43e2825f0c522f1212ec02d0cce19f43fc87c50d2a1a5c12f8bc519f649848df8bbd04ba2eca12fc25f29910126016804906ea26a44bf868310061da41ed909b13250f6e016804906ea26a433d832907b625a419f8805062626c2402c9690bfa3c5a1edc04906ea20e433d8329005a201444589b107b62c0c91c85ff15b226b2445c6830ff21f7c3e285fd0af24df493281f7070e53246ed89af19f626b2402c04906ea26a419b89a686eb00b4402868310061da40248a9b06ea22c444582c5239e20c4818488b805a012454d837511162012458c02d142629c430089fe9117284c6b79276900b00b40248a9b06ea28a46868ae10c023c5a1baca9b009219ec194802d11a6222c33d83750c0229e42ff8ae50f1f20140594375805a19ec1ba892b172a48e405988051abd0dd6016811f06ea0cf458f8b2524710dd601686830ff21f144588ae915ce15e49be92651cce499c0fb83870c161e3c1ba8b14911719ec4458a71067a180491c8bcf112602cc01980310afe21725e7c11f0a862a32469ca9b009219ec1948a8715c2234c0168b1f169e224c01982671672094c7744b1f8c0235b24ffcf1713fd2a6e33d8329005a12ac33d80e715352c0e6af8ad9816612fc9ab4a9b805a2a6c024867b06521a0c3fc87c515b22c0c34a85fd1ae24aaa581cb03164a48e419b8b4096071a0c3fc87df0f8a15e49be926503ee0e1c6ed8d5f24720cdc59f8cfb16792b66a6481f71c723c1a54dc0490cf60ca401688d30d062a6c3fc8b4f0f4e24ac64c91e511262d3409883870752364426e4a9b8af217f433d83290d064df43fc81f70f8a1f7ca6094c924ca04c45a6838709fa3b62526c5e724d6) (ReplayFast.packedGroup 6 0xeb2260c4c11fe512e607984b9280d0c1633d851f060931463028df094d3151c67c4a5d8c2a23e252ccc4522cd1ed600587b50d022ee452c833f14ba2d84001908f1725297619f935b0a3e278a51bc5fb0d2a1fdc4018f610ed21a9c67d83648d031a0400587b5279a00b43f2468180920b6c01686810f6a002c34a85fb0d2617fc5fd8a6920f60bc43fc880302621c2c3b48831906231440c7480d820233e23f2ca6319f11a0600587b50cf62ab434089cd03a21f9428f8baf0a4a394c19480031cf91a063da800b14c6002c3da8c690cc62f0452389cd1b1a04d4a1c86810ff21c2c3d38fbf09b91ed64068a37101a012416d82f10f6a1f6430683a5006632021d2c3a51e351ed64068049000634d43da8794901b2034024800319f24f2c8478f18901b012416d8e25001617ec34985fd17f62ef452e89e70cc6147c1788131101938962a280490c0630e60018cf897bf0e3c5ef482d987220b226dc13109b516be2e985ae9073153c41c406b8a9e01aa0bdc01d02f51b0e16d86c2826700c409941f58b0a07d26d6c20d1cf51ba610686e896173ee48a0485f8a924052165c54f05950e76205839c908714348e4467d806204f42b4459587261652330d2311a5647222f9c15d188d0e9602983a4888b19842f98b0a882b03c47fe43e5888a5782170c3ab02660efc1d5884283eb0b840fa43cb806a0f94285410d821a0a4a151cf031e0a0fe4658400b801648d4037867b07960b6c00592350cae0a8c20a885e8797002c17883cb0042244c71e86110b42119c6ef43cb80160bc43088485040e38f41d2cc2b0d7a0374134406f80de54e2005d41f001501be32b857f0b0229f2005c06f0cf6012416d942d05e204f405995391fb22174aaa800b115501bea0f941d1e3e389401683b7075e0e942869539214e052c0918f910ab641ec99887f709ae3d841ed806f25c60c4a1d2cf1f005a38941d783a5070e1f6432d8663214e04c433e87f9079636b278fd41d0092389433d8f1f07520ef4853814b0a5a04ca78fc67b1f6a5302712c04905b638941788a71829205045389231115538961d580210cf63204a6047e7a4ba22aa189ce250fce0c4a1e5c54107953c662a290289db70b1476d4f17840a443417b4eb584823ad2733d1a706eb399c676406f805a0dd403792388017038405080d701c603949398f8900153c5653a860115613c4681e8ed082a30b140a8422f83de22ac071822e910b02840054357813a38f2005c019013a002a037c06f06ad10d684884348017002c1a388849e1f021c871828e98ff40f463f4f0b8b7a53a2783ca11159202ac5414ed9867e40ea13cc33d04f251848e74ed19f32457275bc37723523bda748d225028e13b41da83a31d1705ec01a4b1b8a8a150c58d48a580aa229273fc51f28192aa65548aac9ccf220449590b105ca388a72cc3370e9d2aa6554868d155539569c0958e99432fdc28989e898ff328463f82f09b47147c6d14e27866e0cfc5004237846e0bea6fcd231239232e441449078cae241a6f8c1fd17ad217e194885e9bb308c497d95ee804f0e4c0134dd3838e0bac10285a89b83082442e4daf9dae3a9c7a0823720f23bfa6d0c115098d2176455885c9b23052446a4d0f9a1e292c19d8b849b17151c5354c5185824dc21e5cc51088e509c07783cb0a7114ae49f852a9aff19748594c9b9936304a6bacb2b17ee02ac5334d299a5235d26b6c593219215dc60a4d3f8a26302269dc52d1b7652da687c33f066e28fa11ac03b04690a7e150829f1da1343646b8d7e9a0f151c4b34cfb85824fd266bc6030d31331e0558c1899831974afe4cbd976a2d748908a549977151c4bd4ae7866e1efc34c87610eae4e123a0cbd3066e2ea20eccae703b2058c3a04cb98746209263bc4e31965134663b84d0996f32dc65c8cbf07fe3c9265cc40b07e23302416c9d7105a2762659c99d142510561df8414967b2cf45bdc355069a2dea59ecb3d06962d2a64dcba504a62cc2645c52d1b763cca5f9cc6b17e6392a63bc339067a2e125c0c9d3066e271226bcb810c2e199a268caff066e2c32232cc0d0c2e302a17fc7a308ca135c3e484d0833f0a440cf86a084af0bfc12b4c3b8cd61a9c683881c98575844146493f985630ec60448c5a9660d2c1a68b3e918324fc46288c098770e341c88bfc98570e3c1c88bf686930d244634c0f9e52331c2058f3297e70fcc7264bd78cba4d922e4c5c91a7d222e4458c6a851755441454a25962a0814105871890db21b46ec47d7944a1f5c51f4bcf85ce31725cbcec91d721a8c7624b9187ca4592282d4f30a092e366db8b8d19cd17c67a685f11de12dbe3c9820d0cae537a592d50305e12c7e884928b0c690ab61569282948719745214b0383fa2c62572c65714e126b602e89ac94474b4473c440795ca288c2098407081a333a4bcccd71e6e4c3c4bc4aed88124b72574c69d29ed01de08c807695cf322c64d8da095cb288c572840908023382572ccd3081e3cfa56cd4951656145c4d24a9b80620f1a53cc4e70d3e167a28dc51d0a362642538c6090b3d288e5118a71080610146734a7199ba102c7a747efa86a1fba521c1fd04fd0bce17980a306f616a24b4c96914e123365218c8c8b53221c46645a79d86059c6e745a58b4a169c2d48f188b4b3af42d28ec894e33c5478f8cba9487)) (q (ReplayFast.packedGroup 6 0x81407c4735809218ce0ab831504d202f4aa3854105b6117407c82050e4207cc93642698286082c16840f982ae0c5405e83bd068a060416f8633097e496c2d585e71b7614b4842826919ce3b5c6b18eff052a00dc11e80f887bb1c842d5825105823f94197434582ae00b46d68345075b150c604434582ae00b474680bd00320d1416d95471e32174c0f08677075a082c5f143ad8cee0b6c63282d0868b00b460e81571d1a36b471280190e2a0d1478c85d30bbe0eb443c83dd18d11c562a18b9e8a1f535c01a4315877a143c18a8fad0d2e0d2c2b787150cff000c83f456f85ea0122287c543165509c62a1827089df06fc84443bd8a821ab4b0f83bc893f1504b0f43bd82ae3f2c58d43158a862bda0abc315077a01240ab43bd985a295a18aca570a8250fc0ab800320f6200c3b48315143a586c52282af113d0c561de96130cfe15e452b8541287e055c001860b0d26198c7de91e703ee0e1c18a80bb052644dca31431594ae30c44048541287e055c001907b0fee3d843fc87df0cc613bc18a849f11b2143c2ad90110d51143e2a095e305e113be2a086931bc6567224fca571862202449e43bd94ae30c433f849f062a17bc2be8e13077a22ea24fca570a8250fc0ab8617202222b2159c06901363ada12dc33f0ed21c4c41841e1974e258456d82b303ee0784536825b166a07f40378c1084b72f44abb81e114da096c60889170cba2f441a583370f7e0eb62778543075a302a12dc1e114da0acc0fb896100dd07860f0825b1669078624f87610e6a07846008adb17a20cdc1628607015609ec1298c14893f54ac5e841e183c2304432e8bd10696245c76c41e1893e2cd415981f717a200840f087fd1816156c5f6952b0a1e40dc3b3449f856607dc56d8bd1066e0abc0fe8761182200846058df70c023052159cbd105662cd47e68ada85670acc536825b97a20d2c4b0952b0a8e1d7c3b38f610f7a07842ad85610ac61aac2b7884b0c2a12bc31c41e197a209ac0f08171066e54ac3b092012afa3004605865f2c3a30520f0d52b0ebe3d843b087510696380c3c886450c92078476c8ee70d5217ac2ae825a85673f444b0849f041f0acc107449f9822127c48bc5fd18290eb62ac8adb028e0eb44298bed0d5e27e448b8fd6893f30445e88c15093e302c0a395e1070e35b477087cc893f30442bc865d1fa22f441a583371bba150c6008f7926ce35fc05e82c10d5e0e1c85e84bf093d3f5e811807919913f4656d8bd1166a3f3615782c50ec21cd47498c1487cb0f940594c19a19a30627e4c34b04f139b602491f29a1b0d345444c73938a3b9c4e9412f8cae04ba638c5470ae500060008d0c9447288c63883ff07ee31ca638ce6d082231c27e3c8ab2c413f0e01690d69f8319ac17d94ad1fb90dae0b382f91fae0daa7dfc20d001517d61aa85f49f7b00b49944eb387f2266a592cbb506962e3a3f3c609269a3acc3f3910f0c71266e4cd807c9447288c63c47e78c124d343f38447041a54da3f3c609014654e42d08b25077e1f9a592c6092a724d3422385810cae16847de8535164a037c2d083b72a22462478d95369f7b3ef4304934d221d3ef6304934d1d6618d4223869d094a14e2759c6091d653eee5538cef14093ace9b98eaf27f1329ea778ca7049209047594ca7994e08fc6474fb995660d2c5524fb597da185c5f74fb3a6d64b342bf93730861127e34d849e9f5f390c11f8e2e9f2748b42834f91867a4f0a7c1c02d00923db633b867b028e0124a6081f705b657841c3947f0a1a19642ba8f6d0d053df604e80a308fd3dde0b38c78996f32dc1f8840b18e13dc61298e9323aa50f260ec54316d5306e1d780b28e5730743958c1a9edf1efc122911c9ecb197c9d64f63876642c2796c9a504a6271262bc3e30cea315a74ac5011f3125364708abf005a395a25bc3ed096d12563768775092a253497b4e6599063a8477d82431991320e6418ca7048e3a5213cc2c504f1320e1228249190532de73283ff18dd32b67348e6f07e631d264ad27f26e5316e8578cb698ab49ac4bc4c538d5a0bc432a868890d306a479681a6800f21a462d800702ca05a462a823f18a5001e0038c95047e32b262dcb8d02ca05a462d4dc5a4d6154c6e24a9b80362a6a7afc9650a96262246bc8d715593d76043810d011d3d6e86588189e83037489a4dc5810e4d5404747f58fea52da6bccd7918e6058c6e24cb580c601a465a4edb85c63f0a463cebd092a3b12456c00321ad0d26aaa80a1115a249448088c706920d2c76d43498692258a2f9cfed00b208242f995149e7b40d4812828e9e6f0b1413f43e587660f942cc45f38afe19e443585f300693cb60dc90889cf719e473d466185c64192170d1c90cc20b82794c3a9077a21aa792c3871afd3c86559833f142136460a08d9091bb197446e4f1f8a86303278cc54315a11a3e33985270d1d363e2a18aaa85ff197417f48d795560e4455340018002235c13a8d8e9e07261c1c98988911b36ec296888c9cf70b8ca554cf582be06fc8ef488d8a5633d2277c5451801009e32e8549004d0516497888d077605142774e258a862f1a5efc58921da0e4c5ef4c2b83e230aa50ec543143937c6050809d051d33ee09e82de990303b4077862497cb2f94af543c7878e284ca254c698652289205cc55901724cda1d6c559028e) (q (ReplayFast.packedGroup 6 0x233a0f2cd391c5a0cb40dc81bf1d8a3af421d84af119a0c6c6e783bd1d7e08d475d8c8d0b4e058c6c284e3037a3ae40f280ef073612dc0cd880e896f2674901443b846a3aec0068158877b1134863439b8d463b22196c1e5211238b218dce2d22c6079600682351d76056464681e50633104476341e58632060469c800d046a3aec0ac8c8d006e3ac40f28e87194a43cc84e893283cb0c640c08d39001a08d475d8159191a3ac402e831b1d7e028c1bd86670d8e416c06781e51d590c6e18c81811a72003411a8ebb02b2323401b844d090e0b9a0f2c1e50e310c660e88e2c85cf03ec62280ae846b003411a83eb080a023c64642359a72114c1c384af1c5a08d418c902705cd0c66716829d08a603ec18c826b14b10c66716829d08a603ec18c8181188a447a18cd3a11c590b9e75c809f0142028c7008ead08f60cb44764235846a32347588d390e2a114c36a879f0fda230c79d826b04de3a1c1de8ec8846b34e411a804f009a3a1c6c28ec70b16042c229804305ce0c6475e877108460e7c26a8ec2863338b436a911f062306040c183191c010b9e229804306e20e6c3b687750d610a76246848b1d92228c7624235801a3e220abc4530dad049e0438d388217003404740f580323b1a006c29d02ae3b040068ebb01ea150c646954f0d8a1dd4376876b0d623af427f8dcf1b32380429a90491d7d03d62a1800d1d76055c7608c8d01ea3af406f80db01ba38b44248d3908a612da07ac4f109fe169a006c1571d82003406984891d7a13fc07a831b02163ae4319841d13a9042e11a86550c66037c06d80dd01ae3234716884910a234e4758892d006e464c135826f04c63ab207ac1571d8200342448ebd09fe13c4761810b191a169c07a400d801a408c716410b8a1a08d432a80d700a2042c284837910d6401a085c2350caa0c4409584ff291903d6716863301be036c06e88491a723b3436286ed01ea373c6cc906b1c0103d611a83110256450a006c63301be037406b8eb90e6a34e4716810b10a23234758829b001a3b0c07a81af036638046e784ff1d7a049c76686c50eea560c29a8ebe824f05a48b58d8481eb323401b8063012a08d431980f50f0e1b743628ca51d9a05a41738d84801b3ae406b80df01ba38b44288eb105361cd469c810b191a00dc0318095046a18cc07a84f109ea3af46e781b3001a1b8c36e81630efe32946c2958303ce049c45f8ebe856f403c7614235846a1cd469c42358a86323415b8ec3053a055c76082351d7610ec2d3895309fe3af221dc43b01ae037c14e80dd1c5a21447588543191a18cc28042358876035c06f829d01ba38b44288eb10a86323431982350a03202463e42358876035c06f829d01ba38b44288543191a0adc76181571d82169c0b48d850246140427f903d120a08d475e443b853a055c760844910610ade2a187351a72055c760843b1d7a122414e80df01ba035c6468e2d10a23ac444f82b6896f055c76080f5096e1e7c82886b0846b3ac47438235213a230a44fc449053a1cd469c81571d8220c62268ebf08a6569c75d4735820a38b221dc4f1053b055c76080df01b60374762848b1c5a042c4248111191a34e4758829d056f18cc0ab8ec101ea42d4333429d853a3af406d80dd01be055c7608e2d109234e4224844d26d63afa14ec0db01ba037c7628e2d109234e421d8ebf0e6a036c06e80df02ae3b0471688491a7202540858c8d00c604447588633106209ac13a826f1d0e3ab415b8ec90abe0a72418c0db01ba037c0ab8ec11c5a212469c810b191a122c31980f5188a1fb221dc1571d8238b40888eb101b6037406f88491a72042c646848b06ee11344188deb0da21dac21d483181ba2026135827504de3a1c8cf8eac8e6b055c76080df0892114ca008eba8e2b1b243334235991a329411a8e868ccf3c4c7654665881a3b1a319c1571d823b1c2088c8d0a87042c716427984f2323226bc40b1d8d0f7663e88c304d609bc74383bd856e3ab21d6c5351c0109e675e827187fe3b1a0abc1131c59048627a8dce81f344bca12402381f2008c17a804904e2055ca228e2481f3048407c827904a6008c8cd82c5075a008c17a80491e310eb6138860b293e055a13cc02305ea01241388157288a3c7a090c15700460bd40248271288a1c52011c02304e21504a1f80491839008e801815704e203e40118003075a1c542a080b91e3209e41298f1e804709c40ab8541004602e690d860b0166384c60d84bf18c602e42c08fc705ee05f4a5292ae80470f7401180f9077a3c7c83d85431006135c5e2402381f2008c1d6866320f64edc40186650242135e3b482ae875b1c541a58e24804703e4011871504a609e2011c0f90cc641ec9db88030046199213cc0f90d2638941d681fd04f10f7634b8f1907ba423c6c742719dde28d426b8e8d01f20b143198d5f000641ec4018769212e09c2319c4d70ade3a3226bc0f9146a150426b81fd08ee2fc226bc0f91dde28d4162866704e23a4c39c8765212d0f762a18a9c877b150c5ce4345897e33ea18ac80526e904862a18b9a81f30ef418a834501f204847778e8d02ae15041388a1924360d2c86b84d704d30b6c2428706824303e477783bd1d1a0c541a286971abe048413840f98e6a150c1de863316d638940ab8315017a1a5caa38ee323e61c5413482d507ba) (ReplayFast.packedGroup 6 0x4640da895f052a0e6a0e6cc8d03560dec251920283570fac00684f11d86103c760846129e500f60078d850306046c36286c70dfe416c0ba800f1b0a060c00681b1035e3b1475c84a510b2213401e419186f601442138e4482775614a188eea81b3108c04740d3991a553c36390190275033e0488c8c81973eac646403d9d5a033c75840139d82323420788cd09f23b0a007c1a3001a12f41f580d301b23aec01e80130302003c22484631a72010c07a8c8d08421f8c75e8dcf019602bc36a86d10de212546cc8117875a3b12065c4bd01a6068c1f580130302003c224803d08c634e406c8ebb008603d464684211d7a3a5c761800d0fc6373c06592951c5a1dec0c88fa104dd03d676680f72289003e069803d01ea34e400980d91d7612f400781a31c5a06440cd8117212238041f581a3191a10cc76686c50a7213fc376832c822f44dc74b8fb3125a06aa07ac117002700f4069800d0026118c35e4013801a073407a801283573c0c4c540f5897a00c4069803d093612fc223401380e6003c0098d95128d004e7638d39097a0fac0d18ecd0d8e1c5c07b80d91d76010c007814b00b23a1c4b2858b040608040558013259500f606c8ebb097a0fac007800d1d7e03d409187e3191a3b1c01e814b00a601641648d38807b036475d800d01ea1f8c646803d1d7e12f41f581a30302045c69c8ecd01ee113c8a240f59b9e3afc06c8ebb097a0fac76380f51d8606ac029804d00b234e464682c99d0e251c2c592c881eb036475d80d3097a0fac0d18e97083e323475e848f03ca560c8688d390ef624b44a38fa101ea41520d5cdcf1d7e034c25e83eb034606ac2108ebd2b061dec7d08d991c020b240c88e2c8593068c25e83eb01a6108475e95830ef63e846cc8e01001e293a0d5cdcf1d7e036475d84bd07d6003c0d18c8d007a06ac0eb86c50dda36645278e0083af32340d180811d9a24b44a390551a7106ae06c8ebb034606044938d39022f066471640d981a612f41f581a3084e10646468ebd01b2373c7578ebf03ca560c69c877b08de3e8407ac19504dd036600686df1c59034e00781171d76016c0d58ec51c5a034c09181d7220206440cd914f1d2a22fc29e40d381ea373c06c80d3097a10d471640d3897a3b0408b8ebb1c5a150c1f581a301a6032c246848909620a747648ebd1d621074763892d191a3d5c36386cd20b61d0c1ee82c9201234e22a1c1ab1d8a06fc08b8ebb1d8212f40d1800d083a12a47638c8d003203fc0798295240a45ac70043538eea1bb41e8801102a5073e76181bd8ace3b020d5cec101b2159c761411781b23b0c76080d51c5a42440068e2d037e3b046468543039d03667168ec1097a0fac00781a3001a06ac75d805b0852106c6468ebd037a3e040a581d71d8a045c6e780d925ed06f676380191d82323407f81a30302066469c80371d9a1b1c82d80af2346112475f837b112618f20d5c1ab212232320d5c1a3001a018c07f954f0d8a1bb437f85431f02073c76281ab037606e40de848b1b9e380475c811d2066404c1a981768a87068c0c081990a8512f647084bc8a87452469c4501a03e3b1a25ec4bd001e14b225ecec3001e1a446dd443b84e2079206ac5671d89003e0078ec301aa3b0400685671c5a3d1c762432d9b32373a007c525001d07367cb8c8c801f0354760800f08920cb2007c0d51d82138c75d800f099a068c0069505191a00f4aa786c50d8e1bb43b781cd07323af400884f109f23b142af81531b9d003e00683ed080a3af40078c8c865b138c75d8453065909d6aa7844b06e63f3c36340d5801a035421d827529e63a6213ac275096f14948e4443b88763b0c06a800d09361494263443b908609d6757827487371cec716427584ea3b1c2138c8d07d603540068da51d7a139475f81a32b061dfc3678f5707350cb671686db1a710c6e3d7852284eb03540068da509c6131c2508ec70d22171c2d2802d03c109be6cc8e0083cb1e7476640d59c5a44a42aa80d508c2386c29b40d5912232340d18ebb226e3b1c49680d4834738b418d8c8d0346003436f85a6834738b40e8826f1c5a0794760831b191a3b1c0d1840b07fe3aec75e8dd109f215643058dcf02c6361427191f50a59068e13781811c5a079476081a31a720c6c646803701ee09d41968dd10892156405786d50d92199c1cdd1371d610cb67648ec7063607947608e2d0b8e169455d892d204e3ae43518e1b1d8909d60d18d390636323401b80f703ca3b04716862f09423ac440c866708924512137c1a31a720c6c646803703ca3b04716800d07d6107c2128ec7003212f4196862f00f63ac44968eb90536464c135826f04ea3ab4a978e86865b079476084bf1d763af476383eb0302068c69c831b191a00dc07b8ec9190e1ddc3bf905b0d9e02bc0568ecb089e09ac4a18ebf1f6634849b9431b83ca3b048b08e2d063642446c2431b9d8638b40b295b11b9d068e716831b033236140d18c8d02c6373c0f28edf1d81068e716831b032606646c2819d03ca3b04398842b1d8605940d18dce863738b400681cf010e323471681bb1b9e058c3968d8483cb38b40e881e51c5a00340cc8d85063632340b186df1b9d0c6e04381e4846b213431c41e5846a3aec18d8dcf065a0384077843b191a169c0b18d8500b6138c0f283790836284c7d283e90afa)))) (q (q (ReplayFast.packedGroup 6 0x3c6c2803d1d76011c00981a3001a01ec69c807f0936118c6e888191d7a0fac2158069191a3b1c03b829501a23b2499085a5190e125c0c6917b019202ba068c463093618ac31394b52706111a057cc8d034641443bf87790d9e03f40408eb1114a250a03bc01300fe126c03d8d3908c620641f58dd11d7a00f475d80a3001e36140d1800d04da229c8758ec5118e38046e7811b00ed01fe03f8ec080c703b47608c8d01fe018c00680af1d7206cca45829d10aa42dc75640af857a08d203fc03d1d76068c05786c52a9e01fc64640af807a3aec00987750dda1ac475e84f1019e3b1203fc12700f7004c0078d8500f64584188801080f7029401e8ebb0026068c64680f700f613c476280cf1f421b2c280407b991a00f475d8013001e36140d18ebd24aa266c36287750dda449c06888c71aaa048203bd2f70dee1dfc893403d802601fc03d8d388027003c0098d3900ee012c07a803d1d76119c20e80ae807b04ec0c08077007a38040698ec5001e361408d80131a723b0c0d18eeb0dca1bb475180fb1b9d04ee0098d3900ee012c0698ec51d8600340608463037903d60098d3900ee012c761800f1b0a003475e80f50182112423184671d823aec35896012afd03d60698ec51d863af40078d85007a380408d80131a72068c0c0813b00fe3aea03bc0d31d8a004c69c8ec30872323407a807701fa3b047588e2d08c6310c4528ebd07fa06140ce9136830b003c6c281a308de1ed475d84d50636561207dcf671c59034e0098d3901f6034c05e800d1c5a1d6413640d3801e361476180131a7203ec2338ebb09aa011c2318ec10802112401e8e010236068c00680d3017e060477586eb0ee60e7c2c49169001e004c69c80fb08ce3aec0068d85007a380408d844908c63b0406980bf0302068c7618eeb008e100426a86eb0ee60e641b780a31629034e0078d851d86068c02580d281f703ec00f942681f703ec75d800f1b0a00f4700811b002634e476181a3001a03040c08eeb0dca1bfc716819d1432566c0ba81ad035e373c75c831721f503ee009807f1a7100f60e6803d039d01de64680ff01e900f6006803d03024c7c716403d8a66003c414800d002634e42318ec31b0a00f496d846f27123aec3da84d52c3e299a01ec0131a72064c71640139c5a3b0c05181a300ee32340098ebd07fa3b3401e843900ee06ac0e64013887201dc0d58ec5191a3b0c1d680f7001e36140c186e70362004c75d407780ee03ec085c421021503ee03b84a3001e361476080110302060c7008f8f1b9e073407d848b040103560068faa80ef3af403b8ec3001e36140d1800d0116014475d84eb110501de75e8ec3001e36140d183eb01aa12bc0c88ebb1d8e135403b8dcf1c363b14ac287770ef640643d885cb0a463804001916e80ef3af41b8800f1b0a135401f81a3184a04640e08185252a034403b418589aa00fc3bb876f20320e64775854508aa06147e941c19d463e8cac240d59d86003c6c28ec10022060c700853501a906ae64680f701eb3b0c75f81bd1d86003c6c28c8d0072068c006849b01ea131c1f5807d0d8a1dd47578ec31d7656149b58ebc81eb003c6c2803903460034224846308c234e475d840901ea06040c18e2d263e38020abc409026f13544eb40cb826e3802057c37b1bd1004676080fb001e361401f81a3015e3b0c0658ebb0802135488f81570daa004414c40cb815e3b0c760800f1b0a00fc0658ebf089a121c33282e6819702bc7618ec101aa38b40d58013001a032c0d8c0a303463b3429a803d807a38020d5c0af1d863b0407d800f1b0a00fc05281a31d7a0fd424482e70892113475f80a31c5a06ac29785351c0213a40d88c8d007a3aca0d8c37b0fce43720d5cec1022f035476140af9d82003c6c2803f022e02bc75e81ab201e3aea0d5c489035502be07d800f1b0a00fc0d1842309e213e47628dcf019e0464377905b2032447c05781391d7611242668051222906ae22983ed05cd045e760800f1b0a00fc0d18c8d22923aec08b80f5089a01ec75f41179d820c6464640cf801e36140d184f92b0e373a03fc00d08ce4624051837b144a484a03dc0a30346003404a807f07d6106c21484251d7a323465a8ec11d8e03fc76684890d8a1dd41e883d70022169408b84a71b9e13d47628e2d00f643aa03fc00f1b0a068c03f801309e213e47628dcf036a35547d086cb1d9a403c646407f80fe3b0424d8461103238b203fc07f0356323203fc0fb019e3af4244800f1b0a00fc0d1929d00fa40e4362877507a2004408b8dcf09ea3b14716807f1c0206c4943407f9d7a033c07d81a3001e361401f807d09121b143ba83d10022045c6e781c109ea3b1403480950146003410184a701e601ee03d829500fe3ae2101cebd0912068c0078d85007e03ec03e86c500d2025476482031d720aa403f42038346003c6c2803f01f601f436490271d62157c942411783464a747d08d9925ee045a0e6c5351d8906ae0068090819f12bc75e83f5056e2332009c3eb001a004c0d580ce80270fac0068ec5002602440e6401387d60dec251800d040614cc00984c71d81004e00684af0916004c6e784b5040238b469c81932311004e1f5800f09f2004c27480510785080e1f584a3001a11842338ec11a7203ec24582011b9e02440094201812a003c6c281a3001a) (ReplayFast.packedGroup 6 0x3209cc527274503d62be8799010203d41d488ce826f064c738412f9ce639ac1f98c78824f05040a48dc10bc104862bc8d7e82331124340411785d20092085c5af0eba367a07ec6171136207c9a740fb81f614846fe40fb92f6295428b8a6681eb54ec2cd40eda72218d206cc2531f9103563008cf881a719a495a40d18afe167a067c66918e5032e4f495bd12f50326083863a815f0f8c624400d843a0032042cc330691020e2f38f5c81031e646dc8d0300ba445203fc34b115901ee2bd861700f501f619e82c5069a4ad203dc60104a60b542fa4047807a5074a9c941f0c120edc023807b00fa251c520815d045d01f603d80472a721604a0f941d007a01f41a394e90616021203ec047288e002ca0f81e1007a130c03e80e301ca258c31286170b7d01f6a0f9539098601ec01e941d076e011c329865711560574192807d109a167203ed447007a5074a0f95390986195c03d865302ba0c941a1800b03c219a42f08023008e0e1c1ef9537268252f464c855b095a143409886a90b7e206c6d5846480f700f402395390b02507c1188947288e0ca2023c00b288e2b74a0f81e10cd2185c5598ee7154900f6023941d2a7210741db84290cae36c401e8da7115500f60238609005200f203bc0e301ca1892031d0e11d01013e0f091f32bbe3c22025d1f31c91011e87f83d3009e3e24871810f275501164fd8c0d026a29ba01ec5a10b360edc0ac80d7115500e6462851300cd004e7d78e62802303840e2812f0069003e06e82b12c11003600681a3001e36140098ebf1c5a00440228c8d0072011c1f5803d1d7610641bc8ec11d8e03fc00c807d0d8e40640258449089a34e49098dcb0302067402b821b1c02046c09c84cd0792081c287404b83460114646804707d6003c6c28039002200f475d84191d8203fc03e86cf0f42004c84a8ebe807b00f4761804707d6003c6c28045191a00e471680131d7e068c1b984d504ea3b04763839d1d0e012c3638ecd0102075c69c892d00aa02ba025c00f1b0a00f476184d50346011464680131d7e0dcc023803907d63b1c1ce8e871c5a00343b79019073211242278d39271206040c980771dd500f602383eb008a323400880131d7e068c20f841b1d8200f475d4047808a32340238ebb09ae018c76280471d76003c6c28045191a00e40088e2d034601ec0678fa10d96553ca868ecd1d8203f469c8dd11d6211cc025407b808e3aec0078d8503463b0c275813680c7011c75d8045191a00440078d85034613c476184eb02ad012e89681d6808f0114646801100263afc0078d85001a3b1c0238ec1093a018c6e791191a7203dc02584131d8613c47628491036a033c10086ef1c021c04943404b801e361408c8ec70032011464681a31d9a1b14376815302aa3664aff81b505ea380475c8ec5107e03240254063802212747638019001e36140228c8d007238b40098ebf0136068c00681bb09fe01ec8758ec5052a12440318eb9036e2e5c0418eb1125a03f46fd4063802212747638019008a38b4009800d220621644269251009724b455e40478022011c6e784ff09f2045a023c1a3008a32347638411001e361401c80ff00fa1b1437686c9095e006400883791c5a00346aa8d99036a380476284a92a66018c39d4045802203540258ec3008a3b040098ebf001e361475d804708021354723404b8022003406c40458216004671680131d7e003c6c281a31d7a123c022804b0302004403f8f7b1d764584761913f09aa4a543bb8ec70d2240644f88eeb000637d203fcebd191a09c40078d850072012c0c080131d7e3af41bb8e2d034607943918d392032064c065401180fe012c7168181002234e40ce819307d6233435c808880ff012c7168181002234e4760804501a203fc03f40d180263afc75e95830efe1b3c0258e2d0302004469c8045001e36140d1950d00ff3d9c646404b9c5a00347c680458096004c75f8ebd008a1bbc3c48ef680d312b4a9a404580263afc75e8dcf00960344ac183eb06ee123c03f800f1b0a0464034809b03460034b0392f71b3257fc17a8ec51c023ae48738e87008a032421e878b0d66077483a8eac8193003404f884500260322068c00f1b0a04640098ebf06ee123c0d1800d0eee1dec3c48fa1087a581c97b8d992bfe0bd47628e011d72027c42280c9a0ea494203fcdcf1d7a004c75f800f1b0a068c646803904f20344ac1403daa9e03fc01e404b801e36146e780131d7e3af424781a3089201fc76080c91d76113c69c804b191a4954023912701a31dec3bf8fa10d9e0c346aa404b801e361408c80131d7e123c71681a30096040c10d8f950302380476181ad07de3bac1a986e48193373c03f8ec108923af400680c91a720344646842729e63b140da8e2d01a232347c38ec3001e36140098ebf0346355437b877f2b060fec76340d180263afc0d1843a8193373c03f8ec10892004c75f8ebd091e38b40078d85034611bc8258193033a38040d680c91d623dec646803901fa0344761842510321284b0f85c71d8e02cc35740d187fa01f41a986c4819311bc02b80af851244b203fc44900263afc716844d089634e475d80571b96086c0c08e01035a003c6c2811900fe1bbc380817480ff06b40078d850346355203dc41307fe3b0c27c8ebc80ef046c700403d8d9e1e8463d40139c5a)) (q (ReplayFast.packedGroup 6 0x9d613c85fd005a3efc4df907b10061da4a9589cc817309e42fe8695005a02e46d68275137d02e60d8814504f217f414485590cf602e44cf42898bfe17f43c78fbf13c509e60d882790f8a00b414a85790b1a0e1c14490b100450a260d887df04f21f14331802d05120a5426985790b1a0e1c32d87bf21620a6434689bd066e272a14cc9bb066e272214ac02d04f206c43e285790b1a0e1c32d8295053234d43df42998a8e25aa14ac6631a6a18a44a4897312da210c478428983621f1401682790af216341c381450cb60a2433d89952162265c69188f084f306c40a2867b0cb609e441a899f052a055c01187bf1af6265a14ac1b1028a09e432d82899a0e17243df42799f7e26fc7df81b1005a196c13c87bf066e273213ccfbf0d2e09d684789cc8363198c0169346828b012432d82751c3e09ac0c887f71ec2051413892e312d905160c8865b0c0209d419c87bf0fee3d842a280230a821f7c3a8921b0fe609e4300867b02ae27cc4f1906d028a273428681b084f300b40a382ca84eb196c70f87df0c02198c016867b009206443fb8f61107a25ac13a86290f7e26f43f9815713823db44df4275867a26da138c663005a4d1c2ad802d0cf61f7c13882750b92198c840894900461514683896b12ee3a644b88253087233c48c8897484eb17f43c786010aa238744cf89a1269233c42968c6084e317242ad8663005a15ec30b907b04e21ffc3c786010faa15444ca85ad0a720d741e6917523be264a138c6632726420421c8e990045096e1028292801f003c4ee413b866e423a007c25b0d5a04ec30a800f0c1a09c40ba865d0bfa185c4ed91050c6a14344e384af186a527c4b74271801e04ec30b924b13b5003e09d861504b61ab4423827102ea18240074271933201ec0fe89c71372036630080d8801f4e5431b861713b64e4485c95370cde15f4007413b84e2271c4dc834b02ea17f432e813b1db225ba09dc13b0c1a527c12d413b80f609c409d899902ea271c1628f71137109c612d807b04e226644e3807d200626aa138d24b13b619a44e38ee71371096e12d89df005a01ec83d87f901661f143ef817524ca57cc2fe85791f7a0e1c4cc81f71bb642c4416425b92de277c016825b138e41ec33188030ed209c484b89b884e3271c19f802d058a26647df81750bfa2522136c66326bd06ce2968f5080f7260c03d89910092000c0d9908f130101ee13689870a8a01ea136c6ad1f96096a03dc98304b606cc03d898b0cba261c136860311ba263440d900312fe4f1498c934f0582156c30a863907b24dcca51426d80f6262c4c381b319e6511c0d6425b80f6262c32e896504b63d7c136900312fe260c4c785fd224109b612d8f5f036601ec4c589910092000c67c85fd131d096e12d81ad04da01ec4c585db20f6200c3b489832a562602136c1391321096e12d826d13220c9c4c1897f12ca01ec4c5865d24d2261c301834d1db109b613681b300f6262c024800319f2180c894898684b709c44c880490006096a138c5250d21096e136852500920b6c12d426d8a4a25942a68ffb130d096e83d87f90cc606cc03d898b106642049e0860312fa261c4978dd28367260c19b898080f7096c35690f70c12364c0d6807b0f3216642bf8b1f036608d203dc38704ea15f44c6898f0c2e195c136825b04e21434011898900f613743d290031ec225fc9a7898280f7096c09890030f2625fc4c0807b12f906ce0d9825a84eb096c33886ad0c121ad42cd4271a746096a136c13904b720cc12d826d0a3606b4137c1271d3909b64c891bd0ff2096c4c8865b10663efc0ab826f12c9096e4c8825b1b8e008c4c8898704da3efc4be426d9322181c9eb83391301096e12d89911b8e46f43fc865b04da02cc4b28fbf04df25f470f898e84db0ebc25f803d086d096e4c88dc7237a1ffc3ea86630a5a4d241d7898d005a318c25f803d086215d44c783cd0c2e16b211ac1d1046332dc097422fab4617ca09bc1b9026d01f6335807c828b155c0a2421b805219f2101c5571d2108062c28c4082f700ac0bd41e58cea0f2a0eec2db1d1d075e19b8b88839f0c1465041cd842237020e0c33b0e9d06f628f8d3e83770fac56c41b1867a3e9c1a582531dea156caa18171117214ea03dc33900f506b60d881ab15323f7c5538337036e05d40dd8ab5035a07dc55b8ddd157906ee0d59445036106b60d881ab288a06dc0d881ab06fa2a245538175035a2ad43018545157a527c3068a77067a1a643ab92c1153106de0d581b103671ab4304922e835b06c40d5865d0cbe05d455b8881035a24aa0d8c1b3151206c41be81aa83672a9c50281ab0cd60d340db8ab70ce2149c0d98fbb270e3b642ad87630c8a3e4a0dbcaa7140a151c32f9121036706cc0d586ad1dc62ad42ff8abc836729dc3008abc836328140d581b3156e06c419382e9130a074409a8aa71a1a0d6c6b941b3835606b40d8c1d1129906b617494490d3a34220d5c985157e2a9c6858a9883470b9427b419d83ee096a0c8c00320f505d65c58baf06960cdc0ba8be90cfe21e20bacbaf066e0d2c35681751a122f7424f9047030b587c2a8851482eb2ebc55c8b13055e1d843a8817520062d5a0bad2c117cd05661f585d900f2364c64b41578c120f920aac3b90aaa33da0a9d1cf067a4c243b0413b93b207f44cc400d9bb2) (q (ReplayFast.packedGroup 6 0x1a400880490aae51248f9808900a2184c05e885310d24564993925a8113155ca24806301650146008835b0aae512419495e10302018c13583c501164f1c02888691a9e30bc652886d208632c2034c5572892012419495e1070e45bc00f8edd07560de472a80690352432c8ac8819037202241b0813710f101a605281930e62352c00789e913ee151432e84b31702117a025c35b0095018e2928063040a37e2031c4b7076a0e8c474887111d2018c00889290a4a44a419486710d121a6c15440638a4a05240ee82ea8023018c16d82c9002212dc33c8f990a4a3c44874815d24622322008c01100c60b2416d86791e2242c400882c9056e01a40e886af1cad01a633c82db0592018c0088f11022d0046031820b002203a40348e7b05d2018a034c2db24da19e4031806901d200440ae83250aaa04bc01484ed120e070c83486131bae3cf2097c15d05b604fc61e40e980d2184c2aa82db11aa3df489b8df080d3004416d894b0cf2018c16483c50a9e13b40a0860d120a0ba40708df1204a0c72008c54f05b6004407484ec802319e40318f9905924f1c03482db0b7a49b44a583c5002203a69188d908023018c9e3822b05b60bb41858d49002224346e1886e80d319e40318f9905924f1c16d926d00d2252c7cf85612681018e031892900c603a429282db025e139c22d83a324da06ac099858506ad06ae89482c905b619e4936860d056104be03180e9225219e434f82a881d3149489482c905b619e4a3481c50c4249b4a3f869f076a06bc2e188d50561022e49095e080c70b6c178860d00c501a68ab8ff90b82161a031c2db038e170c33c806900c63fe4412406380d2170c412808b00c619e416d926d00d206ac2c281f1209a11648848291051a138423c90b12c1d022e031867905b60c9403485c30a12142c27081cb0d4220940f890252b4901a616d926d00c6022c0d582c9056e19e42c183810a1607bc1928069216207443578e831c5239ac71d812f1ce6167407441ef85b649b42c180331ad506ae2e182db0cf2138c2848c9f06f254cc099d26d100a239c09940638b860b2415b82db0cf205740af82cb09c6016c045926d207a20141e2803503e207bc39082910e0a11bc35781ab2a66018a0d5c7eb0b3a06aa165d0b10cf20aa42aa8f9b0e990aa615483a485930b6c3c982db24da184410685c31b110ade193868e8563161c76882a9803a30aa086c88b17e63d043f7408b8e62043404541c5874618820d7c1af055214948789177003607140d781330cf20b8c88882f0838b00c40ae80290266198433c8a8b038a0ac407982a9035e14948788529084a0b8c30985310a6a11fca608dd70c463b42158c2a9035e149487884250cf20574099866115160ac430980b50a6a4b92158c1af026619e400d9111055214a4a6042a982ba43a46a281af808e00c400d80290b2e2262099c13302ba19e40d790e905c60aa41748c46855304cc0ae8679035e43a40238eda85432acc76c8a10835f04cc292867902ba2a2c1508529008e008c212850d0ab604c4171802f070e0aa41928f0b056218e41608fd50d2a008c2b688610f722f1c3fd81ae8563345401192411a1e298c3ca800326ed0aa60e5915b204a0af431c42a18266109433c815d15160b8c018801b05d2240c73d91dd241216f40e590250c7104ce01881330282284a14fce7d1eee372214ec2e30b8239ea099c01b02ba0b8c01886790266240c73d8c5d044d04ce171829d282e04ca14ec3272175077e00c852d1b7600fa0d7c0030d05060e2bb85d318a10306ad792ff051902fe05f90f9018105ce6948aed18b104de8f982a2823b0d1c03d411baa562ee203bc13703263ea201fcf2305ea027c050809d014638647788d63007e37bc18583091dae3ccca7281df035e04746db811b03060c8c0b985f10e061c7403b85a324f90476791803f1bde0284778830b06120a7c04f94e5013a358c17a82e91dae3a9c6d7881512a900fe04e8d6301423bc404f8e191e460bd494086ef0e5200fc6db811d060e3ccca7282a112aa0ba4753411d813e386494086f5202e02847788ed7201a0ba46d7403f85ea027c70c92810dea405c377905b023a028c7a6809d1ac602847788f23030600fc6b38dcd1e9e53941838ed71fe249f41bb83730b463d2c7bf8f42852b1834a4f40f581ea183414a89bf138617f44db865d04e2400c0338ed9293e25aa07ac9b7052a26fc4ca860500f6197407a82711af60b1414e89a7278a149c011429da00609c214ac29504e20a6695c941f05ca317214ac2951376182c138855123e90a564e082950c2e270a14ac271052a12cca23800e852b270433480f50a1a09c4294800f052a156c352870d10750a5607a82710a52003c2a2844913820a5421c84570fce26fa14ac0f504e2149c4de8529001e528c4b58d3510be17fc4e140f581ea09c414a81d11fd6019c1ad8e62852b0a544ca807b01ea09c47f589b700ce0d6c1628efb2172422473142958aa6587c13842898a4a2f9207ac0f504e201ec1448b0b0a4a26fc2e9910513810a2603d80f504e2003c2ec938f138103d613c89bf04e220f4338807b288e003c2ec8609200603d44e0427980f609c435685df142909d6af9807a84e3271405c89c2828b180c3e285490726136c68840b9817206c40a2802d04ea265413892d7132d) (ReplayFast.packedGroup 6 0x15f4a0f85c5006200b404d8099205a1f9c776409380620124066818d0126040c3fc81908207016404b809901d31d443c888f2812700c40248677012615f42f78f290cb1033604d80990bf102560c8919911ed016604a81f70062246c02c87f90fbe23dc005890e812b025443380310cf6024c48d802d019a243c0058fbf01660824108952f10ba05f4706405980b22102066ce390f3623da04ac031019a243c0058fbf03ee22dc1a0854701d200c432d809501324e2a066c031012e025402482db03221fe43858103019a07dc17881310a8e061a081c031009206443fc870b012e025434a869303150336018804903221fe43a887c5112a177404b80990b1e1934471833b06690166018851f1eea1a0c00188d08063025c04a80cd0062016445b83410a8e062c38787130fba040c48d40e98c02246a02cc0cd00b200c404b8099232e1c2483087911169016601891970e221d9c074805911124e1c01840e980620cfc04b809501320b14074827b0d26062c3888767213503a639c8765213500c601880e910cd01668018058820b197466b40e990c655e407440cd812e026408680cd11f6246c3c887550e22465a066c10d00b2025c04c81170d5a0334471833b0666579c8018104819b151c04b80990f2203342ff8ee311d5045e086809b01321d4c3aa87dd0e2223dc2fc818d2496465c487410d8062026c04c887d01d21d4c3ee88f70bf221cc925818c82031e4447d40e98062025c04c88630f22219a066c09b01320cfc8cb870f0e261f7408040318062016649180970132043447f403180b20c9c02c8031012e026c04a8d510232384202cc031052a025c04d809506b6016406688b511960cf41a68e151aae309c0cb809b01321ab48d8944511e62fec47588fb0af215148ec40cd852a00c402c835b012e026c04a834b1c2a355c0c98e5c80b3025c45b88e311a20ce41aa90710eae208ca098fdc80630a5404b80e90ab6045c01888b711c6234419c907121263da2018c11706b6033407485350ab60a5404b809500b200c41a58d1f050a527a02cc0970132016445a4117819a03a429a86730126025c04a942f027a0c9c16d837d1a3a49fc41b8282819b03a429a80970132033408b83271c0d045e471809701320d6c46883551c1103360748535052a033445a80970132223c1628df309de3812066c55b012e0264a6a834b0cd219ac704835b03960d7c15c8e071bfe0c240668dbc81d30a5404b809901d222dc45a810daaf21e42074c117031a03a408688e3271e23ec01188ef0c02197c87e410d81d2025c04c833906661d443b087530fba1d5c19c86ad021a040c097cd0900450436a95891a8207026c04c8601020317dc321869881d30404074810d0206041408cc195285d045e0748117032a0464086942f020904660748117032a04040c98099285e0d6c71f411781d2040433885a3012a02640818d4306b63504786850723be14a422c4103821a040c082410d869a42a2082c8d10696232a081c09501320c9c6a04101852a19c44ae40e9852a03a4132826701e200cc90140e9812e026470580e90132025c70786a31c12400c1ad40e98d5a0a542538d1b012e02646f98105296a11ac061801f088d022e148828f10d20ba45124059915e19aca6a403191c6232ca14888e805300a40188dd30c31015e04581910ff21f14001805900ae181413582db04e6399a045c05700b209ac33d80698652047a02bc0490c0a198c001826b0fb2420402b806914064edc5244069809206443fb8f6100ae01a4500808991e2159497140698092064440187690cc6015c15793b7147901660248059067a0f6c024805906720cf454b804900b209aca2c8d2e80b3000c011860519f1015e02486050682000c53440438086012400186030cc615143ec9080808704040218a1f160e015ca958af880af196c3b0961d165d010e3038449279a040408c81f70cb6202c34c87bf0e221da43fc8043015609fc02b8059058a301c56540599b1a4f5a02bc1010f6a015c098818e80af153ca384043948e282c1408191145d00de01b805103a100de008832900d2015c02880630022307c01b804302ea219404580490c0632f2021c06327ba028c692805104d6010c24d84c7021e04343068bf304b60dfc41240438086394201bc0571a4a01a40288063002209ac72780371ca211340458043808639341fa91071ca631dc72540439ca2010c72584031cad010e1bc93da806f015c0348063002209ac01b8e4d222e0454803810f0c1a39041498e4918d60a6c02c8d131c9642ac72b40379c9e015c692806900c6004413583cd0112010c01b8e4b18d6576c27180e8811350d47a083611c92224404440e9821e1412044c3cd18d602242728e4b17e6113c045c04917b5022689b8e411cae0a6c1ff8249232501a6028801100d202242a78f6a81130ca40178029003600c42d440698022018c194802522260bca02bc0510206018c00880570db61af437080db00d24084044888b10f1022627193db1ad20de44b4800e80d30044194405780220ca402880630022040c0e8805710f2222c5f98109222d015e0e88103013a56dc889846f00ae462401a80db200e0de40b08d4b001e019c1514051828e01442ab81a7017a018c7ef801106522464a5280890116375498a82ec80a3051c008916f00c6))))) (q (q (q (ReplayFast.packedGroup 6 0xb6c7f6830f207a00bc9de82f0805f00a47f6830f05b60044015d46705e100a601582db005e00a427182f0805300bc0998028805f001468b402b8cf200ac2cb80528057017488882db002224e2014c2db005619dc9d3831f18660bac33b82db04b200a41178a9a80530b6c695802880570b6c8ee82db05d60b6c800867906410016017802b000a0de433c82db007e037c61988c919d600d206fc00506f20b6c33c802b005e037c1f485c1064900fe33c82db007e037e078841507ce225a01fc379298a006c16d83e90afa2a6c00880bf24b900bea8a84f9000a00ac0ae802f06f20fa42be82db0b82550433c803f1fd615f4008946707c25554442403f9fd60b6c5098939298100be1bc867905b6039401f8f9e805700141bc867905b60074015802f2a2a161445581e908b20fa488491252226469c06f80110aaa182c66d405385b6196201fc8c900b6137a002c00505b60e049364005807e014c20a83e90216001419382db0b7618e4a9e805f802214b2029c67905b600fc27c832500be0fa40788226807f00140858327149a101a002c67905b64424002805300be00fc071822b2bf2057483685bb006a0afc242895c80bf0b6c27c84f70b7257e201fc10b2212042424e800500a603ec193805f01e6006401f94050691017e884800505b6017a07dc49d05b618346f880f300bf057c2e095f880a7042c19380532aaa00440ef4053800a042c24e910902120b6c0299391217218bc11595f909fe13e40f68327098e07543a6805e80a70014029951480bf36eca7c8e69081631d2029d109093a0b6c2dc95f902be212a002c10b22120c9c33c8c33060e0c24002953d0c5e20fc0088cc3291d0016084810b22120b6c029805f000a070c07d810d27da02fa086c60d1e7903ee24e8109000a1b4c619805f0216442419381f5006a0494a604005821604240298c332212001407d82e905ee07d481a81a50ab250d207dd023252d001602f810b0212014c6198309221207b416d90c1000a0ba43308907006a13dc0bd87d901f5001602f810b18660c2488482db000a13dc4838d91026500160848c330216014c5ea87d921820c24183910903da0c9c16d80fb1b221d6c002811c80bf042c0848053093a30cc1848307221207b419382db003a043408b90c10232017c6c88133023a2f54002c61f06860984002813700062a0a09bc61f000a06ec4fe8a83070a29d2099c3270a59046608c810b02120b6c24e8053021a045c86081ed064e0ba410587d901f613b429640fb86120d0c19384eb02e61fd407d807b0042259c4b6800302a104660858109093a014c619810d023203cc15e8d2c8233072c901853e822f050c249871f0342156440c410d8036007461981c302fe154c8118d4c80a7014c0e1927b00ee0c2418381ed064e445c625847108c614dc2788dbb1a7601ec04a8c74817f4f542be821280a730cc1848307221207b416d810d022e046402982e905ee4f5415a80be82330b6c19381ed060e0c2408681171866198401a80552981045e1119108821b30cc88488df0b6a13dc08691171aba11c4974410d80aa014c1a387f500f5042688482db022e04240ae8fff2bf1042606b910905b6201408b81130212036c06b81ed2212042c19382db021a0ba46cd8fff2bf213e494b84eb02fe05cc07d8e7d181e000c6c085df1f710436089810901b6037406b81ed2212042c19382db0926017c6c885ef09761ed42968dbb127e39a2085c10b0219045e88482db0b81042e33c9109021630cc14e82db21aa2414175410d8cf221d404780df07d23ffc085c2db0b820c72081d2fb018104062fe86170215033e32e865f16c9032e1038609298e57541668636812f087417a913d02b1025604a823d04923b5a04aceb51dfd024e918826e8043008407a89d3069602544f8809300220d6c19485d6812b27ec32f802101ea274c1a5809713ee17f404a8ed912f5025e010820d283e078430b80ce804303d44e9834b170201ec4d282c5004227c432f89fb0c02025c7bc402193a601ec07a89a5004227dc0fe81008043032c4d289d301ea01ec01081f7020303644fd40cb93a601ec07a89a5055e1da4162834b170227a430380e913e2024c06581531e5a27ea074c65f2245026e19e81828133174c01340979976024c011409593a6024c01180951b5a27dc4f880970cbe01ec07a8b81069627ec2fe85790f823de41228d7e812b36b44fb809313e201ec00785df00462e0440389fa8127216c0a3809516c60bb41948011028e025404d89d310b6055c4fb807b001e177c4d280930f9a09d44fd409590b6055c4fb814700f627a43018095001e0e3c2ef94c103ee2e042a28f9c812b216c0ab80950131026e29282a6812b2e8445082e5012902664d28099067203d204cc07b13d215144fb89fb0af217f432e87a30f9202644f8809b134a07f46f28d7f13be03361c384b6813727dc4fd89e9013200dc4f840998a8a17f432e87a30f9223743b0807b1bba582c12289d3212e09e204bc38707264ed44f44095838e469c102828881271da415780f480b3180446d4031812600c40248095012e026402c803101360122049c03100b2012404980970132026e0c887f90ea20402049c0310092024c3f087fb0321024e0188059009203340c680970132024c04d819101d21fe204dc0310092) (ReplayFast.packedGroup 6 0x17ec80189d501da1e8c07287c901e6037c07c82c5161e2c5cb05824525a503e65808bab176607f496940f381961a7ca1f869b039103b606588651fbe008a072c0e302ea19742f485fb1ef21a645808bb3044a2de2071c69f08ee032a06fcb11058a017a06bc0050091032e002804901962c6400280e710f1032e00281ad176a2d7414087610ea22e3c14b8bee8193267c30089f4818f008c3df406fa83e082403782f51275025e07381e115062a5492b861715b901be059800503a2012e194804a802f400c35690f70c12025c00b806f2a6e1ab42f790a508ee15446d04097812e005c03795370d5a511c6b28da0812f025c3568609220a507c2be92470346340a04bc01700de44ec9ca4081a19643aa00bd3a30d5a46c430486ad0c6e400c07c863f22c214a429386711a32005c04b808108da1e6204bc4a10c12025c2368ae8812f06dc30485990afe54d4a8d8c5a802f0d1c172821113fe17bc6409289002d01be30891e90d5a18442be80cb018e48d4106806f2a3a025c91040c78d5a032c308951d08ba11d491040c18c2e01fa04bc46f0192462204ac2b30b59017e02f8b05012e2f1c0118bc50c02354c584405f812e2f1c02f81f70129017e04b8bc70182017c7f08bc5012e2f1c32d80231786173c9b787f90fbe17f4a1e90d70f7e0cac5be4095812a3efc5e040c180162f0204bc6ad00be2f0c5558097178202540fe8b050c1a400c5a6821d1dc6527ca238671176e0f040e89589085e38c204bcaab00be2f0c3049003169a272c04b94471759025602f8bc3012a174c5554095978a38e43e18745012a017c5e18b4d16fa2aac4628cae812b017c5e18577178a17f48019073178d017e555805f0d5a44142868bc5139602545d6807905322f042bc85df0f0a2edc3058fcb03a231e430781ed0c7d0256a23805f80be2f04ad18049178d017e5e3804905b602548a7805f05e1025602481910ff21f1455585dd03ee38e45e2405f978e0254174805e812b2df402481910ff21f7c55585dd0046185486b8bc50bfa50f41958b0880bf2f1c02480051212017c25f87b5028604f4383405f978e18e483c8049000a2aac2ee866307c62f149f0843080bb03b431b405b914a041c90985a080a707f40fb865d15c62d2402d82d310f62cec19b860d2c3e15040298251065e1d5c34c85fd16b5014e334828d0582014a02dcb4903fa2b8c0fb85a310f62cec19b860d018207dc178926b0d162d243348053a56a185c5ad4031806244e201fc0310d6d00be01886d8802b00c400a402980621aca007c0310e79001e6a58020800b0014014802f041a05d432e80072006179c00781d100be00fc0018bb514aa2fbc19f85470bfa2c94823403f9cae31e473e82e902d235f2017c005000e20ac801802903ee06b40e8802f018e2f644328c39176a29545ed8b19198e3cda017c005000e00bc0e880290412400c0d68e13007e00640018155176a2c645f7852d1b76008c3008c23286500fe0e884ab05d2478c2968dbb1cf900be801802903ee00140ba877d005e3ef44988005035a06447de88030af21da484d8b16805f014c0d64007a00600a42f3802f00b6400c02e8003005200140d685e7125a0ba4007803f000e2c941848ca680b7400c05986af0cee01740018019000a06b4014817505b6154c836805b01be0a1c434405d800a400c0598175012a00a401f8fdb0052179c01786af045619dc0018019007e001400782db127236ec78b82ed10262234185852b19a2058c6f34029800a06b416d805d06fa0bc493580d70c1a038c8d380b30a5a36ec3578daf0052485c7a9828d0c5a067a071c05d0c1a035c16d82f124d600140d680e31ad600443ad40e383a2167206bc05d0c1a170c002924b02ea0b6c178926b06fa453c00781ad01c607442ce894b061608a44128a130a5a36ec06b40e380ba0b6c178860d0b8604f4249870681bf1cfca1582f681af179414f4095800a003c04a81ac80bb017400281ad06fa003c06b941f02ea025602d80030129035e00281ad05b60bc4935834706fa003c89d85bf1f6a000c005809502e9017616d82f124d60df48a78005035a0c1c06b8bb516320b14592805d00b605d4304941f0f75035e002800b02ea000c00780958bd2015c5808af306964aaa02ecc831df5016e5818053976a2fbc58c80d9171d00be002800f035a00fc0178fdb1b7500fe296867900220dd2017cce71e460ba4a508b8d1cfa0c2c8ac90cb085a0252014c2db05d60df41788011000a003c0d6852d1b76339c6d78d8306160c1c77f829f191604440ea81bf0d4606ca002c03f005200140178dc512f100be017832700a636ec01f81d1005200146568e691cde07b41f68e7680a700fc014800518aa13aa01fc02f064e00a400282db0a5a42c40e8803f05e249ac118403f8a5a179c8588234805f00a4002802f11622fcc67a905e805f179c8a74029805e016caa08029000a0b6c801803f00a6051c33c912480a700140149541200600fc16d86791966550463b87eb207a4f6c2308e34807f048c02d80b32176052c3f583b90cf2140ca7980d705c100beaa08029000a0b6c801802f016600fc176900319320c3c104859700ba400c05981d105b61f6c4648dbf01c20214a0281291cf900fe0e882db05de002c184830b22ea288c2ce846f1f72349c508402f8052)) (q (ReplayFast.packedGroup 6 0x4dac8ef4057a0f2021c149401f809200bc30980d705b6015c1d0801f019612fc019847b08f241540634033870649b200fc01f006644a416d82f1068a267202bc04905b600bc00181910ff21f1402b8e3903ee0bc43ef85fd0af249941c38ddb01ae44a448980fd0c263c6c05d8035016a377c21c84692322094487c82cd2bc6158c25c4057805e035c894867b0092000c0c887f71ec203f406f80e505b603fc02b84671bbe0bc207fc0d7009203f433d802f000606443fc87f71ec2037c0729129023202ec01a84bf0046029438587fb0c26196c2a88479199a110435d80ff0216480c0b8818b147a423c524410b8a6a198207fc023032220043de87f90e1619ec09895e30216156c6d192d514c9039601780d7225219ec024800303221fdc7b080fd01be04643098f1b00ae154430984bf0905015e017820b00ae035a06fca2500830b6c24c813f0b563ec406f8721017a184c78d90850ab206942d5818107d60bd4224880f097e088c02080e5091a122c74240419ac2338476a804104724be2072c0e500820b9a072cd5b187e34f415280ff01c9037e2d580bd0ab206041f58449101e12fc69b8ea91d4a010406f413f817a156410282e9102e21a48ac902d24b503f601781910ff21f1400186130b8607dc71c885711fa342c48e40c78d3a42f202bc1af02963a2a017c0fd0b12031c02481911002200c02b87bd0ed2035c02183eb027e22cc5788a7315ea198c894836d06ce2bdc14d82c706a214447a2802f20f904fe063804900ae000c07e813f211e285a09fc0490322200c3b487f90cb6151caca952b19d1031e09f81b101fa196c0a18ce9018d050e02b813f036203f432d80230f7e17f457e8d0b134504fe09f8f830092000c0d887c50b122fec02b8143070e42c20a1d26527ed04fe89480d681fb04fc0c887f905b6000c06b80fd0d2e1a5433d87d91aa6051412b81510a32050c8df8afb070e182c25f8c9d087249bc697414381fa354c3ec813f03221fe416d8003028a095c2ac87c502860bc4249813d24361c1a0a8c2711af62cca0a1c1f71c7234ba09fc56f172903f634a858901ae44a4024800303221fe43e280fd174209cc676413785ea23141c98b7a825f180c2ca412980321ecc62e4125871a014a08ec11d1799003617a800d03c1048e019817a823b2e94091811d1661048e5d2812914d654ac3b08123170e04946044123825229ac5d28d812a561d843d3833f0d26048c5fe8037181200840de830108a21e02091cba51b0204a4535952b0ebe3d843b08751067e1544609812f0c92048c354816d0f2104be7ac83310bd605c48e986aa82532f340978129166104be0978051004634545d28e55015104be0288023026e19e40979339017a0b6c24c89f7037a0c04257926d2a8e0b7c0f482aa826f2dc45d2812f0aa63f8c099c55b0a7205c472c412f866e2e92094c11d1749048e6098c9b179a048c19b952b1dce1d842f587bf1a2a04960eb801116e1048e6c58051004504765e6834b067a09ac56b82c5239e1d843a88123024a1e343df8a6b004624a408e811e824b09ac8564123979a191464d8f58823b00141944119840a244a08bcf6301ad043632e894e80970124025410b8d2a063a084d3c72221041e001813a81db0e4402940298cba1a6438986bb0f521d2437c8513026a062458e878106b205bc0b5847d031e06d41cb838b0c9e13243f686d50da21bc401486ff2502085c0bb835505f5035632e8603020a3de44ad8f9d0d82193411b40c18c121ff425f9349075e288439340a386a200ba050c5b30b621a8c67e409f805a0ce406a409d8bf6028404e80a301c200646198df10b86400c0fb810705d2422478780ed013e17f44ac88f5122203044ab409f813a027c43f88fd109e2472076d003058200141f580ed289a0f8c3178e751cf234c41de8e7281db08541858ff501d9041e61980190146028404f8ee91e3a0f542f688fc81fb010c50d40fb8126001204bc005012e2aca079c39305fd03b6010807b049a0642072c1db047245448af40df891a0b9a054c3370151032e2a98613017a110c1d0848081070084029800511a601e48f9835b1961014e00280e501da03f40798175035a07f458080fb06b6275406580530cde037c0e8808318da08e41218e2f055a390a07ec35b13aa03ec0e88e2081db039407d882701e605d402981f701be032c9c78bb300be47d46ee855117550396072834d00a603f41b380ed0ec2032c00b938f17ba031a07ec0fb104d0396065801701ca05d432e80ed01fa21ec82340fd866e2cea076c0ed0196005c3be40ed80a6492c0c280ca80a7014c5ac8bb1069a03cc0ba865d01da014c2fe8bea81db014c06f80cb1db2527c528409b8cba18147c8405381f6032c002809b0fa2005c0ba81ad0ba603b444d805314560cfc5a440ed81361d8400280fb16b6294c9c38bb280a7032c00b81750136206c0d685d30fa20014076861726ce226c8fc834300a5026e07d88270196005c0ba865d0d5a026c07687bf1dc6145207dc0df293e032a017c55d005d03e6301921e8137032c00b81ad01da05d407c809b000a2b8c2e980fd162d03e60798175160203b40d685e9030503ce00b80ca81db150406f91f501950396356812e81bf037c065869f2c3d038e0fe80d881bf1a7c065943f035a038c0ba865d0bd2) (q (ReplayFast.packedGroup 6 0x141068046808b03cc06580fd01d605ec2a880b92a561d843b3870b0f7a0084022817504bd032e00680eb0bf6037c2a9820f02f602f4045c00505b6551c06584bf0932022c16f81f31131003607280eb0d2a03cc0cb80fd0aa602e4099800c832f0394075819501ce05ea0cac0f319de156c90080b902e207020c9c0f3067a1efc3b08173855e0052075c02301d603cc05c834b02e6197c823400d9fc603ca001c00300190476001811c8107000c04140978006025a037c00300dd06460018d74800f000c0034021800600820c6c0030541013e001804e810b000c0424045800601120c5c00303c10626001946c830f000c783418580063c820bdc0031ca905e6001901c82ef000c6874175800632220b9c0030e8105b600193d882bf000c232415d800642b20acc00309a1055600187d682a7000c85f4151800654220a5c00327f9051600193d08287000c4a8413f8006247a09ec003124904ee0018b84825f000c5fb412780062c8a08dc0031805045e0018bbe8217000c4a041078006284207fc00314bd03f60018a6e81e7000c5e940eb80063032072c00316ed037e001896281af000c5aa40c980062daa063c0031151030e0018b2a817f000c58640bb80062cda05cc003175102d60018b988147000c57f409f80062d1a04ec003173d02260018900810f000c577407f8006292a03ac003147d01ae0018aa480b7000c564404980062a0a021c003156500ce0018a948063000c518402f80062b42012c00314cd007e2a2851301e500560018adc8017174402940098006147401040038006182402480031f7e002434e85410016005461c8fbf0aa61f6200ac049032211143318a3706960c4a005cfbf01ae1564060400980063efc06b8009018200240018fbf01ae009400587d91f7e01240c888030ed230e42228313002a342c3c7400b8ca200ba004c009280600c402482db0006002c104801f1f7e035c0e684c5027a02fc944863900b621a2004d4030062000c7df800b003e035c06181cd236207ac09e800902f20752018c0030016035c1d784c1221612fc06b83af00160734016d33314b610da00ac01521362bf200ac02d055e0d2c5f0400381ae000c018801522521ed4690806b0062000c89480150f6a1864adc80031d3200c400a800322521ed46908619088e03bc0bf4003802a00cc0188023000600b44064033814600c60188003005a41ec4018769174654ac5e5403180920054019801100860d0c7e1861b005a41ec3fb8f611fde157c2a388010f7a1bec3fc80250006196c06b82db07d62ffc2428a6303a23ffc05c811919f258747c48573122a03ac2f58c6700ea00c2021c0150066151c016907b10061da43fc80030cb600445318cf92c3a035c04e82db023254545ff848504da156c3f4804302362e4a021c6790aa238747cd85871a920c92019c049005a0054001803314764dec34a907b0fee3d843fc87510006291c03f834b25c617ac0b683328067000c00a802d20f61fdc7b08a3b0fca000c0448a46802b035c04f8003005a00cc00a9129017a0b442ac84bf28c604c4024838703221fe43d3933d178204ec5cd40158066027c33d8003004a01240c888010df61ef400a8ba1173602d44df94c119fe04c4043816a802b01240c887f71ec2010c3ff87d50ff21f7c3d383eb0cf6000c01681071796242c5dc86630bfe2e8416d805f1b1a53042428131027a154c5bf926d267a13645e48575072a0e242648617272633942d682190d7e0052021c003008500ce04f80332162080c894817d107100ce04f82050092154c90d820b05b600cc05d850f0cf240f205dc20b040a22fc1bd90f1027e2892019c023009202d416d819110021ef401984af097e15ac2ad94a30cf23252019c023013e081402480b50aa6486c10582db005a470c50c80350066528c2ad826c816b000c2868fdb17fd027e02480d7000606443fc87f71ec202d48948a0d013d02d605181910ff2000c32d8023141a1efa051c00301460324685830281472e8c3008af8813f000c32d8bfb0f7e010e2a28e8901122ee2012c043013e3efc08b894501ae44a408b8ee5005a0ecc7df8cf91182049c0124043813e000c33d80d722522b0c05180370085028e49480d6813f000c04f8a9f0006028c556409f80463efc04f8a9d14e6144405a93d70c022a8a05ac09f1f7e29cc19e8a96813f3efc04f8337067229d2051cd0b00f5027e04f8511237a200c3b4952b0a22008c9eb8fbf1e29027e011800315963efc53d809f159d00be0118127076613b200fc2110015000e00f80030b1219ec01b802e8007000c024409585b629f2001c00303221fe43e2809503ee028c0978e39003e2ef412e89e68147000c0c887f90f8a02540fb8e3900be028c19b8b9c8147017c06b83eb000606443fc88010f7a007c01188dd214224dc1828ac113c20b1c16185732556028c1364095805e007c3da88e903221fe400182db05e2124c10d8131016a0514383802303221fe43d3801f060a13741cb84d90992193c323864b0aa619ec40087bd0ea2000c04a80bb04e233fc043843e812b06443ff87d50ff21f14001858915522eec5de8e3924de185c0fc809481773e9c7c28e02816b007c16d82f1026206443fc805f016a0cdc46e8d0b13c102d601187b5000626f473f843f04da021e0a6855b2946) (ReplayFast.packedGroup 6 0x3605280de800f04e4008800700a207440254007801e155409c802b000e006403186af0cea0474008832906b639b40848e9b0b163c04006804f02e6403c658400f802204e400c800700c600dc00a811d028a01a4007408382420022007c18900b6003c0214015802a0472015c0190272001c08e8063028a00ac02d80b90106012432e8fdb020e06243cb402b8272006400892cf0e9a051c01540838272001c00c801100a200dc015874c80c704e403180510022132a031c13900220ca408f84ca809f04e4008832900c500966268db502da36a2003c609004a478c00c8139002250dc003941d0bde13b4042869d01e203bc58f8d9706c60ca40274007803204e40088083077e02cc0468006810702440418025002213ec0b0812b1c460bc2048c083077e1824a1b801902720044070809109f6056c45580352a72079c32c409181b6024405980068107006409c80110105021634e90a51e8236843128d2c810702cc015c3290105009600c81390022009401580b3010a138c174808383a2395c729800d02ba020a042c609286e02cc27385ef065207440428e4b1cae442409980828057051c015801902720044538926b000d021619481d11c9639340cb819301063a5c635408386520744728406386b639b4782402b802204e419482eb005600448e38e3280572b9400891c7004a139c6c494cc804b004434f84e509c200ac0128a7901a216048e38824804b2f3c00c8139004900ae09c801909c235dc272869f0b3e13842ab82e911a6074408c402585d2020c04b401981260064012801900220f8c8b2806305e2186461b40198272018c2928fdb02aa04e42928fdb006204740c585770cba44a40318153010a07dc34c86bb0e261f1c066895b00c200642928fdb00c644a409c81050baa00ac17841058a4a3f6c0319129027213ac015c131006200ac08340fb806235fa042c1390a4a3f6c018811d031615dc894806302a63c9409c85251fb600c408e818b0aee1974894806302a613ac098869917ae1c4c2e990e50057061c0c740258a4a315c008c0fb0cf200440158149020a04740088005125219e40158149020a05540088679005600140a48141020a44a40a98009010a1c1c0c5865d125200c43f887cf0d761f1c0129311070e01840248ef300d50416888837c81ff05f43304099869643f2015c67900220b6c002802b0c4100962a9817102ee19742a78551013204bc0a88603004902662a8818b01fe045c04c804281ff15442a7818b0a820414085805b01fe060c334834b1dce54ac30e87610ebe1d9c38587a71ec21ef4354855f0196063c01081cf0f0220446384105831619742a08603020a1fc43b48f61069647e46a3836882e305dc0c5806b0ba6153c2a8809d004e02d2096c5530a7104a610e818a823335a401040a78ac61584437407182320e9200ac0b9028a016a003c02103a20ca46b484e3000d003600c8387002a04740949129076a0e8c0d18031001a01c40fb800902f615e40bb8d7e80e3183423785690526139489b400d814e04a420c8019002a0ed4361812d04020e1c0068f7b065201c2096c3b5197241ba038ce6d06b604b40f18070801b047402184cd001a12bc0d1800e8253005408e8019028a04a408e805b0c061514021865d000a00cc1a68eaf00d60cdc682854f02e214f2094c043023a19741c38555074e11841dd80090bfa221c0028033025207dc86487c31ec24c642ad85368253010c019834d234e063200ac0a7002a568c0378032802b029caae83b91e8250d4a0f83bf1ef6006400a81850252171c31788e4830b029c00c8d2b2625029e09c81a50766029c09c80c7831604742e98042814f04e40c584af070e13340d28425076604742e9800d1fb6003e3018545018e1974083818d030a1e5c1a8834f08be23747e980a70ec21574007836c834b062c3578157012d068e0a38220834306840058157151d0686548814516d9014e20b8052833f0f3c029419787da014a0cac3f700a5064e1f9805282f30fe40294175880a014a0b9c41100a505b61ff805282bb1034029407980f2014a0abc5d900a505162ef80528267100c029411b87e2014a089c40b00a5043e28b80528103456404041018ba6040207ec337213d037e2a380de81e7005c05940eba46a0212032c01b043500fe032803e81cb0f1c1e040df867e063a065c135004100c60a28023225205e4002816d03ae151c01840bb8cbe2db45968bc917f20cf41a68b74809b043c7c491612216013462940b9871e014a02ac23100a501162598052804b017c76c8024802b044c2db80b303a50036017912900b5002600680090dd2005402a811a802b00340048449006d002605c80fd0012037c0064009808a02e407e80bb023600540048052808b02e407e80bb008a046c2a680cb00a6005600680f30126005408e82c51485011600691290172011407e40dfa2520112065c0f3067a003445e84b30cba0c0408e834d01f6039205cc0df001a055c0ae80bb0172015408d80df001a055c08e865d0a8a064a02ac00d225202e400680f3000a075c072400d81e6037c07585fb001a02ec0ae814b0aa202e41a580cb0166087c60d8c630ffa12fc0c584830b020154334885d255e156c35488230ed205ca065c0eb001a052c0ae80fd018201160ca800501c900360068045008f)))) (q (q (ReplayFast.packedGroup 6 0x1266518dec808700b403d8067008500f601e8e9f1d9e08ec798403d805a0d6c74f8037254200f2023ccc51df2092479840439d9e33141208f3080833a7c83c803d9df209147984037998a00d674f82471e6100cea238002806300b41ad402f80f600b41ad90af1cbe00bc6f0802d21b2440466281691b3900be0b281671b3a33148488e5e805701e467040218046008401580090006017ca23802d16ca0d344f581d100f200041ad8c6c805b400c001402b804200a600180171595008600186ad20060744014944700020d6c4628c6d08ba00845468079135d00a6001900300be1974a2b912101522cfa010c05f0cba448430185fd0aa22fd200dc56b0f06014a00cc11302363352009c01302e604cc0ca8cca8027004c669819719b100567a4819319c1004e0ba81791e7100464708002800b005c6b8400180061cc4002835b0bce3714935808d011e4a3c30780070ce2007400d80dd01b608b40bf828b04c600046938d33002627f2000c067118a40c46b78135000100366b885d3215d002600b8003800e004400c8015023a3454004809d0276000c018817700ea202c3888021070e03b41c980b5019612fc2a8800d28c500860088699013a1834065819d0105000e00c8009013a005408e80110aa6008c01480b50726000c0358089023a0b6c24c80210a2654542ba802b0f961eac3de84dd0ada04c42ad812301fe0c5429b402b85b612640308593031607dc0328804805302f4044860d0116000e0358089013e0ca40018a251722517a004c019002a345408e801100460024054805e802b011c0734009802a197c00c8023002200241c380ed005602a41358117027e010c25f91c300fe00a4010402b82ee0cdc9da81168013002400a865f0032008c008802b1cda00b43df80830f821d1c3b081f7005e520c32a82ab00b63dbc08b402d9cda00240bb83370aa6500c08b804301ae19ac16a8101031619d415581f7040a082c86487c31ec21d147b4803505f900ae2c480150032008c0088005005605dc19b85532806045c01084bf017a144c0a791c30886289401691bf10360102016ca250c1a1a8416d80c70cee00b410288c905d2552a016c0952ab2088a015c2db0cbe008c008880b01061eac0fb802c802b197c00c860d002211242a4802b0aa605dc07487690d82005408e83930012020c3e081f7005e0b6c03882f0805f39b40c6823b048a425c06b866b2add00ae00485490892006400a811d072600ac09e8043005e07dc102820b25a637743e187cb02ee3d843a287ab0066035c736866b05aa04047b482fd031600d62ad814d255e0792019c2db0cf2008428984dd026203fc01a880524fe062ca0a8536805f0064015813d0892005408e8393002200dc063802f25a637743e181771ec21d140328269006500de2248015023a15e41c985492c16256c3e181771ec21d1401982db05e20084098851309f900ce021813d01ae39b4a41866b05aa040417d86a705ba062c10a86151c7a02dc2e6402f803200ac0218449002a04741c980c7028a08ec1228247005e035c73682d51f82156c33a83e32b3e14e2017c0150c1a0b6c8a7867705e2015c63f8c91195208ac11982cf014e02ba015c0190892005408e83930a92197c3068011066e3d94074880b0f921da43d58ddd2c1607dc573802b05b600b617880210262144c26e402ba11600ca00ac60d0029006601581590022008c00c80c30cbe1efc3b0803c8033008c0158011003200bc32f809900d5006600c802b0012008c00894330cbe345401680c9000a1ff40fb80d9013900b603e806f02bd00ae00c8159002202fc02f865f0056047401187f10f9e00b42f7818b00120164129813a805b197c0ac87f120c20ebc002803701ad00ae021805f017e00640ac860b002207f409d80090af200ac12980a5009200c407d802d0bc603b434e8a5c809300640ac80090056029405f813b04a6010c0fe860b00221564011802d80124c740418439288500ae2bc80bf008607f402f80190c16004409d825304fa1cdc39987c70f9e43242fb8935070e03b421c8615097e15c447c40198056055400c80110092030c02f8191058a00b439580c521723062024c02b003200440248117017e01fc055807f0062055432f880b0e22032c0c740498062055432f87bf0ec200b401ed52b014500b601893a48057154c016860901d602cc503802a805b006408e803d1a2a0474008802d05ea39b433581590032008c3df86990e8e1d843ab8037239e3de409380a30726558411f80d4806f04ec05f8297001100b601680190cbe34540a180c3013a017c064860905b638dc00481f701b100b60ac8019006e047401e8023005900f6061805f02a2008c04d403782b2006430480eb0166008c5038e37001200b40fb80c3013a036402f402d802200643df8761005a028c84d813a805b00443df8761005a02a405f402d8022154c00c82af022e04f406b800505b6008400f811d0c1200aea16802b1139007e0fe801e80330044021802f00b6197c2a480a900d500460088019029500ae0e6817d03d5006600885fb02f60056103820d1b5a0e945b74011802204742fe80088023005400880051cda039c34a80090c02028c05f8049010e19ac16a806f0252305a00ac0eb01e6306c01e84bf005a01b2008c3af2a3e0302007c1450f81) (ReplayFast.packedGroup 6 0x7401180390d42016c31b86350a1a0b0425789ef00962abc0098040803b00e496f401b8072000c30a80470a1a001c1ad8023004e006c1a6801f069a197401180390bf6183400e84cf208d00761a680051cc601240a2401b808e001c02f80270046143430a8039000600fc35194ed00ce41dc02186370c6a12bc2b587b70f8a0114166801d01da051403c801a803b00740234045807218d40238d6f00ba57cc027841f0289010e023850d0072182c306813716f635bc0fe90c90f961ef402480450ad500fe003835b000a00e401f860b0092004c1e08e5a807f00ec01c86370c6a01241568e2b1b4215440284027808e001c1ad850d000a00e46b88027139a2ab4024800100f231b2013c615004600e4013803f141a183400f403f80463082013c0390bf6007e31b8635058212bc02540038022185401c800316da2d3c023850d000e35c45a080cf00460cdc0548d010601000e32e80070046000c54390af150a2a4c19b85fd208d000e30a8011004e011c003850d0cba00e401f86a300ce23140018b530bfa007c31b80430c69007e305860d167a2e5400f4043967200e425786310c8248bc5144003807e011c00388c500ce008c002803b0cba00e41a58cff021a2d1456f87b70bfa18343df86370c6a289c08a82cd00060ec42428053003a449488b8054807f011c00380230a1a00e401f86370c6a0b042578043009713cc2b940438072011c003803f0c6a12bc286800506b6197459c8b530bfa1904514804907b2004c0728041828a3caa01fc0230bf6182c3068b95007e26a402f8b4b003f007c570403f8cba411a013ca9116a22d0c013860d16e6038c575402796a200e431b8635058212bc84b87670f7a00f428680071e8a2d9a010c0211471004601680330012009c00886170b4606841ad8001152626d45a2807906963322013c0110b4600b4a6940118c2e168c17a802700220d6c0008ab1043a055c83b80379da64bfc97d8e64806b01e46644011804e185c0048bcb156215dc10e85d305ea2e0c83b82d50021009e0198617006a00dc01c833d007e18140058007159e03b40138cc1158e152c3058f73141d00fe30b8035006e002456a4037869a19a4a148281043a0b143b187250e921f4c7db82f905ae0b640da80371eaa093c05081fb006601e40cf803e806f00e40248156806b185c01a8d2f006a0cdc1a682f50b4600e4306803302060d6c00080f508ba00dc2a98e26806f087403c8c8e806b00d41a686170c2a00e401b860d0c6a12bc1a6803d0a1a001c0118300807b00f402140378c2a2a0417a85a3043a174c01b860b1642009c0038b28806f00e4a2086370c6a3b4c08a914a806b002430b8b2f007200241a682f50c2e168c30a860d288218dc16083650ec21d8c3d387250e922b5410e80fd006e0be40fb803506b6092c6c3816301e900de01c860d0c6a000c31b82c105ea168ca20834d043a03f47db864f05a61a8417885410a9e04c417a835b173603d4647836b09b1004e003803301da017a008c66905f61d2c3ea85b1079a012c2ad8fc0800b00b40088005008e07440099159006e0074313922e803b00ec94193208027014c7ad40058022011c01b915900d23f148b8802d008e45640048059002608b400e858505ba3e2c002804109ee015a009c011008e00dc0248011008e01648658009006e4a3c75586a100c6182c95d83c1002613c429d4063808e3aac865928f00b20744004916f22d601dc02983c1088e018a034c011008e074401b855308b9018e1ad806300cb0194034813302ea3322034ccc502263cc2032cf27197e05cc795406388f6019c0ec8b3c802b128424e92830b8d004e009801480af095400940198aa6015a00ac06300320052031cccf1e7e05b479a4061918a03b46b8404d80be03b40928bb880070134001405ba1ea000a02cc5270005015eb0f800280a751140014051a87e000a027d3ef0005012e9a18002809343dc0014047a20a000a021cfe9000501062948002807b19c4001403b8cde000a01cc6ad000500de3438002800b001c002403585d2004200bc003002e2d942fe8b68805f0084530402b80422822012c02114590016008802d00620014174802b004a01ec0178067006900be016806719890096001802b004a004417481310062008c2b987b70f721e9c37c816b02de00bc7978c291d3e397c343803b03a245ac0c0819b0332385c3508d590bf603dc0588277015a1b4437f81fe805f000c098802d215e231403c84dd070e14a421b402b804a04c4018802300e600ac37e857280570044174802d00f6019c01e4025804a00441748031005e00dc00882e900810016002803300010016018802d000a00ac01c90af00ce010c6708cdd1956091411f8c8519264c4c15d915919c635e435184f519bd010e0018079008614a477e404380f2092400185291e9d00e67978d9d1df23314798824900f6058c6f08e5f09ea074495790fa805700c40178025008d00160188005004a36746628169005e00b401a9005008500960168038800b00c40168005238e00ac72f80251ced00ae0888080804b000c01880110d0a00b4156804309ea45bc462852909f2009409a812d20610016018802d000a3cbc6d9804919b90016001802d0a52012c857806700560514002404b800619c40168d9d1bc233140b182ad0085)) (q (ReplayFast.packedGroup 5 0x240188001001e014c0248cbf1e5601e40a289cc801f000c0118009004a27344e88d35001d000e0118009008e197c0168aad15622a1c54b80030bfa006cafb80191405001e0188001005a005c00280070012012400e80651e8200546d0801f009e396a00fc031000200b47329313194d0076000802d215e019c02d807918dd001e00b8005005a00243058023004e00e4003801d215e019c02d903100f21eb200ec027004600c4000801f1c4e007200fc0251a6a009c0118031000200767318c6d02e60c02003c031005a012c003802b028a398a00bc02d002e007441780090c1600e4010802515222a84001801e80430024016800300410096018800100f207446364021805a26cc07a801f8cd63b9a00ec01d005a182c00f90af0cd2004473080391046389c820401f82ae00240188001005a007c0108d71006a26c2010c60b005a03b4010806700f2043c01187ad00a640c2010c57702ae007c0088669005a1a9c01c881b103a1bcc3e287d301a64d142c8401d805a012c004860b00720094003802b0042004e0088012802f00b400e802f0012005c0148037009e01142bb800b0cda004443b90571cc1005e0ab802d009619a400886a7003e206c01f8043002e1f1405c8d9e805f0074000802d0012012401790af001a019c02d807919a500be0048049006200bc0ab803b01da3caa01dc157003e01240188001005a26c45b08079024a32fa017c009009200c4000802d00f619a4008810f1cc2208403280230f7a46b200ec02d105e007401e8a9115422b14004865f000619ac19b854901f22b4a00ec02d105e00c4000802f0082002403c801d0092015c65f402f805a20bc01880010cbe0024024802f197e01e44f989b313ca000c33586030a9203d419b921e805f0494028401580760052003c007005d016e0038060809b001c0264017800e005a012c007004900a600380288057001c0154023800e008a02cc00711ad015e0038bde80ab001c6594051800e43b2027c0070e5d012e00388c4807300e47b94049800e0f02023c00700bd01160038ac08087001c5af4021800e0082020c00713d900fe0038b64807b001c5664037800e2a32013c50d0079007e008821d069a4d3c61d881d0c9a28ca00dca751562483454b40138ba615dc38d40038022006c001860b0c1a004c56980bb003b001c60240138006006c00880330c1a0072001c6150022000c00d8012803b0d6c0008007105e008c00f801d00be0434593401f8cba2a845578a7f0c0a026200ec0ed028a00dc6648f2b047226b4750401380262b4c5e4834d13e600e4019835b000201e46368c5f0d41004e1ad882f0066) (q (ReplayFast.packedGroup 2 0x1240268cbf00f22ab4557800b1e550036023810f00060014004802514062abc02c87810cd2004491e400580120004016882f215e0034033805b00f2334c02480532062015409a8c4e80070024000802d000a000c8578d7100ce051403c8c78800700240238003001e03b402689cd0c1600e4012400f8006) (ReplayFast.packedGroup 1 0x198007008e00b40048003000a000403d89cd139e03d400989a8800300c4000804700060014004800d00a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34637 : (runProg 6 (evenMask 217) (s34637,get4 s34637 0) p34637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h48 h63 h64 h76 h84 h90 h93 h94 h96 h107 h109 h112 h116 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s34637 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z888 u26 26),(R (R Z4907 u84 84) u93 93),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1829,Z5745,Z1829,Z1829⟩,⟨(R u62 Z2781 62),(R Z7322 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z165,Z4114,Z165,Z165⟩,⟨Z1103,(R (R Z5069 u84 84) u117 117),Z1103,Z1103⟩,⟨Z1975,(R Z6796 u28 28),Z1975,Z1975⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7486 u16 16) u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4416 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1366 u28 28),(R Z5235 u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2234 107),Z6894,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3443,(R Z7733 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z652,(R (R (R Z4754 u76 76) u84 84) u93 93),Z652,Z652⟩,⟨(R u65 Z1701 65),(R (R Z5516 u93 93) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),Z7084,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z940,Z4932,Z940,Z940⟩,⟨Z1851,(R Z6313 u16 16),Z1851,Z1851⟩,⟨(R u120 Z2857 120),(R Z7402 u16 16),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4166 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5110 u84 84) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),Z6823,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7537 u116 116),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4462 u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1391,(R Z5264 u117 117),Z1391,Z1391⟩,⟨Z2262,(R Z6933 u16 16),Z2262,Z2262⟩,⟨Z3505,(R (R Z7761 u28 28) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R Z699 u94 94),(R Z4779 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1739,(R Z5572 u93 93),Z1739,Z1739⟩,⟨(R (R Z2612 u116 116) u122 122),Z7146,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3999 u76 76) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z980,(R Z4979 u96 96),Z980,Z980⟩,⟨(R u109 Z1899 109),(R Z6733 u16 16),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u57 Z2933 57),(R (R Z7434 u16 16) u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z295,Z4212,Z295,Z295⟩,⟨Z1182,(R Z5138 u84 84),Z1182,Z1182⟩,⟨Z2069,Z6849,Z2069,Z2069⟩,⟨Z3339,(R Z7592 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u90 Z476 90),Z4545,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 Z1520 62),(R Z5425 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2348,(R Z6972 u28 28),Z2348,Z2348⟩,⟨Z3547,Z7812,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4821 u76 76) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1759,(R Z5611 u96 96),Z1759,Z1759⟩,⟨Z2659,(R (R Z7192 u16 16) u28 28),Z2659,Z2659⟩,Z3764⟩⟩,⟨⟨⟨Z88,Z4064,Z88,Z88⟩,⟨(R Z1070 u93 93),Z5015,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1951,Z6772,Z1951,Z1951⟩,⟨Z3018,(R Z7457 u16 16),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z324 71),Z4364,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),(R Z5209 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2175,(R Z6876 u116 116),Z2175,Z2175⟩,⟨Z3388,Z7639,Z3388,Z3388⟩⟩,⟨⟨(R Z540 u76 76),Z4704,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5458,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u109 (R u107 Z2438 107) 109),(R Z7029 u116 116),(R u109 (R u107 Z2438 107) 109),(R u109 (R u107 Z2438 107) 109)⟩,Z3615⟩,⟨⟨(R u1 Z828 1),(R Z4849 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1797,(R Z5668 u117 117),Z1797,Z1797⟩,⟨Z2686,Z7260,Z2686,Z2686⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z899 90),(R Z4911 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1833,Z5777,Z1833,Z1833⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7334,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4131 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1118,(R Z5090 u84 84),Z1118,Z1118⟩,⟨(R u7 Z1984 7),Z6805,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7499 u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4432 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1373,(R Z5242 u96 96),Z1373,Z1373⟩,⟨(R u107 (R Z2239 u105 105) 107),Z6898,(R u107 (R Z2239 u105 105) 107),(R u107 (R Z2239 u105 105) 107)⟩,⟨Z3451,(R (R Z7739 u28 28) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R Z675 u16 16),(R (R Z4758 u76 76) u84 84),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1717,(R Z5522 u93 93),Z1717,Z1717⟩,⟨Z2560,Z7100,Z2560,Z2560⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3955,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,(R Z4953 u96 96),Z958,Z958⟩,⟨Z1859,Z6581,Z1859,Z1859⟩,⟨(R u120 Z2908 120),(R (R Z7409 u16 16) u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z265,(R Z4181 u84 84),Z265,Z265⟩,⟨(R u7 Z1149 7),(R (R Z5116 u84 84) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),Z6831,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7566 u116 116),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4472,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5273 u117 117),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u107 Z2276 107),(R Z6938 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3519,Z7772,Z3519,Z3519⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4800 u76 76) u96 96),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1744,(R (R Z5582 u93 93) u117 117),Z1744,Z1744⟩,⟨Z2623,Z7153,Z2623,Z2623⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4006 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z989,(R (R Z4987 u96 96) u117 117),Z989,Z989⟩,⟨Z1924,Z6741,Z1924,Z1924⟩,⟨(R u57 Z2941 57),(R (R Z7444 u16 16) u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4314 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1205 u56 56),(R Z5146 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2093 57),(R Z6854 u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3353,(R Z7596 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u90 Z486 90),Z4570,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1556,(R Z5431 u96 96),Z1556,Z1556⟩,⟨(R u62 Z2365 62),Z6983,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3575,(R Z7825 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4827 u76 76) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1763,(R Z5638 u96 96),Z1763,Z1763⟩,⟨(R Z2663 u116 116),(R (R Z7200 u16 16) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4072 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5043 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1959,(R Z6782 u16 16),Z1959,Z1959⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7464 u16 16),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4376 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u90 Z1328 90),Z5216,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R Z2185 u105 105) u122 122),Z6880,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,⟨Z3415,(R (R Z7650 u28 28) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z561,(R Z4736 u76 76),Z561,Z561⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5469 u117 117),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u48 Z2465 48),(R Z7053 u16 16),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3619⟩,⟨⟨(R u65 Z847 65),(R Z4857 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,Z5696,Z1814,Z1814⟩,⟨Z2722,(R Z7276 u116 116),Z2722,Z2722⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3877,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 Z910 90),(R Z4919 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1837,Z5855,Z1837,Z1837⟩,⟨(R u126 Z2816 126),(R Z7356 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4136 u84 84) u93 93),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1127 u94 94),(R Z5097 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1992 7),Z6810,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7510 u116 116),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4448 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1379,Z5248,Z1379,Z1379⟩,⟨(R u48 Z2254 48),Z6905,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3456,(R (R Z7746 u28 28) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z679,(R (R Z4766 u76 76) u84 84),Z679,Z679⟩,⟨Z1726,(R Z5532 u93 93),Z1726,Z1726⟩,⟨Z2584,Z7124,Z2584,Z2584⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3978 u76 76) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),Z4964,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1867 u116 116),Z6717,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 Z2920 120),(R Z7415 u16 16),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨Z270,Z4196,Z270,Z270⟩,⟨(R u71 Z1165 71),(R (R (R Z5123 u84 84) u96 96) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u48 Z2032 48),(R Z6839 u28 28),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3319,(R Z7578 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z440,Z4494,Z440,Z440⟩,⟨(R Z1470 u61 61),Z5301,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u109 Z2325 109),(R (R Z6944 u16 16) u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3525,(R Z7789 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z720 7),(R Z4807 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1751,(R Z5593 u96 96),Z1751,Z1751⟩,⟨Z2637,(R Z7161 u116 116),Z2637,Z2637⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4030 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z4997,Z1023,Z1023⟩,⟨Z1936,(R Z6749 u16 16),Z1936,Z1936⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7448 u16 16) u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4319 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5155 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2145,Z6859,Z2145,Z2145⟩,⟨Z3372,Z7601,Z3372,Z3372⟩⟩,⟨⟨Z514,Z4584,Z514,Z514⟩,⟨(R u63 Z1563 63),(R Z5438 u96 96),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z6995 u28 28),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3591,(R Z7849 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z4834 u76 76) u96 96) u117 117),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨(R Z1787 u43 43),(R Z5645 u96 96),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2669,Z7218,Z2669,Z2669⟩,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4098,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1080,(R Z5058 u84 84),Z1080,Z1080⟩,⟨Z1965,(R Z6786 u16 16),Z1965,Z1965⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7471 u16 16),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4384 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5222 u93 93) u96 96),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u107 Z2220 107),(R Z6886 u16 16),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3425,(R Z7683 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z599,(R Z4740 u76 76),Z599,Z599⟩,⟨(R u1 Z1663 1),Z5497,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u48 (R Z2479 u16 16) 48) u64 64),(R (R Z7072 u16 16) u28 28),(R (R u48 (R Z2479 u16 16) 48) u64 64),(R (R u48 (R Z2479 u16 16) 48) u64 64)⟩,Z3635⟩,⟨⟨(R u65 Z854 65),(R Z4866 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1821,Z5711,Z1821,Z1821⟩,⟨Z2735,(R Z7294 u16 16),Z2735,Z2735⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z921,Z4925,Z921,Z921⟩,⟨Z1845,(R Z6041 u16 16),Z1845,Z1845⟩,⟨(R u63 Z2839 63),(R Z7393 u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5103 u84 84) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z6817,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7520 u116 116),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4454 u96 96) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1387,Z5256,Z1387,Z1387⟩,⟨Z2258,Z6912,Z2258,Z2258⟩,⟨Z3498,(R Z7753 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z689,(R Z4772 u76 76),Z689,Z689⟩,⟨Z1734,(R Z5540 u93 93),Z1734,Z1734⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7133 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3992 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,(R Z4969 u93 93),Z973,Z973⟩,⟨Z1871,Z6723,Z1871,Z1871⟩,⟨(R u120 (R Z2927 u116 116) 120),(R Z7420 u16 16),(R u120 (R Z2927 u116 116) 120),(R u120 (R Z2927 u116 116) 120)⟩⟩,⟨⟨Z291,(R Z4204 u96 96),Z291,Z291⟩,⟨(R u71 Z1172 71),(R Z5132 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2057,(R Z6843 u28 28),Z2057,Z2057⟩,⟨Z3326,(R Z7588 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z462,Z4530,Z462,Z462⟩,⟨(R u62 Z1509 62),(R (R Z5418 u93 93) u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),(R Z6961 u28 28),(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,⟨Z3531,(R Z7801 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4814 u76 76) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1755,(R Z5602 u96 96),Z1755,Z1755⟩,⟨Z2655,(R Z7172 u116 116),Z2655,Z2655⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4042 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,Z5006,Z1044,Z1044⟩,⟨Z1946,Z6755,Z1946,Z1946⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R Z7452 u16 16) u28 28),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4330,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1251 57),(R (R Z5183 u84 84) u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2159,(R Z6867 u116 116),Z2159,Z2159⟩,⟨Z3382,(R Z7632 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R Z519 u43 43),Z4688,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5449,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u126 Z2394 126),Z7004,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3609⟩,⟨⟨Z811,(R Z4843 u76 76),Z811,Z811⟩,⟨(R Z1791 u43 43),(R Z5659 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2676,(R Z7248 u28 28),Z2676,Z2676⟩,Z3799⟩⟩,⟨⟨⟨Z161,Z4103,Z161,Z161⟩,⟨Z1098,(R Z5062 u84 84),Z1098,Z1098⟩,⟨Z1971,(R (R Z6791 u16 16) u116 116),Z1971,Z1971⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7481 u16 16) u116 116),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4404 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1362 u28 28),(R Z5229 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2224 107),Z6890,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3434,Z7700,Z3434,Z3434⟩⟩,⟨⟨Z626,(R (R Z4747 u76 76) u117 117),Z626,Z626⟩,⟨(R u65 Z1689 65),(R (R Z5509 u93 93) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),(R Z7077 u16 16),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3645⟩,⟨⟨Z868,(R Z4896 u76 76),Z868,Z868⟩,⟨Z1825,Z5738,Z1825,Z1825⟩,⟨(R Z2745 u61 61),(R Z7300 u16 16),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z890 u26 26),(R (R Z4908 u84 84) u96 96),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z1830,(R Z5748 u117 117),Z1830,Z1830⟩,⟨(R u62 Z2789 62),Z7323,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z166,Z4116,Z166,Z166⟩,⟨Z1108,(R Z5071 u84 84),Z1108,Z1108⟩,⟨Z1976,Z6797,Z1976,Z1976⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z7488 u16 16) u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4422 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1369,(R Z5236 u96 96),Z1369,Z1369⟩,⟨(R u107 (R Z2236 u105 105) 107),Z6895,(R u107 (R Z2236 u105 105) 107),(R u107 (R Z2236 u105 105) 107)⟩,⟨Z3445,(R Z7734 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z657,(R (R (R Z4755 u76 76) u84 84) u96 96),Z657,Z657⟩,⟨(R u65 Z1704 65),(R (R (R Z5517 u93 93) u96 96) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z7096,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,(R Z4933 u117 117),Z941,Z941⟩,⟨Z1853,(R Z6333 u16 16),Z1853,Z1853⟩,⟨(R u120 Z2858 120),(R Z7404 u16 16),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4170 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z6824,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 Z3231 63),Z7553,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4463 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1392,Z5266,Z1392,Z1392⟩,⟨(R Z2266 u43 43),(R Z6934 u16 16),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3506,(R (R Z7764 u28 28) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4780 u76 76) u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1740,(R (R Z5573 u93 93) u117 117),Z1740,Z1740⟩,⟨Z2613,Z7147,Z2613,Z2613⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4000 u76 76) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z982,(R Z4980 u96 96),Z982,Z982⟩,⟨(R u109 Z1902 109),Z6735,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u57 Z2935 57),(R Z7435 u16 16),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z296,Z4235,Z296,Z296⟩,⟨Z1187,(R Z5142 u84 84),Z1187,Z1187⟩,⟨(R u120 Z2072 120),Z6850,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3341,(R Z7593 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u90 Z483 90),Z4548,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1553,(R Z5426 u93 93),Z1553,Z1553⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6973,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3550,(R Z7813 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1760,(R Z5612 u96 96),Z1760,Z1760⟩,⟨(R Z2660 u116 116),(R Z7195 u16 16),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4067 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u117 117),Z5016,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1954,(R Z6779 u16 16),Z1954,Z1954⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7459 u16 16) u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4371 u93 93) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),Z5210,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2177,Z6877,Z2177,Z2177⟩,⟨Z3390,(R Z7641 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z548,(R Z4716 u117 117),Z548,Z548⟩,⟨(R (R Z1605 u93 93) u127 127),Z5459,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u109 (R u107 Z2440 107) 109),(R Z7032 u116 116),(R u109 (R u107 Z2440 107) 109),(R u109 (R u107 Z2440 107) 109)⟩,Z3616⟩,⟨⟨(R u65 Z840 65),(R Z4853 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1799 107),Z5670,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2687 u56 56),Z7266,(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3874,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u90 Z907 90),(R Z4915 u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1834,Z5781,Z1834,Z1834⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7340,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4132 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1123 u94 94),(R Z5091 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1986 7),Z6807,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7500,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4445 u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1375,(R (R Z5243 u96 96) u117 117),Z1375,Z1375⟩,⟨(R u107 (R Z2241 u105 105) 107),(R Z6899 u116 116),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨Z3452,(R Z7740 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R Z676 u16 16),(R (R Z4762 u76 76) u84 84),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1720,(R Z5526 u93 93),Z1720,Z1720⟩,⟨Z2576,Z7103,Z2576,Z2576⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3966,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z961,Z4954,Z961,Z961⟩,⟨Z1862,Z6585,Z1862,Z1862⟩,⟨(R u120 Z2912 120),(R Z7412 u16 16),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨Z267,(R Z4182 u84 84),Z267,Z267⟩,⟨(R u71 Z1158 71),(R (R Z5117 u84 84) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),Z6834,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7567,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4474,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1449,Z5275,Z1449,Z1449⟩,⟨Z2282,(R Z6939 u16 16),Z2282,Z2282⟩,⟨Z3521,(R Z7774 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z705,(R Z4801 u76 76),Z705,Z705⟩,⟨Z1746,(R Z5587 u96 96),Z1746,Z1746⟩,⟨Z2632,(R Z7156 u116 116),Z2632,Z2632⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4010 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z991 u28 28),(R Z4989 u96 96),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1925,Z6742,Z1925,Z1925⟩,⟨(R u57 Z2945 57),(R (R Z7445 u16 16) u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4315 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1207 u56 56),(R Z5151 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R Z2105 u43 43) u45 45),Z6856,(R (R Z2105 u43 43) u45 45),(R (R Z2105 u43 43) u45 45)⟩,⟨Z3355,Z7598,Z3355,Z3355⟩⟩,⟨⟨(R Z488 u76 76),Z4571,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u63 Z1557 63),(R Z5432 u96 96),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u62 Z2367 62),Z6988,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3577,(R Z7828 u116 116),Z3577,Z3577⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4828 u76 76) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1764,(R (R Z5639 u96 96) u117 117),Z1764,Z1764⟩,⟨(R Z2664 u116 116),Z7203,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4074,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,Z5045,Z1076,Z1076⟩,⟨Z1960,(R (R Z6783 u16 16) u28 28),Z1960,Z1960⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7466 u16 16) u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4379 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5217,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R Z2186 u105 105) u122 122),(R Z6883 u116 116),(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,⟨Z3420,Z7663,Z3420,Z3420⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z4737 u76 76) u93 93),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5471,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z7069 u16 16),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3620⟩,⟨⟨(R u65 Z849 65),(R Z4862 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R Z5698 u117 117),Z1818,Z1818⟩,⟨Z2723,Z7278,Z2723,Z2723⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3878,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),Z4922,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1838,(R Z5858 u117 117),Z1838,Z1838⟩,⟨(R u126 Z2818 126),(R (R Z7360 u28 28) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z194,(R (R Z4138 u84 84) u96 96),Z194,Z194⟩,⟨(R Z1128 u94 94),(R (R Z5098 u84 84) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1993 7),Z6813,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z3191 62),(R Z7512 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4450 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1381,Z5252,Z1381,Z1381⟩,⟨(R u48 Z2255 48),Z6906,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3458,(R Z7749 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z680,(R Z4769 u76 76),Z680,Z680⟩,⟨Z1729,(R Z5536 u93 93),Z1729,Z1729⟩,⟨Z2585,(R Z7126 u116 116),Z2585,Z2585⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3980 u76 76) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z968 u84 84),(R (R Z4966 u93 93) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1868 u116 116),Z6719,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u120 Z2924 120),(R Z7416 u16 16),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z288,(R Z4197 u93 93),Z288,Z288⟩,⟨(R u71 Z1167 71),(R (R Z5125 u84 84) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u48 Z2041 48),(R Z6840 u28 28),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3321,Z7579,Z3321,Z3321⟩⟩,⟨⟨Z441,Z4495,Z441,Z441⟩,⟨(R Z1471 u61 61),(R Z5303 u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u109 Z2330 109),Z6950,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3527,(R Z7792 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z722 7),(R Z4808 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1752,(R (R Z5594 u96 96) u117 117),Z1752,Z1752⟩,⟨Z2638,Z7163,Z2638,Z2638⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4031 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R Z4998 u117 117),Z1032,Z1032⟩,⟨Z1937,Z6751,Z1937,Z1937⟩,⟨(R u121 Z2955 121),(R (R Z7449 u16 16) u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4320 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,(R Z5178 u84 84),Z1235,Z1235⟩,⟨Z2147,(R Z6861 u116 116),Z2147,Z2147⟩,⟨Z3373,(R Z7603 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z515 u43 43),Z4674,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1564,(R (R Z5439 u96 96) u117 117),Z1564,Z1564⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z6997 u28 28),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3594,(R Z7851 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R (R Z4836 u76 76) u96 96),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1788,(R (R Z5648 u96 96) u117 117),Z1788,Z1788⟩,⟨Z2670,Z7223,Z2670,Z2670⟩,Z3787⟩⟩,⟨⟨⟨Z141,Z4099,Z141,Z141⟩,⟨Z1082,(R (R Z5059 u84 84) u93 93),Z1082,Z1082⟩,⟨Z1966,(R Z6788 u16 16),Z1966,Z1966⟩,⟨(R u121 Z3048 121),(R (R Z7472 u16 16) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4399 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5223 u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u107 Z2221 107),Z6887,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3427,(R Z7688 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z620,(R Z4741 u76 76),Z620,Z620⟩,⟨(R u1 Z1666 1),(R Z5499 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u48 (R Z2480 u16 16) 48) u64 64),(R Z7073 u16 16),(R (R u48 (R Z2480 u16 16) 48) u64 64),(R (R u48 (R Z2480 u16 16) 48) u64 64)⟩,Z3641⟩,⟨⟨(R u65 Z856 65),(R Z4889 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,Z5712,Z1822,Z1822⟩,⟨(R Z2740 u61 61),(R Z7295 u16 16),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,Z4926,Z922,Z922⟩,⟨Z1846,Z6057,Z1846,Z1846⟩,⟨(R u63 Z2840 63),(R Z7398 u16 16),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4146 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5104 u84 84) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),Z6818,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3201 126),(R Z7522 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4455 u96 96) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,Z5258,Z1388,Z1388⟩,⟨(R u48 Z2259 48),Z6920,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3500,(R Z7755 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z691,(R Z4773 u76 76),Z691,Z691⟩,⟨Z1735,(R Z5545 u93 93),Z1735,Z1735⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z7135 u28 28) u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3994 u76 76) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z974,(R Z4973 u93 93),Z974,Z974⟩,⟨(R Z1893 u45 45),Z6725,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u120 Z2928 120),(R (R Z7421 u16 16) u116 116),(R u120 Z2928 120),(R u120 Z2928 120)⟩⟩,⟨⟨Z292,Z4206,Z292,Z292⟩,⟨(R u71 Z1174 71),(R Z5133 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2059 120),(R Z6844 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3327,(R Z7589 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R Z464 u26 26),Z4534,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u62 Z1510 62),(R Z5419 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6962,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3534,Z7804,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4815 u76 76) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1756,(R Z5603 u96 96),Z1756,Z1756⟩,⟨Z2656,(R Z7173 u16 16),Z2656,Z2656⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4044 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,Z5007,Z1046,Z1046⟩,⟨Z1948,(R Z6762 u116 116),Z1948,Z1948⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7453 u16 16),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4348,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5185 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2161,Z6869,Z2161,Z2161⟩,⟨Z3384,Z7634,Z3384,Z3384⟩⟩,⟨⟨(R u107 Z532 107),(R Z4695 u117 117),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5450 u117 117),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨Z2401,(R Z7007 u116 116),Z2401,Z2401⟩,Z3611⟩,⟨⟨(R u1 Z814 1),(R Z4844 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1793 107),Z5661,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2680,(R Z7249 u28 28),Z2680,Z2680⟩,Z3800⟩⟩,⟨⟨⟨Z162,Z4104,Z162,Z162⟩,⟨Z1100,(R Z5063 u84 84),Z1100,Z1100⟩,⟨Z1972,Z6793,Z1972,Z1972⟩,⟨Z3071,(R Z7483 u16 16),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4407 u93 93) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1363 u28 28),(R Z5230 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2225 107),(R Z6891 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3437,(R Z7703 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u109 Z629 109),(R Z4749 u76 76),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u65 Z1692 65),(R (R Z5510 u93 93) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),(R Z7078 u16 16),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3647⟩,⟨⟨Z876,(R (R Z4899 u76 76) u117 117),Z876,Z876⟩,⟨Z1826,(R Z5739 u117 117),Z1826,Z1826⟩,⟨Z2772,(R Z7302 u16 16),Z2772,Z2772⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 Z895 90),(R Z4909 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1831,Z5774,Z1831,Z1831⟩,⟨(R u62 Z2790 62),Z7332,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z180,(R Z4124 u84 84),Z180,Z180⟩,⟨Z1112,(R (R Z5088 u84 84) u93 93),Z1112,Z1112⟩,⟨Z1977,Z6801,Z1977,Z1977⟩,⟨Z3107,Z7490,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z362 71),(R Z4426 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1370,(R Z5237 u96 96),Z1370,Z1370⟩,⟨(R u107 (R Z2237 u105 105) 107),Z6896,(R u107 (R Z2237 u105 105) 107),(R u107 (R Z2237 u105 105) 107)⟩,⟨Z3446,(R Z7736 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z669,(R (R Z4756 u76 76) u84 84),Z669,Z669⟩,⟨(R Z1706 u105 105),(R (R Z5519 u93 93) u96 96),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u121 Z2548 121),(R Z7097 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3895 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z942,Z4935,Z942,Z942⟩,⟨Z1855,(R Z6409 u28 28),Z1855,Z1855⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7406 u16 16),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z247,(R Z4171 u84 84),Z247,Z247⟩,⟨(R u7 Z1146 7),(R (R Z5113 u84 84) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),(R Z6829 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7559 u116 116),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4464 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1393,Z5271,Z1393,Z1393⟩,⟨(R u107 Z2270 107),(R (R Z6936 u16 16) u28 28),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3510,Z7769,Z3510,Z3510⟩⟩,⟨⟨(R Z702 u94 94),(R Z4782 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1741,(R Z5575 u93 93),Z1741,Z1741⟩,⟨Z2619,Z7148,Z2619,Z2619⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4002 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z983,(R Z4981 u96 96),Z983,Z983⟩,⟨(R u109 Z1908 109),Z6737,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u57 Z2937 57),(R Z7437 u16 16),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z297,(R Z4240 u117 117),Z297,Z297⟩,⟨Z1193,(R Z5143 u84 84),Z1193,Z1193⟩,⟨(R u120 Z2075 120),Z6851,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3351,(R Z7594 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z484,Z4566,Z484,Z484⟩,⟨Z1554,(R (R Z5427 u93 93) u117 117),Z1554,Z1554⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6978,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3572,Z7814,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4824 u76 76) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1761,(R (R Z5613 u96 96) u117 117),Z1761,Z1761⟩,⟨(R Z2661 u116 116),(R Z7197 u16 16),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4068 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5017 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1956,(R Z6780 u16 16),Z1956,Z1956⟩,⟨(R u57 Z3020 57),(R Z7461 u16 16),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4372 u93 93) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u90 Z1316 90),Z5211,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2180,Z6878,Z2180,Z2180⟩,⟨Z3412,(R Z7643 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z550,(R (R Z4733 u76 76) u84 84),Z550,Z550⟩,⟨(R (R Z1628 u28 28) u64 64),Z5467,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u48 Z2455 48),(R Z7038 u16 16),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3617⟩,⟨⟨(R u65 Z843 65),(R Z4854 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1805 107),Z5693,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2689 u56 56),Z7267,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3875,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 Z908 90),(R Z4916 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1835,(R Z5784 u117 117),Z1835,Z1835⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7341 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4134 u84 84) u93 93),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1124 u94 94),(R Z5092 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1987 7),(R Z6808 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3120 u122 122),Z7503,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4446 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1376,(R Z5245 u96 96),Z1376,Z1376⟩,⟨Z2242,Z6900,Z2242,Z2242⟩,⟨Z3454,(R Z7741 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z677,(R (R Z4763 u76 76) u84 84),Z677,Z677⟩,⟨Z1723,(R (R Z5528 u93 93) u117 117),Z1723,Z1723⟩,⟨Z2581,(R Z7105 u116 116),Z2581,Z2581⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3974 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z964 u84 84),Z4956,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1865 u116 116),Z6713,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u120 Z2913 120),(R (R Z7413 u16 16) u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z268,(R Z4184 u84 84),Z268,Z268⟩,⟨(R u71 Z1161 71),(R (R Z5121 u84 84) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z6835,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7568 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4476,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,Z5298,Z1461,Z1461⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6941 u16 16),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3522,(R Z7780 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z716 7),(R Z4802 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1749,(R Z5588 u96 96),Z1749,Z1749⟩,⟨Z2634,Z7157,Z2634,Z2634⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4026 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z992 u28 28),Z4991,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1928,Z6743,Z1928,Z1928⟩,⟨(R u57 Z2946 57),(R (R Z7446 u16 16) u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4316 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1212 120),(R Z5152 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2136,Z6857,Z2136,Z2136⟩,⟨Z3357,Z7599,Z3357,Z3357⟩⟩,⟨⟨Z493,Z4572,Z493,Z493⟩,⟨(R u63 Z1560 63),(R Z5433 u96 96),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u62 Z2368 62),(R Z6990 u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3579,(R Z7838 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z4832 u76 76) u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1765,(R Z5641 u96 96),Z1765,Z1765⟩,⟨Z2665,Z7204,Z2665,Z2665⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4076,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z5049,Z1077,Z1077⟩,⟨Z1961,(R Z6784 u16 16),Z1961,Z1961⟩,⟨(R u57 Z3033 57),(R Z7469 u16 16),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4380 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5218 u117 117),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R (R Z2187 u105 105) u122 122),Z6884,(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,⟨Z3422,(R Z7676 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4738 u76 76) u96 96),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5494,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R (R u48 (R Z2477 u16 16) 48) u64 64),(R Z7070 u16 16),(R (R u48 (R Z2477 u16 16) 48) u64 64),(R (R u48 (R Z2477 u16 16) 48) u64 64)⟩,Z3632⟩,⟨⟨(R u65 Z851 65),(R Z4863 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1819,Z5700,Z1819,Z1819⟩,⟨Z2729,Z7283,Z2729,Z2729⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R Z4923 u93 93),Z917,Z917⟩,⟨Z1840,(R Z5864 u117 117),Z1840,Z1840⟩,⟨Z2825,Z7364,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4139 u84 84) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R Z5100 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1995 7),Z6814,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z3192 62),Z7513,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4451 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1384,Z5253,Z1384,Z1384⟩,⟨Z2256,Z6909,Z2256,Z2256⟩,⟨Z3488,(R Z7750 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z683,(R (R Z4770 u76 76) u93 93),Z683,Z683⟩,⟨Z1730,(R Z5537 u93 93),Z1730,Z1730⟩,⟨Z2586,(R Z7128 u28 28),Z2586,Z2586⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3984 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,(R Z4967 u93 93),Z969,Z969⟩,⟨(R Z1869 u116 116),Z6720,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u120 (R Z2925 u116 116) 120),(R Z7418 u16 16),(R u120 (R Z2925 u116 116) 120),(R u120 (R Z2925 u116 116) 120)⟩⟩,⟨⟨Z289,(R Z4199 u93 93),Z289,Z289⟩,⟨(R u71 Z1169 71),(R Z5127 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u48 Z2048 48),(R Z6841 u28 28),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3322,Z7584,Z3322,Z3322⟩⟩,⟨⟨Z453,Z4506,Z453,Z453⟩,⟨(R Z1472 u61 61),Z5305,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u109 Z2336 109),Z6955,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3528,Z7798,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4809 u76 76) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1753,(R Z5596 u96 96),Z1753,Z1753⟩,⟨Z2651,(R Z7165 u116 116),Z2651,Z2651⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4034 u76 76) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1038,Z5000,Z1038,Z1038⟩,⟨Z1943,Z6753,Z1943,Z1943⟩,⟨(R u121 Z2957 121),(R (R Z7450 u16 16) u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4322,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),(R (R Z5179 u84 84) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,Z6864,Z2151,Z2151⟩,⟨Z3375,(R Z7625 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z517 u43 43),Z4675,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u63 Z1566 63),(R Z5441 u96 96),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2391 126),(R (R Z6999 u28 28) u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3595⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z4838 u76 76),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R Z1789 u43 43),Z5657,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2674,Z7227,Z2674,Z2674⟩,Z3789⟩⟩,⟨⟨⟨Z158,Z4100,Z158,Z158⟩,⟨Z1088,(R (R Z5060 u84 84) u96 96),Z1088,Z1088⟩,⟨Z1968,(R Z6789 u16 16),Z1968,Z1968⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7477 u16 16) u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z334,(R Z4400 u93 93),Z334,Z334⟩,⟨Z1341,(R Z5224 u93 93),Z1341,Z1341⟩,⟨(R u107 Z2222 107),Z6888,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3428,(R Z7693 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z621 u45 45),(R Z4745 u76 76),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u1 Z1668 1),Z5501,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2507,(R Z7074 u16 16),Z2507,Z2507⟩,Z3642⟩,⟨⟨Z859,(R (R Z4890 u76 76) u117 117),Z859,Z859⟩,⟨Z1823,(R Z5713 u117 117),Z1823,Z1823⟩,⟨(R Z2741 u61 61),(R Z7298 u16 16),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z4927,Z926,Z926⟩,⟨Z1848,(R Z6305 u16 16),Z1848,Z1848⟩,⟨(R u63 Z2843 63),(R Z7400 u16 16),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4150 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5105 u84 84) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),Z6820,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3202 126),(R (R Z7529 u28 28) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4456 u96 96) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,Z5262,Z1389,Z1389⟩,⟨(R u48 Z2260 48),(R Z6922 u28 28),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3501,(R (R Z7757 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z693,(R Z4774 u76 76),Z693,Z693⟩,⟨Z1736,(R (R Z5547 u93 93) u117 117),Z1736,Z1736⟩,⟨(R (R Z2610 u116 116) u122 122),Z7140,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3996 u76 76) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z976,(R (R Z4975 u93 93) u117 117),Z976,Z976⟩,⟨Z1894,Z6726,Z1894,Z1894⟩,⟨(R u120 (R Z2929 u116 116) 120),(R Z7423 u16 16),(R u120 (R Z2929 u116 116) 120),(R u120 (R Z2929 u116 116) 120)⟩⟩,⟨⟨Z293,Z4208,Z293,Z293⟩,⟨(R u71 Z1175 71),(R (R Z5134 u84 84) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2062 120),(R (R Z6846 u28 28) u116 116),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3333,(R Z7590 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u90 Z472 90),Z4535,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1515 62),(R Z5420 u93 93),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R Z6969 u116 116),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨Z3545,Z7808,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4816 u76 76) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1757,(R (R Z5604 u96 96) u117 117),Z1757,Z1757⟩,⟨Z2657,Z7176,Z2657,Z2657⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4050 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1047,(R Z5008 u117 117),Z1047,Z1047⟩,⟨Z1949,(R Z6764 u16 16),Z1949,Z1949⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7455 u16 16),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4352,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5188 u84 84) u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2162,Z6874,Z2162,Z2162⟩,⟨Z3385,Z7636,Z3385,Z3385⟩⟩,⟨⟨(R u107 Z535 107),Z4702,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z5452,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u63 (R u48 Z2409 48) 63),Z7012,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3613⟩,⟨⟨(R u1 Z817 1),(R (R Z4845 u76 76) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1794,Z5666,Z1794,Z1794⟩,⟨Z2681,(R Z7253 u28 28),Z2681,Z2681⟩,Z3801⟩⟩,⟨⟨⟨Z163,(R Z4107 u117 117),Z163,Z163⟩,⟨Z1101,(R Z5067 u84 84),Z1101,Z1101⟩,⟨Z1973,Z6794,Z1973,Z1973⟩,⟨(R Z3092 u64 64),(R (R Z7484 u16 16) u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4408 u93 93) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),(R (R Z5231 u93 93) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2232 107),Z6892,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3439,Z7723,Z3439,Z3439⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z4751 u76 76) u84 84),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u65 Z1695 65),(R (R Z5511 u93 93) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),(R (R Z7080 u16 16) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3649⟩,⟨⟨Z877,(R Z4904 u84 84),Z877,Z877⟩,⟨Z1827,Z5741,Z1827,Z1827⟩,⟨(R u62 Z2777 62),(R Z7303 u16 16),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,(R Z4910 u84 84),Z897,Z897⟩,⟨Z1832,(R Z5775 u117 117),Z1832,Z1832⟩,⟨(R u62 Z2792 62),(R Z7333 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4130 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1114,(R (R Z5089 u84 84) u96 96),Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R Z6804 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3116,(R Z7491 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z363 71),(R Z4430 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,(R Z5241 u96 96),Z1372,Z1372⟩,⟨(R u107 (R Z2238 u105 105) 107),Z6897,(R u107 (R Z2238 u105 105) 107),(R u107 (R Z2238 u105 105) 107)⟩,⟨Z3447,(R Z7737 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z674 u16 16),(R (R Z4757 u76 76) u84 84),(R Z674 u16 16),(R Z674 u16 16)⟩,⟨Z1712,(R Z5521 u93 93),Z1712,Z1712⟩,⟨(R Z2556 u117 117),Z7098,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3915,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,(R Z4952 u93 93),Z943,Z943⟩,⟨Z1857,Z6577,Z1857,Z1857⟩,⟨(R u120 Z2907 120),(R Z7407 u16 16),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z262,(R (R Z4174 u84 84) u117 117),Z262,Z262⟩,⟨(R u7 Z1148 7),(R (R Z5115 u84 84) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z6830,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7562 u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4470,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u90 Z1424 90),Z5272,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u107 Z2271 107),(R Z6937 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3512,Z7771,Z3512,Z3512⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4799 u76 76) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1743,(R Z5579 u93 93),Z1743,Z1743⟩,⟨Z2620,(R Z7150 u116 116),Z2620,Z2620⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4004 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z986,(R Z4985 u96 96),Z986,Z986⟩,⟨(R Z1920 u117 117),(R Z6738 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2940 57),(R (R Z7442 u16 16) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z298,Z4248,Z298,Z298⟩,⟨Z1199,(R (R Z5144 u84 84) u117 117),Z1199,Z1199⟩,⟨(R Z2078 u112 112),Z6852,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3352,(R (R Z7595 u28 28) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u90 Z485 90),Z4568,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1555,(R Z5429 u93 93),Z1555,Z1555⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z6980 u116 116),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3574,Z7823,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4826 u76 76) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1762,(R Z5615 u96 96),Z1762,Z1762⟩,⟨(R Z2662 u116 116),(R Z7198 u16 16),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4071 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5019,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1957,(R Z6781 u16 16),Z1957,Z1957⟩,⟨(R u57 Z3022 57),(R Z7463 u16 16),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4374 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u90 Z1322 90),Z5212,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2183 u105 105) u122 122),(R Z6879 u116 116),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨Z3413,(R Z7648 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z555,(R Z4734 u76 76),Z555,Z555⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5468,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u48 Z2459 48),(R Z7043 u28 28),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3618⟩,⟨⟨(R u65 Z845 65),(R (R Z4855 u76 76) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1808 107),(R Z5694 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2691 u56 56),Z7268,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,(R (R Z4917 u84 84) u117 117),Z909,Z909⟩,⟨Z1836,(R Z5853 u117 117),Z1836,Z1836⟩,⟨(R u126 Z2815 126),Z7342,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4135 u84 84) u93 93),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1126 u94 94),(R Z5096 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1990 7),Z6809,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7508,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4447 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1377,Z5247,Z1377,Z1377⟩,⟨(R u48 Z2253 48),Z6903,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3455,(R Z7743 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R Z678 u16 16),(R (R (R Z4764 u76 76) u84 84) u117 117),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1724,(R Z5530 u93 93),Z1724,Z1724⟩,⟨Z2582,Z7107,Z2582,Z2582⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3976 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),Z4960,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1866,(R Z6716 u16 16),Z1866,Z1866⟩,⟨(R u120 Z2914 120),(R Z7414 u16 16),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z269,Z4195,Z269,Z269⟩,⟨(R u71 Z1163 71),(R (R Z5122 u84 84) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,(R Z6837 u116 116),Z2030,Z2030⟩,⟨Z3318,Z7569,Z3318,Z3318⟩⟩,⟨⟨(R Z436 u105 105),Z4490,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R Z1469 u61 61),(R Z5299 u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u109 Z2323 109),(R Z6942 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3524,Z7787,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),(R Z4803 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1750,(R Z5592 u96 96),Z1750,Z1750⟩,⟨Z2635,Z7158,Z2635,Z2635⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4028 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z995 u28 28),Z4992,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1931,(R Z6746 u116 116),Z1931,Z1931⟩,⟨(R u57 Z2947 57),(R (R Z7447 u16 16) u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4318 u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1224 120),(R (R Z5153 u84 84) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2141,Z6858,Z2141,Z2141⟩,⟨Z3359,Z7600,Z3359,Z3359⟩⟩,⟨⟨Z499,Z4582,Z499,Z499⟩,⟨(R u63 Z1562 63),(R Z5437 u96 96),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z6992 u28 28),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3589,(R Z7844 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z4833 u76 76) u96 96),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1768,(R (R Z5643 u96 96) u117 117),Z1768,Z1768⟩,⟨Z2668,(R Z7217 u28 28),Z2668,Z2668⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4084,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R Z5052 u117 117),Z1079,Z1079⟩,⟨Z1963,(R Z6785 u16 16),Z1963,Z1963⟩,⟨(R u121 Z3046 121),(R Z7470 u16 16),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4383 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5220,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2188 u122 122),Z6885,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3424,Z7681,Z3424,Z3424⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4739 u76 76),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1659,(R Z5495 u117 117),Z1659,Z1659⟩,⟨(R (R u48 (R Z2478 u16 16) 48) u64 64),(R Z7071 u16 16),(R (R u48 (R Z2478 u16 16) 48) u64 64),(R (R u48 (R Z2478 u16 16) 48) u64 64)⟩,Z3633⟩,⟨⟨(R u65 Z853 65),(R (R Z4864 u76 76) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1820,(R Z5703 u117 117),Z1820,Z1820⟩,⟨Z2731,(R Z7288 u116 116),Z2731,Z2731⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z919,(R Z4924 u96 96),Z919,Z919⟩,⟨Z1844,Z6029,Z1844,Z1844⟩,⟨(R u63 Z2836 63),Z7365,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4140 u84 84) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5102 u84 84) u93 93) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),(R Z6816 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3193 62),Z7518,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z387,(R Z4452 u96 96),Z387,Z387⟩,⟨Z1386,(R Z5254 u117 117),Z1386,Z1386⟩,⟨Z2257,Z6911,Z2257,Z2257⟩,⟨Z3489,(R (R Z7752 u28 28) u116 116),Z3489,Z3489⟩⟩,⟨⟨Z687,(R (R Z4771 u76 76) u96 96),Z687,Z687⟩,⟨Z1732,(R (R Z5538 u93 93) u117 117),Z1732,Z1732⟩,⟨Z2596,(R Z7130 u28 28),Z2596,Z2596⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3990 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,(R Z4968 u93 93),Z971,Z971⟩,⟨(R Z1870 u116 116),Z6722,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u120 (R Z2926 u116 116) 120),(R Z7419 u16 16),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩⟩,⟨⟨Z290,(R Z4203 u96 96),Z290,Z290⟩,⟨(R u71 Z1171 71),(R Z5128 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2053 u56 56),(R Z6842 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3323,(R Z7586 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R Z461 u26 26),Z4513,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u62 Z1504 62),(R Z5308 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),(R Z6957 u116 116),(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,⟨Z3530,Z7799,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4813 u76 76) u93 93) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1754,(R Z5598 u96 96),Z1754,Z1754⟩,⟨Z2652,(R Z7168 u116 116),Z2652,Z2652⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4036 u76 76) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1041,Z5002,Z1041,Z1041⟩,⟨Z1945,(R Z6754 u28 28),Z1945,Z1945⟩,⟨(R u121 Z2962 121),(R (R (R Z7451 u16 16) u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4324,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1250 57),(R Z5181 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2157,Z6865,Z2157,Z2157⟩,⟨Z3380,(R Z7628 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R Z518 u43 43),Z4676,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1574,Z5448,Z1574,Z1574⟩,⟨(R u126 Z2393 126),Z7003,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3596⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4839 u76 76),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R Z1790 u43 43),Z5658,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2675,Z7244,Z2675,Z2675⟩,Z3792⟩⟩,⟨⟨⟨Z160,Z4102,Z160,Z160⟩,⟨Z1093,(R Z5061 u84 84),Z1093,Z1093⟩,⟨Z1969,(R Z6790 u16 16),Z1969,Z1969⟩,⟨(R u121 Z3059 121),(R Z7479 u16 16),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4403 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,(R Z5225 u93 93),Z1358,Z1358⟩,⟨(R u107 Z2223 107),Z6889,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3430,(R (R Z7695 u28 28) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R Z625 u45 45),(R Z4746 u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u1 Z1672 1),(R Z5504 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),(R Z7075 u16 16),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3644⟩,⟨⟨Z864,(R Z4892 u76 76),Z864,Z864⟩,⟨Z1824,Z5715,Z1824,Z1824⟩,⟨(R Z2744 u61 61),(R Z7299 u16 16),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z938,Z4931,Z938,Z938⟩,⟨Z1849,(R (R Z6309 u16 16) u28 28),Z1849,Z1849⟩,⟨(R Z2848 u56 56),(R (R Z7401 u16 16) u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4152 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5109 u84 84) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),Z6822,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3207 126),Z7534,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4461 u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1390,Z5263,Z1390,Z1390⟩,⟨(R u48 Z2261 48),Z6923,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3503,(R Z7759 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z696,(R Z4778 u76 76),Z696,Z696⟩,⟨Z1738,(R Z5549 u93 93),Z1738,Z1738⟩,⟨(R Z2611 u122 122),Z7145,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3998 u76 76) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z977,(R Z4977 u93 93),Z977,Z977⟩,⟨(R Z1897 u45 45),(R Z6729 u116 116),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u120 (R Z2930 u116 116) 120),(R Z7425 u16 16),(R u120 (R Z2930 u116 116) 120),(R u120 (R Z2930 u116 116) 120)⟩⟩,⟨⟨Z294,Z4210,Z294,Z294⟩,⟨Z1177,(R Z5136 u84 84),Z1177,Z1177⟩,⟨(R u120 Z2068 120),Z6848,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3337,(R Z7591 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z473,(R Z4540 u117 117),Z473,Z473⟩,⟨(R u62 Z1516 62),(R Z5421 u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6971,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3546,(R Z7810 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4820 u76 76) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1758,(R Z5606 u96 96),Z1758,Z1758⟩,⟨Z2658,(R Z7189 u16 16),Z2658,Z2658⟩,Z3763⟩⟩,⟨⟨⟨Z87,(R Z4052 u84 84),Z87,Z87⟩,⟨Z1049,Z5010,Z1049,Z1049⟩,⟨Z1950,Z6770,Z1950,Z1950⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7456 u16 16),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4362,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5208 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2173,Z6875,Z2173,Z2173⟩,⟨Z3386,Z7637,Z3386,Z3386⟩⟩,⟨⟨(R u107 Z538 107),Z4703,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z5454,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u63 (R u48 Z2411 48) 63),Z7023,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3614⟩,⟨⟨(R u1 Z823 1),(R Z4847 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1796 107),Z5667,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2682,(R (R Z7255 u28 28) u116 116),Z2682,Z2682⟩,Z3803⟩⟩,⟨⟨⟨Z164,(R Z4108 u117 117),Z164,Z164⟩,⟨Z1102,(R Z5068 u84 84),Z1102,Z1102⟩,⟨Z1974,Z6795,Z1974,Z1974⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7485 u16 16),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4415 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1365 u28 28),(R Z5233 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2233 107),Z6893,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3441,(R Z7728 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4753 u76 76) u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1698 65),(R (R Z5515 u93 93) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),Z7083,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3651⟩,⟨⟨(R Z885 u26 26),(R Z4906 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1828,(R Z5743 u117 117),Z1828,Z1828⟩,⟨(R u62 Z2780 62),Z7320,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34637 ok34637)
