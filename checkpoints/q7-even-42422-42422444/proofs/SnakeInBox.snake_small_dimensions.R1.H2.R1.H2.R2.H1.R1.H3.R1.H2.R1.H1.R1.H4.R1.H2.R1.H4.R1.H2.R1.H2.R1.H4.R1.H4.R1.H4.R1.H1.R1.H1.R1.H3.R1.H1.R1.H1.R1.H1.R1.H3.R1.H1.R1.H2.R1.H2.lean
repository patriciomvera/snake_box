import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s25348 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109962706092076) (lf 90117) (lf 90117)) (node (lf 3288719403) (lf 9150566957436944203852) (lf 3288719403) (lf 3288719403)) (node (lf 66526426865737) (lf 999900282681540634) (lf 66526426865737) (lf 66526426865737)) (lf 3260743)) (node (node (lf 647185) (lf 119858847760436) (lf 647185) (lf 647185)) (node (lf 9076653869361651925142) (lf 9150666044325327929434) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 4353927054535982596166) (lf 972878686393663536) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 16643981319)) (node (node (lf 48929945346057) (lf 136351656640566) (lf 48929945346057) (lf 48929945346057)) (node (lf 15369674953) (lf 855785093397463048) (lf 15369674953) (lf 15369674953)) (lf 62129454063665) (lf 13422362648)) (node (node (lf 3422904355) (lf 704576) (lf 3422904355) (lf 3422904355)) (node (lf 44535388921869) (lf 1071957875780075532) (lf 44535388921869) (lf 44535388921869)) (lf 2089201) (lf 8043618171436002656284))) (node (node (node (lf 1597603) (lf 136350985551916) (lf 1597603) (lf 1597603)) (node (lf 11216124826914795126800) (lf 128657088397396) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 50033282596890) (lf 7969849211738563002400) (lf 50033282596890) (lf 50033282596890)) (lf 3211625)) (node (node (lf 1204243) (lf 9372026952319524274228) (lf 1204243) (lf 1204243)) (node (lf 105015911211163) (lf 139654083887216) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731273498697) (lf 936859785516154954) (lf 57731273498697) (lf 57731273498697)) (lf 1080949679992307736)) (node (node (lf 120407060603027) (lf 12482773050) (lf 120407060603027) (lf 120407060603027)) (node (lf 98531217785703672605851654) (lf 7969930263337716285448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 64877763379250) (lf 126450683002904)) (node (node (lf 10846928735012479320070) (lf 1117018059967332416) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6375989319) (lf 675621314945531924) (lf 6375989319) (lf 6375989319)) (lf 3244301) (lf 9150503880653881835548))) (node (node (node (lf 188423) (lf 8855274923874838855732) (lf 188423) (lf 188423)) (node (lf 12282388643) (lf 9372062998708729348180) (lf 12282388643) (lf 12282388643)) (node (lf 1859683) (lf 118759604551716) (lf 1859683) (lf 1859683)) (lf 1026915279751708683)) (node (node (lf 29139004497941) (lf 1026920777310011446) (lf 29139004497941) (lf 29139004497941)) (node (lf 11732417495893935570990) (lf 9372063008604333998182) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 58830449360938) (lf 891817186803892286) (lf 58830449360938) (lf 58830449360938)) (lf 12080021528)) (node (node (lf 88521223397517) (lf 12482953274) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933703852041) (lf 7453151215494289850380) (lf 48933703852041) (lf 48933703852041)) (lf 7986798679) (lf 1080990361923141656)) (node (node (lf 12349390984) (lf 13422477384) (lf 12349390984) (lf 12349390984)) (node (lf 5704933443) (lf 6125039690877872898070) (lf 5704933443) (lf 5704933443)) (lf 3277079) (lf 136349911810076))) (node (node (node (lf 42334217805837) (lf 9150485879449511854132) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638307680295) (lf 1144040757645852758) (lf 34638307680295) (lf 34638307680295)) (node (lf 8634112179769926238370) (lf 8781505954281794551846) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1080966172666970119)) (node (node (lf 954862087519248530) (lf 8486457137089800208438) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1728707) (lf 7969669054559328321544) (lf 1728707) (lf 1728707)) (node (lf 69826438324271) (lf 999907975907491910) (lf 69826438324271) (lf 69826438324271)) (lf 102260353220632)) (node (node (lf 1826967) (lf 9371981919621785370682) (lf 1826967) (lf 1826967)) (node (lf 50033081294923) (lf 8781343810401557757964) (lf 50033081294923) (lf 50033081294923)) (lf 16712130777) (lf 98966515908636)) (node (node (lf 128655344099490) (lf 9150611991234194735176) (lf 128655344099490) (lf 128655344099490)) (node (lf 118761551708308) (lf 101165136936982) (lf 118761551708308) (lf 118761551708308)) (lf 3227943) (lf 819749694476828716)))) (node (node (node (node (lf 155659) (lf 9150503889449974857772) (lf 155659) (lf 155659)) (node (lf 3154468903) (lf 131955086458956) (lf 3154468903) (lf 3154468903)) (node (lf 12691760790363645214744) (lf 7969741125347505913888) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3260747)) (node (node (lf 647215) (lf 128654940913716) (lf 647215) (lf 647215)) (node (lf 12416639157) (lf 128658162139236) (lf 12416639157) (lf 12416639157)) (node (lf 127008828350631) (lf 972874283515314224) (lf 127008828350631) (lf 127008828350631)) (lf 1080989262411497483)) (node (node (lf 48930482233353) (lf 8855464076158700388406) (lf 48930482233353) (lf 48930482233353)) (node (lf 14295867525) (lf 972878683709308936) (lf 14295867525) (lf 14295867525)) (lf 62129386946608) (lf 1080973869248479256)) (node (node (lf 15235113123) (lf 14630469696) (lf 15235113123) (lf 15235113123)) (node (lf 14027432139) (lf 8191210129628363997196) (lf 14027432139) (lf 14027432139)) (lf 3195139) (lf 9371783744745506291740))) (node (node (node (lf 1409359877) (lf 8855473077860397006892) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 8855464092651374805076) (lf 1466419) (lf 1466419)) (node (lf 122060489244874) (lf 7674755349754201849888) (lf 122060489244874) (lf 122060489244874)) (lf 3309935)) (node (node (lf 1812127763) (lf 837769592020877366) (lf 1812127763) (lf 1812127763)) (node (lf 104466155389082) (lf 9150621013826612281444) (lf 104466155389082) (lf 104466155389082)) (node (lf 66528037642341) (lf 114361558171728) (lf 66528037642341) (lf 66528037642341)) (lf 819749693805658136)) (node (node (lf 120409073868947) (lf 1116994970222854202) (lf 120409073868947) (lf 120409073868947)) (node (lf 126457260597442) (lf 972852293282758664) (lf 126457260597442) (lf 126457260597442)) (lf 1859795) (lf 1080983764853276696)) (node (node (lf 88859811120685952352403462) (lf 1144040757645852736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62127843418185) (lf 720657311219318804) (lf 62127843418185) (lf 62127843418185)) (lf 3162383) (lf 8855392004271011168284))) (node (node (node (lf 9739988966106397196292) (lf 954862082686713908) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6863008549520194945170) (lf 15301640278) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7181492323) (lf 828759099599880230) (lf 7181492323) (lf 7181492323)) (lf 900818886352863239)) (node (node (lf 46732801122309) (lf 1144014369366474806) (lf 46732801122309) (lf 46732801122309)) (node (lf 17114325179) (lf 5460866824533992112136) (lf 17114325179) (lf 17114325179)) (node (lf 130857656139978) (lf 8191291221909447508030) (lf 130857656139978) (lf 130857656139978)) (lf 1116991671687872536)) (node (node (lf 87971467575444) (lf 8855419042361449857082) (lf 87971467575444) (lf 87971467575444)) (node (lf 14027399367) (lf 666609717644263436) (lf 14027399367) (lf 14027399367)) (lf 16712130791) (lf 1117021358502264856)) (node (node (lf 58827831877675) (lf 1117002666804428872) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916691) (lf 720658410730946582) (lf 14295916691) (lf 14295916691)) (lf 3195163) (lf 9150611967044938924060))) (node (node (node (lf 81000834017453136398098442) (lf 954862082821095476) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 531458844581576726) (lf 125358956118106) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 57181383442468) (lf 8191327237512327004198) (lf 57181383442468) (lf 57181383442468)) (lf 524299)) (node (node (lf 1237015) (lf 1026920777310191670) (lf 1237015) (lf 1237015)) (node (lf 15235342531) (lf 720650709586149384) (lf 15235342531) (lf 15235342531)) (node (lf 110621361578709332299202606) (lf 8191327257303536304202) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1116994970222805016)) (node (node (lf 35736342732825) (lf 9372062984415078187066) (lf 35736342732825) (lf 35736342732825)) (node (lf 58829979607107) (lf 972854491231846412) (lf 58829979607107) (lf 58829979607107)) (lf 2089087) (lf 9150395794262824747036)) (node (node (lf 24741897609229) (lf 9150620998433449492552) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106488855) (lf 8191210135125922136086) (lf 48934106488855) (lf 48934106488855)) (lf 3162411) (lf 9371765739143089799212)))) (node (node (node (node (lf 548883) (lf 11543429164) (lf 548883) (lf 548883)) (node (lf 7449468967) (lf 9372062994310682837068) (lf 7449468967) (lf 7449468967)) (node (lf 16644776148) (lf 792721502327144480) (lf 16644776148) (lf 16644776148)) (lf 3342673)) (node (node (lf 3288473613) (lf 8486529193584326639668) (lf 3288473613) (lf 3288473613)) (node (lf 136351858475188) (lf 128658296356966) (lf 136351858475188) (lf 136351858475188)) (node (lf 1108016365720846534) (lf 999903583229689918) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 774704900767711256)) (node (node (lf 50031738724379) (lf 9150620988537844842550) (lf 50031738724379) (lf 50031738724379)) (node (lf 954875284611940484) (lf 7305766411889671651336) (lf 954875284611940484) (lf 954875284611940484)) (lf 16174948529) (lf 14227767320)) (node (node (lf 29140078338053) (lf 15435874368) (lf 29140078338053) (lf 29140078338053)) (node (lf 114362968260748) (lf 7969903243938975268876) (lf 114362968260748) (lf 114362968260748)) (lf 3178761) (lf 1080949679992602652))) (node (node (node (lf 2483200005) (lf 9150666019036560490540) (lf 2483200005) (lf 2483200005)) (node (lf 3959873587) (lf 8855473099850629562452) (lf 3959873587) (lf 3959873587)) (node (lf 1826911) (lf 8191327234213792120864) (lf 1826911) (lf 1826911)) (lf 3219847)) (node (node (lf 14161191059) (lf 8855274924974350483510) (lf 14161191059) (lf 14161191059)) (node (lf 35738356244535) (lf 9371999957110039068772) (lf 35738356244535) (lf 35738356244535)) (node (lf 13282196222757368004680) (lf 1071975470918910040) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 94563771711512)) (node (node (lf 18143888236557) (lf 9150485882748046737466) (lf 18143888236557) (lf 18143888236557)) (node (lf 1646665) (lf 5903624713299868942348) (lf 1646665) (lf 1646665)) (lf 2023543) (lf 15704342552)) (node (node (lf 127005875298467) (lf 1144046255204073536) (lf 127005875298467) (lf 127005875298467)) (node (lf 132505178579145) (lf 936849887495585812) (lf 132505178579145) (lf 132505178579145)) (lf 3293455) (lf 1080949679992782876))) (node (node (node (lf 9740205143287027277830) (lf 1080962874132135988) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3557064724) (lf 16643981398) (lf 3557064724) (lf 3557064724)) (node (lf 15772459235) (lf 936849888703545382) (lf 15772459235) (lf 15772459235)) (lf 1026919677798285323)) (node (node (lf 117108525670547) (lf 8486403093894271664182) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362584112) (lf 828743704423596040) (lf 4362584112) (lf 4362584112)) (node (lf 1957999) (lf 1071961172301643838) (lf 1957999) (lf 1957999)) (lf 954863182198259736)) (node (node (lf 1319067) (lf 131953878499386) (lf 1319067) (lf 1319067)) (node (lf 114912455614601) (lf 7453160222693544607756) (lf 114912455614601) (lf 114912455614601)) (lf 16577781943) (lf 1144050653250650136)) (node (node (lf 102815948431523) (lf 126457259802696) (lf 102815948431523) (lf 102815948431523)) (node (lf 5906276434) (lf 7674593214670058078230) (lf 5906276434) (lf 5906276434)) (lf 3178785) (lf 9150666010240467468316))) (node (node (node (lf 112711552966797) (lf 8855392017465150701620) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957911) (lf 136354072559706) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892455) (lf 7969786166841337839658) (lf 1892455) (lf 1892455)) (lf 704523)) (node (node (lf 10256777044238822162438) (lf 1144014369366655030) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 14295834819) (lf 7305631303900850290696) (lf 14295834819) (lf 14295834819)) (node (lf 131957436268774) (lf 999913473465630800) (lf 131957436268774) (lf 131957436268774)) (lf 524312)) (node (node (lf 1297071879269580816) (lf 1144024264971190336) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 129206375243971) (lf 7305676342096147333132) (lf 129206375243971) (lf 129206375243971)) (lf 69826907979838) (lf 100066027552796)) (node (node (lf 24741830492172) (lf 9371999941716876279880) (lf 24741830492172) (lf 24741830492172)) (node (lf 4353854987594686316566) (lf 8191327228716233981974) (lf 4353854987594686316566) (lf 4353854987594686316566)) (lf 3211569) (lf 9150422824656682041388)))) (node (node (node (node (lf 1335429) (lf 125355869110316) (lf 1335429) (lf 1335429)) (node (lf 35737416605713) (lf 1144030862041071700) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232909840411) (lf 936849888300892192) (lf 52232909840411) (lf 52232909840411)) (lf 3277151)) (node (node (lf 5435957257) (lf 8855473082258443518004) (lf 5435957257) (lf 5435957257)) (node (lf 34088820293658) (lf 131957099724906) (lf 34088820293658) (lf 34088820293658)) (node (lf 1108016365720617126) (lf 972886383511928902) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 85767678558232)) (node (node (lf 10537361555) (lf 9372062982216054931510) (lf 10537361555) (lf 10537361555)) (node (lf 1026937276964864132) (lf 7674737322161552801800) (lf 1026937276964864132) (lf 1026937276964864132)) (lf 974899) (lf 1117009263874179096)) (node (node (lf 10773132750418740527108) (lf 17046683712) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7449747535) (lf 8781650055176219508748) (lf 7449747535) (lf 7449747535)) (lf 3293449) (lf 109961632350236))) (node (node (node (lf 10000375941) (lf 8412535051706494795828) (lf 10000375941) (lf 10000375941)) (node (lf 12550840499) (lf 9150639019429028773972) (lf 12550840499) (lf 12550840499)) (node (lf 1576312102422495310) (lf 101166210138148) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 10469212171)) (node (node (lf 7748434236364146507923) (lf 918834384642506806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956087) (lf 8855491124144743727206) (lf 69823350956087) (lf 69823350956087)) (node (lf 61030076604459) (lf 7453376422963449479230) (lf 61030076604459) (lf 61030076604459)) (lf 1144008871808172056)) (node (node (lf 17594132414476) (lf 954865381355978810) (lf 17594132414476) (lf 17594132414476)) (node (lf 57730333745223) (lf 6493920523659648335884) (lf 57730333745223) (lf 57730333745223)) (lf 8121147447) (lf 1035953265466703896)) (node (node (lf 12416508041) (lf 116561655005256) (lf 12416508041) (lf 12416508041)) (node (lf 16107839688) (lf 1071957876316946452) (lf 16107839688) (lf 16107839688)) (lf 3326229) (lf 125354795368476))) (node (node (node (lf 221195) (lf 900818887292551220) (lf 221195) (lf 221195)) (node (lf 101167217918100) (lf 1117018059967332438) (lf 101167217918100) (lf 101167217918100)) (node (lf 15504007363) (lf 1071957877524906022) (lf 15504007363) (lf 15504007363)) (lf 12214255623)) (node (node (lf 117110136348821) (lf 112162400469046) (lf 117110136348821) (lf 117110136348821)) (node (lf 5033746499) (lf 675614713312362504) (lf 5033746499) (lf 5033746499)) (node (lf 69826572574823) (lf 8191291226307494019142) (lf 69826572574823) (lf 69826572574823)) (lf 1080963973643681816)) (node (node (lf 1269911) (lf 9150611983537613340730) (lf 1269911) (lf 1269911)) (node (lf 14564270217) (lf 828747003226963980) (lf 14564270217) (lf 14564270217)) (lf 66528373178456) (lf 8412490002516081475612)) (node (node (lf 102266125508770) (lf 139651399532616) (lf 102266125508770) (lf 102266125508770)) (node (lf 5906276372) (lf 891813891356016662) (lf 5906276372) (lf 5906276372)) (lf 3195173) (lf 7822230229749414133804))) (node (node (node (lf 112161730035853) (lf 1035926877187522612) (lf 112161730035853) (lf 112161730035853)) (node (lf 101717107859607) (lf 8634112174264247173210) (lf 101717107859607) (lf 101717107859607)) (node (lf 65427989127239) (lf 7305766430581369323562) (lf 65427989127239) (lf 65427989127239)) (lf 15435874311)) (node (node (lf 13745439023113) (lf 125356540198966) (lf 13745439023113) (lf 13745439023113)) (node (lf 15369674947) (lf 8781370829800298774536) (lf 15369674947) (lf 15369674947)) (lf 1974385) (lf 136347495432216)) (node (node (lf 2885984291) (lf 14227767360) (lf 2885984291) (lf 2885984291)) (node (lf 128656552321218) (lf 7969786150348663422988) (lf 128656552321218) (lf 128656552321218)) (lf 17114587327) (lf 9150404801462079504412)) (node (node (lf 96768634470540) (lf 116561923440716) (lf 96768634470540) (lf 96768634470540)) (node (lf 48934106603545) (lf 7674566195271317061658) (lf 48934106603545) (lf 48934106603545)) (lf 3350935) (lf 11543248940))))) (node (node (node (node (node (lf 155653) (lf 9150485875051465343020) (lf 155653) (lf 155653)) (node (lf 3288719399) (lf 125358016593996) (lf 3288719399) (lf 3288719399)) (node (lf 48933972287513) (lf 8191327230915257237530) (lf 48933972287513) (lf 48933972287513)) (lf 3293511)) (node (node (lf 90119) (lf 8855419039062914973748) (lf 90119) (lf 90119)) (node (lf 9076626847213796245654) (lf 9372026973210245202010) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 4353927054535982596134) (lf 1071957878195994672) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 16643981323)) (node (node (lf 18143619751945) (lf 139650191573046) (lf 18143619751945) (lf 18143619751945)) (node (lf 14295834757) (lf 891813890416492552) (lf 14295834757) (lf 14295834757)) (lf 62129789796432) (lf 1026930672914726936)) (node (node (lf 11476983971) (lf 125351037157440) (lf 11476983971) (lf 11476983971)) (node (lf 5369339978) (lf 7305766414088694906892) (lf 5369339978) (lf 5369339978)) (lf 2040049) (lf 102265050841116))) (node (node (node (lf 106663500726404) (lf 139649520484396) (lf 106663500726404) (lf 106663500726404)) (node (lf 11216124835161333678096) (lf 131955623329876) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 423388398255423514) (lf 855771897110446112) (lf 423388398255423514) (lf 423388398255423514)) (lf 3342697)) (node (node (lf 1543675923) (lf 9372062981116543303732) (lf 1543675923) (lf 1543675923)) (node (lf 102816351084699) (lf 139654620758136) (lf 102816351084699) (lf 102816351084699)) (node (lf 66528037642343) (lf 972888582535184458) (lf 66528037642343) (lf 66528037642343)) (lf 1116978477548142616)) (node (node (lf 120409073885339) (lf 1026922976333267002) (lf 120409073885339) (lf 120409073885339)) (node (lf 98531217821735768226848774) (lf 8191291192222633558024) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2023651) (lf 136347495612440)) (node (node (lf 10847144907794593103878) (lf 1144039658134208576) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449731143) (lf 828747003763834900) (lf 7449731143) (lf 7449731143)) (lf 3260685) (lf 116558702215196))) (node (node (node (lf 319495) (lf 9150422829054728552500) (lf 319495) (lf 319495)) (node (lf 12282388627) (lf 14630469718) (lf 12282388627) (lf 12282388627)) (node (lf 6913040483) (lf 999917870841004068) (lf 6913040483) (lf 6913040483)) (lf 1080958476085461003)) (node (node (lf 46731190542357) (lf 1035927976698970166) (lf 46731190542357) (lf 46731190542357)) (node (lf 11732696719620923899950) (lf 9150666053121420951658) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 131407411962027) (lf 8781541996272953114686) (lf 131407411962027) (lf 131407411962027)) (lf 1026919677798285336)) (node (node (lf 86322065875085) (lf 1026922976333447226) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729796874249) (lf 7674512144379207122956) (lf 57729796874249) (lf 57729796874249)) (lf 7986798647) (lf 1117019159478976536)) (node (node (lf 101166882275464) (lf 1026930672914841672) (lf 101166882275464) (lf 101166882275464)) (node (lf 6107619411) (lf 828750302432985110) (lf 6107619411) (lf 6107619411)) (lf 3293463) (lf 139648446742556))) (node (node (node (lf 80999653353768227677749252) (lf 9371846808334429126708) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34638307581975) (lf 1117021358502264918) (lf 34638307581975) (lf 34638307581975)) (node (lf 1876069) (lf 8191246172719034187814) (lf 1876069) (lf 1876069)) (lf 1080966172666970123)) (node (node (lf 954862087049461892) (lf 9150539923744552026166) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1859779) (lf 675614717875765256) (lf 1859779) (lf 1859779)) (node (lf 69826438291535) (lf 8781650087062056714310) (lf 69826438291535) (lf 69826438291535)) (lf 12482723864)) (node (node (lf 1827007) (lf 9150639005135377612858) (lf 1827007) (lf 1827007)) (node (lf 50032947060803) (lf 828750301761896460) (lf 50032947060803) (lf 50032947060803)) (lf 16712130745) (lf 8412526031313100505116)) (node (node (lf 1417261) (lf 9371972920119112007752) (lf 1417261) (lf 1417261)) (node (lf 52232775721031) (lf 1071957876451164182) (lf 52232775721031) (lf 52232775721031)) (lf 3260711) (lf 100067101294636)))) (node (node (node (node (lf 286731) (lf 954857684774584364) (lf 286731) (lf 286731)) (node (lf 4228243499) (lf 136353133035596) (lf 4228243499) (lf 4228243499)) (node (lf 12691900403601495359512) (lf 7010528447911373914144) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3293515)) (node (node (lf 9961593105863934033926) (lf 131953475846196) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 136901614297269) (lf 131956697071716) (lf 136901614297269) (lf 136901614297269)) (node (lf 135805726941383) (lf 891817192172601406) (lf 135805726941383) (lf 135805726941383)) (lf 1144039658134208523)) (node (node (lf 144128933447761928) (lf 9150611981338590085174) (lf 144128933447761928) (lf 144128933447761928)) (node (lf 15369609349) (lf 999900281473581064) (lf 15369609349) (lf 15369609349)) (lf 16175194321) (lf 1117002666804314136)) (node (node (lf 1017911383730471075) (lf 1080983764853276736) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 114912724082829) (lf 7453376395475658784780) (lf 114912724082829) (lf 114912724082829)) (lf 3260675) (lf 954848888547180572))) (node (node (node (lf 2483101701) (lf 9150620983040286703660) (lf 2483101701) (lf 2483101701)) (node (lf 3691421747) (lf 9150611997831264501844) (lf 3691421747) (lf 3691421747)) (node (lf 122060489244826) (lf 8191291205416773091360) (lf 122060489244826) (lf 122060489244826)) (lf 3342703)) (node (node (lf 10134659219) (lf 102266795671606) (lf 10134659219) (lf 10134659219)) (node (lf 102816283967642) (lf 9371981942711529554020) (lf 102816283967642) (lf 102816283967642)) (node (lf 62129454227529) (lf 1071971072872398928) (lf 62129454227529) (lf 62129454227529)) (lf 837764092583575576)) (node (node (lf 981886983818403986) (lf 1144016568389730362) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 126457260597442) (lf 8781623031379431981064) (lf 126457260597442) (lf 126457260597442)) (lf 1859763) (lf 1117012562409111576)) (node (node (lf 12282290339) (lf 1117021358502264896) (lf 12282290339) (lf 12282290339)) (node (lf 12396576851988690042896) (lf 828753600833699860) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3211535) (lf 9150539909450900865052))) (node (node (node (lf 79791760533807327459983364) (lf 12080119860) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1482805) (lf 15435874390) (lf 1482805) (lf 1482805)) (node (lf 7181459523) (lf 855785095410728998) (lf 7181459523) (lf 7181459523)) (lf 900818886352863243)) (node (node (lf 83417800140907063963435012) (lf 900819986804178998) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 139650796044470) (lf 7969624018563054534664) (lf 139650796044470) (lf 139650796044470)) (node (lf 130857656139946) (lf 8191327250706466537534) (lf 130857656139946) (lf 130857656139946)) (lf 837769590141796376)) (node (node (lf 87971467575436) (lf 125356808634426) (lf 87971467575436) (lf 87971467575436)) (node (lf 14564270279) (lf 8781316788803793485836) (lf 14564270279) (lf 14564270279)) (lf 16712130743) (lf 1144042956669141016)) (node (node (lf 58827831861283) (lf 1144024264971305032) (lf 58827831861283) (lf 58827831861283)) (node (lf 14698569923) (lf 8781370837496880168982) (lf 14698569923) (lf 14698569923)) (lf 3244315) (lf 9371972895929856196636))) (node (node (node (lf 95118293049477) (lf 116560312827956) (lf 95118293049477) (lf 95118293049477)) (node (lf 531454995955236886) (lf 126458467762266) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 6778798116) (lf 972868785957175334) (lf 6778798116) (lf 6778798116)) (lf 13690830859)) (node (node (lf 47832447000599) (lf 1035927976699150390) (lf 47832447000599) (lf 47832447000599)) (node (lf 14161633475) (lf 6125039683181291503624) (lf 14161633475) (lf 14161633475)) (node (lf 132507192090855) (lf 972888577166475338) (lf 132507192090855) (lf 132507192090855)) (lf 1144016568389681176)) (node (node (lf 35736342732817) (lf 13422362688) (lf 35736342732817) (lf 35736342732817)) (node (lf 99739700883462732043010058) (lf 828753600296828940) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 69826438225983) (lf 6863008536317934354460)) (node (node (lf 26941055082509) (lf 9371981927318366765128) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232641470487) (lf 891795196571336726) (lf 52232641470487) (lf 52232641470487)) (lf 3195179) (lf 837764092986343468)))) (node (node (node (node (lf 548899) (lf 1116987273641639980) (lf 548899) (lf 548899)) (node (lf 7449600047) (lf 14227783764) (lf 7449600047) (lf 7449600047)) (node (lf 16644776136) (lf 8781442900588476366880) (lf 16644776136) (lf 16644776136)) (lf 3178841)) (node (node (lf 5435957261) (lf 8855464075059188760628) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 131956831289446) (lf 1531963) (lf 1531963)) (node (lf 1108016365720846502) (lf 104465953521726) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 819740897712504856)) (node (node (lf 10404224881745549475850) (lf 9371981917422762115126) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1026932878649868420) (lf 7674701293364533772296) (lf 1026932878649868420) (lf 1026932878649868420)) (lf 132507124760752) (lf 1026937269984591896)) (node (node (lf 55528894341157) (lf 15704342592) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465227) (lf 8191264172823892541452) (lf 5436465227) (lf 5436465227)) (lf 3211529) (lf 1116978477548437532))) (node (node (node (lf 9463472261) (lf 9372062976718496792620) (lf 9463472261) (lf 9463472261)) (node (lf 3691405347) (lf 9150621005030519259220) (lf 3691405347) (lf 3691405347)) (node (lf 52232909938767) (lf 972865487422292000) (lf 52232909938767) (lf 52232909938767)) (lf 196615)) (node (node (lf 10403111059) (lf 9150422830154240180278) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244527) (lf 9150666049822886068324) (lf 35738356244527) (lf 35738356244527)) (node (lf 13282196226605860044872) (lf 122058139566174) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 11543085080)) (node (node (lf 15944730714125) (lf 9371846811632964010042) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933703852103) (lf 666609713080860684) (lf 48933703852103) (lf 48933703852103)) (lf 8523817079) (lf 16107044888)) (node (node (lf 126456052375714) (lf 1144050653250650176) (lf 126456052375714) (lf 126456052375714)) (node (lf 131955422757064) (lf 972878684514615316) (lf 131955422757064) (lf 131955422757064)) (lf 3178773) (lf 1116978477548617756))) (node (node (node (lf 13490004101) (lf 1116991671687970868) (lf 13490004101) (lf 13490004101)) (node (lf 101716973740181) (lf 17046683734) (lf 101716973740181) (lf 101716973740181)) (node (lf 15369789635) (lf 972878685722574886) (lf 15369789635) (lf 15369789635)) (lf 1080962874132037643)) (node (node (lf 117110136283283) (lf 8633977046484216512566) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362584096) (lf 7969660047360073564168) (lf 4362584096) (lf 4362584096)) (node (lf 62129856929895) (lf 7674755370644922777670) (lf 62129856929895) (lf 62129856929895)) (lf 100061329932312)) (node (node (lf 1319063) (lf 136351925076026) (lf 1319063) (lf 1319063)) (node (lf 119310502125705) (lf 7969669056758351577100) (lf 119310502125705) (lf 119310502125705)) (lf 1144050661371723958) (lf 6641602571436743295004)) (node (node (lf 129204227498147) (lf 128656283091016) (lf 129204227498147) (lf 129204227498147)) (node (lf 48384216547348) (lf 747680008495218710) (lf 48384216547348) (lf 48384216547348)) (lf 3211553) (lf 9372026939125384740892))) (node (node (node (lf 94568470126724) (lf 9150539922645040398388) (lf 94568470126724) (lf 94568470126724)) (node (lf 105015777091751) (lf 139652607492186) (lf 105015777091751) (lf 105015777091751)) (node (lf 57731273482279) (lf 936849888971980842) (lf 57731273482279) (lf 57731273482279)) (lf 139646433148939)) (node (node (lf 12282159251) (lf 119858981978166) (lf 12282159251) (lf 12282159251)) (node (lf 15369576643) (lf 7674566185375712411656) (lf 15369576643) (lf 15369576643)) (node (lf 139654084813034) (lf 999917871512141912) (lf 139654084813034) (lf 139654084813034)) (lf 125351036977176)) (node (node (lf 1319068) (lf 13690830912) (lf 1319068) (lf 1319068)) (node (lf 129207314784459) (lf 7969759128750899150860) (lf 129207314784459) (lf 129207314784459)) (lf 572022031244836926) (lf 8412535038512355262492)) (node (node (lf 26391299260428) (lf 9150666034429723279432) (lf 26391299260428) (lf 26391299260428)) (node (lf 1777753) (lf 972859989864153110) (lf 1777753) (lf 1777753)) (lf 3244337) (lf 9371783753541599313964)))) (node (node (node (node (lf 1597573) (lf 126455380754476) (lf 1597573) (lf 1597573)) (node (lf 62126769446957) (lf 119860995244116) (lf 62126769446957) (lf 62126769446957)) (node (lf 51683154083914) (lf 972878685319921696) (lf 51683154083914) (lf 51683154083914)) (lf 3318163)) (node (node (lf 3288604689) (lf 9150620987438333214772) (lf 3288604689) (lf 3288604689)) (node (lf 34088820228122) (lf 136355146301546) (lf 34088820228122) (lf 34088820228122)) (node (lf 9076870067985174806694) (lf 999907981276201030) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 10469212184)) (node (node (lf 12550643867) (lf 900822184887844922) (lf 12550643867) (lf 12550643867)) (node (lf 1630279) (lf 7969885227341442498568) (lf 1630279) (lf 1630279)) (lf 811091) (lf 1144030862041055256)) (node (node (lf 10773348923200854310916) (lf 1035953265466703936) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5302214727) (lf 5903633724897170210836) (lf 5302214727) (lf 5302214727)) (lf 3326217) (lf 8486403079600620503068))) (node (node (node (lf 1155205) (lf 9150404814656219037748) (lf 1155205) (lf 1155205)) (node (lf 12148170915) (lf 9371999948313946046548) (lf 12148170915) (lf 12148170915)) (node (lf 1576329145188270158) (lf 972870983906312228) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 900814488306286599)) (node (node (lf 1220629) (lf 954863182198341686) (lf 1220629) (lf 1220629)) (node (lf 69823350956079) (lf 9150639029324633423974) (lf 69823350956079) (lf 69823350956079)) (node (lf 60480320979018) (lf 7674737351848366751806) (lf 60480320979018) (lf 60480320979018)) (lf 819754091852234776)) (node (node (lf 15944663597068) (lf 116560715481146) (lf 15944663597068) (lf 15944663597068)) (node (lf 48933166964745) (lf 828743704692031500) (lf 48933166964745) (lf 48933166964745)) (lf 8523800679) (lf 1080989262411497496)) (node (node (lf 12416589961) (lf 8486457146985404858440) (lf 12416589961) (lf 12416589961)) (node (lf 1728595) (lf 891794097059708948) (lf 1728595) (lf 1728595)) (lf 3162391) (lf 126454307012636))) (node (node (node (lf 352267) (lf 109963242962996) (lf 352267) (lf 352267)) (node (lf 12148162708) (lf 1144039658134208598) (lf 12148162708) (lf 12148162708)) (node (lf 15504007331) (lf 7305766428382346068006) (lf 15504007331) (lf 15504007331)) (lf 12214255627)) (node (node (lf 117110136283269) (lf 9150503894947532996662) (lf 117110136283269) (lf 117110136283269)) (node (lf 5570650179) (lf 6493929528659879837704) (lf 5570650179) (lf 5570650179)) (node (lf 62129856897071) (lf 936857581124190278) (lf 62129856897071) (lf 62129856897071)) (lf 1116992771199516696)) (node (node (lf 1564827) (lf 9371972912422530613306) (lf 1564827) (lf 1564827)) (node (lf 119311039013001) (lf 7010456379322219577356) (lf 119311039013001) (lf 119311039013001)) (lf 8121139304) (lf 9150359765465805717532)) (node (node (lf 128654404575394) (lf 8486529204579442917448) (lf 128654404575394) (lf 128654404575394)) (node (lf 119311307530389) (lf 936849887629803542) (lf 119311307530389) (lf 119311307530389)) (lf 3309861) (lf 98967589650476))) (node (node (node (lf 918828892453707908) (lf 1080962874132316212) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135802102669463) (lf 8855473103149164445786) (lf 135802102669463) (lf 135802102669463)) (node (lf 65427989127207) (lf 8781505956480817807402) (lf 65427989127207) (lf 65427989127207)) (lf 15435874315)) (node (node (lf 48929945346069) (lf 126456051843126) (lf 48929945346069) (lf 48929945346069)) (node (lf 14295867593) (lf 972852292208590856) (lf 14295867593) (lf 14295867593)) (lf 62129856913489) (lf 139646432968728)) (node (node (lf 2886000675) (lf 1026937269984591936) (lf 2886000675) (lf 2886000675)) (node (lf 128657491853515) (lf 855785093665898508) (lf 128657491853515) (lf 128657491853515)) (lf 140204310257855) (lf 9371765730346996776988)) (node (node (lf 96768634470540) (lf 13690912844) (lf 96768634470540) (lf 96768634470540)) (node (lf 66526426882121) (lf 828753601236353050) (lf 66526426882121) (lf 66526426882121)) (lf 3162439) (lf 1035922479140831276))))) (node (node (node (node (node (lf 286725) (lf 9371846803936382615596) (lf 286725) (lf 286725)) (node (lf 4228259887) (lf 126457528238156) (lf 4228259887) (lf 4228259887)) (node (lf 66526426865689) (lf 972865486348124192) (lf 66526426865689) (lf 66526426865689)) (lf 3342663)) (node (node (lf 385035) (lf 125356405981236) (lf 385035) (lf 385035)) (node (lf 9076653869361651826838) (lf 9372063002007264231514) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 131407143526599) (lf 7969849220534656024624) (lf 131407143526599) (lf 131407143526599)) (lf 17046683655)) (node (node (lf 48930482233365) (lf 8486529194683838267446) (lf 48930482233365) (lf 48930482233365)) (node (lf 15369576581) (lf 909828288926007304) (lf 15369576581) (lf 15369576581)) (lf 62129789796400) (lf 1035937872303685656)) (node (node (lf 12013854883) (lf 136347495612480) (lf 12013854883) (lf 12013854883)) (node (lf 5167988748) (lf 7453340366678639755276) (lf 5167988748) (lf 5167988748)) (lf 17047683312) (lf 8855274910680699322396))) (node (node (node (lf 1089541) (lf 8855464070661142249516) (lf 1089541) (lf 1089541)) (node (lf 16174686381) (lf 136353669906516) (lf 16174686381) (lf 16174686381)) (node (lf 122610245001371) (lf 7674737335355692335136) (lf 122610245001371) (lf 122610245001371)) (lf 3244399)) (node (node (lf 1812111379) (lf 837769590544482358) (lf 1812111379) (lf 1812111379)) (node (lf 104466155454634) (lf 8634112179761805312100) (lf 104466155454634) (lf 104466155454634)) (node (lf 62129454243913) (lf 972891881070067792) (lf 62129454243913) (lf 62129454243913)) (lf 1144000075715018776)) (node (node (lf 12550627475) (lf 1035930175722225722) (lf 12550627475) (lf 12550627475)) (node (lf 127007083520195) (lf 936823496263729160) (lf 127007083520195) (lf 127007083520195)) (lf 2023635) (lf 139646433148952)) (node (node (lf 10847144912192639614982) (lf 1080990361923141696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449862223) (lf 828750302298767380) (lf 7449862223) (lf 7449862223)) (lf 3293453) (lf 8412670146501176623132))) (node (node (node (lf 581639) (lf 9371783757939645825076) (lf 581639) (lf 581639)) (node (lf 12550824099) (lf 1117012562409111638) (lf 12550824099) (lf 12550824099)) (node (lf 7181475939) (lf 118754235842596) (lf 7181475939) (lf 7181475939)) (lf 1144008871808172043)) (node (node (lf 46732801155093) (lf 1053942375476887606) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819325111) (lf 9372063010803357253738) (lf 12819325111) (lf 12819325111)) (node (lf 131407411765419) (lf 7969903271426765963326) (lf 131407411765419) (lf 131407411765419)) (lf 1035926877187244056)) (node (node (lf 88521223348365) (lf 1116994970223034426) (lf 88521223348365) (lf 88521223348365)) (node (lf 57730333745161) (lf 7969660049559096819724) (lf 57730333745161) (lf 57730333745161)) (lf 7986667575) (lf 1144040757645852696)) (node (node (lf 12349472904) (lf 1035937872303800392) (lf 12349472904) (lf 12349472904)) (node (lf 14698586323) (lf 7010483406417541988374) (lf 14698586323) (lf 14698586323)) (lf 3326231) (lf 8486529180390187106332))) (node (node (node (lf 81000833945388945089052676) (lf 112162266251316) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 279253416822489110) (lf 1117024657037197398) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 57731139264549) (lf 7674755353052736733222) (lf 57731139264549) (lf 57731139264549)) (lf 1144016568389681163)) (node (node (lf 7822230220957683957892) (lf 9371900852629469298742) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 13624729795) (lf 8781325793804024987656) (lf 13624729795) (lf 13624729795)) (node (lf 69826438291503) (lf 8191291228506517274698) (lf 69826438291503) (lf 69826438291503)) (lf 1026922976333217816)) (node (node (lf 999903581619568790) (lf 9150666026733141884986) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 58829040083011) (lf 7010483400919983849484) (lf 58829040083011) (lf 58829040083011)) (lf 16711884985) (lf 8486313007608072929308)) (node (node (lf 26941055131685) (lf 8634112164368642523208) (lf 26941055131685) (lf 26941055131685)) (node (lf 65427317923927) (lf 7305766419586253045782) (lf 65427317923927) (lf 65427317923927)) (lf 3309863) (lf 8855256905078282829868)))) (node (node (node (node (lf 548875) (lf 116559775957036) (lf 548875) (lf 548875)) (node (lf 7449468971) (lf 139651667968076) (lf 7449468971) (lf 7449468971)) (node (lf 136903762026697) (lf 7674638256163890004000) (lf 136903762026697) (lf 136903762026697)) (lf 3178833)) (node (node (lf 1140957193) (lf 136351522422836) (lf 1140957193) (lf 1140957193)) (node (lf 16711622839) (lf 136354743648356) (lf 16711622839) (lf 16711622839)) (node (lf 135805726941351) (lf 936853188446388286) (lf 135805726941351) (lf 135805726941351)) (lf 1144046255204073483)) (node (node (lf 396334361072549908) (lf 9371972910223507357750) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 15369674885) (lf 101164197412872) (lf 15369674885) (lf 15369674885)) (lf 16175194289) (lf 13690830872)) (node (node (lf 29140078338083) (lf 1117012562409111616) (lf 29140078338083) (lf 29140078338083)) (node (lf 13758980237) (lf 8191246158425383026700) (lf 13758980237) (lf 13758980237)) (lf 3293443) (lf 10469507100))) (node (node (node (lf 1409392645) (lf 9371981911925203976236) (lf 1409392645) (lf 1409392645)) (node (lf 3959857203) (lf 9371972926716181774420) (lf 3959857203) (lf 3959857203)) (node (lf 122060489179290) (lf 936836690403262496) (lf 122060489179290) (lf 122060489179290)) (lf 3252619)) (node (node (lf 10403094675) (lf 8412553067204515938358) (lf 10403094675) (lf 10403094675)) (node (lf 855786745484361882) (lf 8855491123045232099428) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66527500738633) (lf 999917876880851032) (lf 66527500738633) (lf 66527500738633)) (lf 900814488306286616)) (node (node (lf 1286173) (lf 109963645616186) (lf 1286173) (lf 1286173)) (node (lf 15436677319) (lf 5534689831825006821388) (lf 15436677319) (lf 15436677319)) (lf 1728691) (lf 15301640216)) (node (node (lf 15503515811) (lf 1144042956669141056) (lf 15503515811) (lf 15503515811)) (node (lf 12396716465226540220432) (lf 855785094202769428) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3244303) (lf 10469687324))) (node (node (node (lf 9740205138888510980100) (lf 1026919677798383668) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3557179428) (lf 15704342614) (lf 3557179428) (lf 3557179428)) (node (lf 7181459491) (lf 891813892429758502) (lf 7181459491) (lf 7181459491)) (lf 12080021511)) (node (node (lf 83418980732527781374738436) (lf 109963377180726) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738356162593) (lf 5534689829625983565832) (lf 35738356162593) (lf 35738356162593)) (node (lf 130857655943338) (lf 972881980096708670) (lf 130857655943338) (lf 130857655943338)) (lf 100059853537304)) (node (node (lf 86321998758028) (lf 126456320278586) (lf 86321998758028) (lf 86321998758028)) (node (lf 13490512009) (lf 6272568601973985820684) (lf 13490512009) (lf 13490512009)) (lf 17114783975) (lf 1117024657037197336)) (node (node (lf 90067113590792198824411146) (lf 119860189937736) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569875) (lf 972859988789985302) (lf 14698569875) (lf 14698569875)) (lf 3277083) (lf 8855473069064303984668))) (node (node (node (lf 112710479093893) (lf 8412670159695316156468) (lf 112710479093893) (lf 112710479093893)) (node (lf 531458844581478422) (lf 128657491050586) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 6980149284) (lf 999890383721447462) (lf 6980149284) (lf 6980149284)) (lf 14227767303)) (node (node (lf 10256632912558071889926) (lf 1080963973643943990) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 15235375299) (lf 828750301493461000) (lf 15235375299) (lf 15235375299)) (node (lf 140203773485287) (lf 8191327260602071187536) (lf 140203773485287) (lf 140203773485287)) (lf 116553870213144)) (node (node (lf 10625612834976674545680) (lf 1053952271081603136) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 99740291179273090748661770) (lf 8191102043237306908684) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 69826908110942) (lf 819740898383806492)) (node (node (lf 26391299309604) (lf 8855491107652069310536) (lf 26391299309604) (lf 26391299309604)) (node (lf 52232641372183) (lf 7969930271034297679894) (lf 52232641372183) (lf 52232641372183)) (lf 3309867) (lf 837764094462738476)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119858310889516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450033) (lf 1035944469373567060) (lf 1450033) (lf 1450033)) (node (lf 136354006204616) (lf 855785095008075808) (lf 136354006204616) (lf 136354006204616)) (lf 3342681)) (node (node (lf 2214731785) (lf 9150611980239078457396) (lf 2214731785) (lf 2214731785)) (node (lf 34638576050203) (lf 136354877866086) (lf 34638576050203) (lf 34638576050203)) (node (lf 1071983720075411622) (lf 1071961177267748926) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 85766202163224)) (node (node (lf 10404368996933625331722) (lf 9150639002936354357302) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1026937276696379524) (lf 7969849198544423469064) (lf 1026937276696379524) (lf 1026937276696379524)) (lf 974947) (lf 1035944469373550616)) (node (node (lf 55528357404677) (lf 16107044928) (lf 55528357404677) (lf 55528357404677)) (node (lf 5436465223) (lf 8191327223218675843084) (lf 5436465223) (lf 5436465223)) (lf 3227913) (lf 1144000075715313692))) (node (node (node (lf 10000343173) (lf 7822239241346715402292) (lf 10000343173) (lf 10000343173)) (node (lf 3691405331) (lf 9371981933915436531796) (lf 3691405331) (lf 3691405331)) (node (lf 69825364451415) (lf 8781623044573571514400) (lf 69825364451415) (lf 69825364451415)) (lf 196619)) (node (node (lf 12013723795) (lf 9371783759039157452854) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956091) (lf 9372026978707803340900) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925227) (lf 1071978769453793374) (lf 1925227) (lf 1925227)) (lf 1026915279751708696)) (node (node (lf 18143888187405) (lf 112162668904506) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729796874311) (lf 6124985642184786214924) (lf 57729796874311) (lf 57729796874311)) (lf 8121147495) (lf 16643981336)) (node (node (lf 12416589991) (lf 112163608428616) (lf 12416589991) (lf 12416589991)) (node (lf 14027423944) (lf 999900282278887444) (lf 14027423944) (lf 14027423944)) (lf 3195157) (lf 119857237147676))) (node (node (node (lf 13422895236) (lf 1144013269854847028) (lf 13422895236) (lf 13422895236)) (node (lf 12349513906) (lf 1035953265466703958) (lf 12349513906) (lf 12349513906)) (node (lf 15369789603) (lf 999900283486847014) (lf 15369789603) (lf 15369789603)) (lf 1144013269854748683)) (node (node (lf 99516339626117) (lf 8855337975369133785142) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362469408) (lf 666607518621007880) (lf 4362469408) (lf 4362469408)) (node (lf 69826572574827) (lf 8191264204709729747014) (lf 69826572574827) (lf 69826572574827)) (lf 12214255640)) (node (node (lf 1564833) (lf 139650460008506) (lf 1564833) (lf 1564833)) (node (lf 14564335817) (lf 8781325796003048243212) (lf 14564335817) (lf 14564335817)) (lf 2039929) (lf 7822194192156302082076)) (node (node (lf 129205167038635) (lf 131954818023496) (lf 129205167038635) (lf 129205167038635)) (node (lf 48384216547348) (lf 7969786155846221561878) (lf 48384216547348) (lf 48384216547348)) (lf 3244321) (lf 9372062967922403770396))) (node (node (node (lf 112160656171140) (lf 12080300084) (lf 112160656171140) (lf 112160656171140)) (node (lf 105015777091735) (lf 8855464095949909688410) (lf 105015777091735) (lf 105015777091735)) (node (lf 61029942616135) (lf 999900283755282474) (lf 61029942616135) (lf 61029942616135)) (lf 14630469643)) (node (node (lf 12215050386) (lf 8412697182392592056374) (lf 12215050386) (lf 12215050386)) (node (lf 14295867587) (lf 7969714090555602108424) (lf 14295867587) (lf 14295867587)) (node (lf 139654084813030) (lf 8781650096957661364312) (lf 139654084813030) (lf 139654084813030)) (lf 128649974513688)) (node (node (lf 1335331) (lf 1117004865827602496) (lf 1335331) (lf 1335331)) (node (lf 129207314768067) (lf 8191120057635816423436) (lf 129207314768067) (lf 129207314768067)) (lf 17114718431) (lf 8633895967397272535068)) (node (node (lf 97318390292621) (lf 9372026963314640552008) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106603593) (lf 8781623039076013375510) (lf 48934106603593) (lf 48934106603593)) (lf 3309873) (lf 900814488306450476)))) (node (node (node (node (lf 1335443) (lf 128654404042796) (lf 1335443) (lf 1335443)) (node (lf 62126769446929) (lf 125358553464916) (lf 62126769446929) (lf 62126769446929)) (node (lf 51683154083866) (lf 999900283084193824) (lf 51683154083866) (lf 51683154083866)) (lf 3342687)) (node (node (lf 5436088337) (lf 9371981916323250487348) (lf 5436088337) (lf 5436088337)) (node (lf 32438948806682) (lf 139653681234026) (lf 32438948806682) (lf 32438948806682)) (node (lf 62129454243941) (lf 108864000032838) (lf 62129454243941) (lf 62129454243941)) (lf 1026906483658555416)) (node (node (lf 14698127515) (lf 954865381221597242) (lf 14698127515) (lf 14698127515)) (node (lf 56630687899719) (lf 8191246156226359771144) (lf 56630687899719) (lf 56630687899719)) (lf 811059) (lf 704536)) (node (node (lf 1368103) (lf 1053967664244621376) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 828744804740546580) (lf 6375989323) (lf 6375989323)) (lf 3178765) (lf 9150485866255372320796))) (node (node (node (lf 1220741) (lf 7379535397975390371892) (lf 1220741) (lf 1220741)) (node (lf 12148170899) (lf 9150666041026793046100) (lf 12148170899) (lf 12148170899)) (node (lf 17114587355) (lf 972874282441244708) (lf 17114587355) (lf 17114587355)) (lf 11543085063)) (node (node (lf 29139004465171) (lf 100061330014262) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638576148527) (lf 9150666050922397696102) (lf 34638576148527) (lf 34638576148527)) (node (lf 60480320978986) (lf 7969885257028256448574) (lf 60480320978986) (lf 60480320978986)) (lf 900818886352863256)) (node (node (lf 17594132365324) (lf 9150539925943575281722) (lf 17594132365324) (lf 17594132365324)) (node (lf 57729259986953) (lf 7010429357724455305228) (lf 57729259986953) (lf 57729259986953)) (lf 8523800663) (lf 1117018059967332376)) (node (node (lf 12349472934) (lf 8855392028460266979400) (lf 12349472934) (lf 12349472934)) (node (lf 5839167571) (lf 972858890352525332) (lf 5839167571) (lf 5839167571)) (lf 3211543) (lf 128653330300956))) (node (node (node (lf 614411) (lf 8486403092794760036404) (lf 614411) (lf 614411)) (node (lf 12349513876) (lf 1080990361923141718) (lf 12349513876) (lf 12349513876)) (node (lf 15772442819) (lf 7674701309857208188966) (lf 15772442819) (lf 15772442819)) (lf 102260353220619)) (node (node (lf 810733704834072708) (lf 954863182332723254) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1630403) (lf 828744803935240200) (lf 1630403) (lf 1630403)) (node (lf 69826438324327) (lf 8191327255104513048646) (lf 69826438324327) (lf 69826438324327)) (lf 1144014369366392856)) (node (node (lf 1826971) (lf 8855473085556978401338) (lf 1826971) (lf 1826971)) (node (lf 972891882211819656) (lf 7453178237092054122508) (lf 972891882211819656) (lf 972891882211819656)) (lf 8121139288) (lf 6715425576528734748700)) (node (node (lf 128655344107691) (lf 8634103157169387765832) (lf 128655344107691) (lf 128655344107691)) (node (lf 14295916693) (lf 972878684648833046) (lf 14295916693) (lf 14295916693)) (lf 3162407) (lf 9150395803058917769260))) (node (node (node (lf 139275) (lf 1116991671688151092) (lf 139275) (lf 139275)) (node (lf 7010591510958326464662) (lf 9371981937213971415130) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 57731273252903) (lf 8191327239711350259754) (lf 57731273252903) (lf 57731273252903)) (lf 15704342539)) (node (node (lf 18143619768329) (lf 128655075131446) (lf 18143619768329) (lf 18143619768329)) (node (lf 15369609417) (lf 828753600028393480) (lf 15369609417) (lf 15369609417)) (lf 62129856913457) (lf 954873077803057176)) (node (node (lf 3422871587) (lf 1117009263874179136) (lf 3422871587) (lf 3422871587)) (node (lf 128657491845314) (lf 936849886958714892) (lf 128657491845314) (lf 128657491845314)) (lf 1148553160883421374) (lf 837755296893321244)) (node (node (lf 11611226252) (lf 1117004865827684428) (lf 11611226252) (lf 11611226252)) (node (lf 48934106505241) (lf 936849887898239002) (lf 48934106505241) (lf 48934106505241)) (lf 3211591) (lf 1116987273641459756))))) (node (node (node (node (node (lf 548869) (lf 112161729380396) (lf 548869) (lf 548869)) (node (lf 7449485359) (lf 128656551526476) (lf 7449485359) (lf 7449485359)) (node (lf 66526426767385) (lf 828753601639006240) (lf 66526426767385) (lf 66526426767385)) (lf 3195211)) (node (node (lf 647179) (lf 126455917625396) (lf 647179) (lf 647179)) (node (lf 9076653868811560468630) (lf 126459138850916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 131407143526567) (lf 8191327243009885143088) (lf 131407143526567) (lf 131407143526567)) (lf 17046683659)) (node (node (lf 48929945329673) (lf 8634103147273783115830) (lf 48929945329673) (lf 48929945329673)) (node (lf 15369674957) (lf 936849886690279432) (lf 15369674957) (lf 15369674957)) (lf 62129789599792) (lf 1053952271081603096)) (node (node (lf 12013887651) (lf 139646433148992) (lf 12013887651) (lf 12013887651)) (node (lf 5369339916) (lf 7969849200743446724620) (lf 5369339916) (lf 5369339916)) (lf 3187075) (lf 9150422815860589019164))) (node (node (node (lf 872488965) (lf 9150611975841031946284) (lf 872488965) (lf 872488965)) (node (lf 16107577516) (lf 139652204838996) (lf 16107577516) (lf 16107577516)) (node (lf 120410684874907) (lf 891800694129475616) (lf 120410684874907) (lf 120410684874907)) (lf 3285391)) (node (node (lf 5570207763) (lf 7379535399074901999670) (lf 5570207763) (lf 5570207763)) (node (lf 104466155454618) (lf 8855473108646722584676) (lf 104466155454618) (lf 104466155454618)) (node (lf 66527500755017) (lf 999913478834339920) (lf 66527500755017) (lf 66527500755017)) (lf 810742494416699416)) (node (node (lf 14698373275) (lf 1080966172667019322) (lf 14698373275) (lf 14698373275)) (node (lf 13423403202) (lf 8191327221019652587528) (lf 13423403202) (lf 13423403202)) (lf 2023603) (lf 14630469656)) (node (node (lf 10847144912193109417990) (lf 1117019159478976576) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1712209) (lf 7969714097152671875092) (lf 1712209) (lf 1712209)) (lf 3326221) (lf 8486457122796149047324))) (node (node (node (lf 1122313) (lf 900818886352961588) (lf 1122313) (lf 1122313)) (node (lf 12550824083) (lf 1144034160575987798) (lf 12550824083) (lf 12550824083)) (node (lf 6778806339) (lf 828755801064947750) (lf 6778806339) (lf 6778806339)) (lf 819754091852234763)) (node (node (lf 46732801187861) (lf 1116992771199598646) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200551866551) (lf 9372063014101892137072) (lf 140200551866551) (lf 140200551866551)) (node (lf 129207851638955) (lf 7969930293024530235454) (lf 129207851638955) (lf 129207851638955)) (lf 1080962874132037656)) (node (node (lf 720662262378037388) (lf 1144016568389910586) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 468422745127460934) (lf 8191020978444014092300) (lf 468422745127460934) (lf 468422745127460934)) (lf 17114800375) (lf 1080992560946429976)) (node (node (lf 1400875) (lf 1080973869248593992) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 7969714098252183502870) (lf 14295916739) (lf 14295916739)) (lf 3162395) (lf 8855464061865049227292))) (node (node (node (lf 81000834017446539126980612) (lf 9150503893848021368884) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 531458844581576742) (lf 1144050653250650198) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 6980149346) (lf 8191291208715307974694) (lf 6980149346) (lf 6980149346)) (lf 5771886603)) (node (node (lf 954862087519248516) (lf 12214517814) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 14161600707) (lf 828747002958528520) (lf 14161600707) (lf 14161600707)) (node (lf 110620845065368920025317422) (lf 936859780147445834) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1080966172666970136)) (node (node (lf 1318945) (lf 9372026955618059157562) (lf 1318945) (lf 1318945)) (node (lf 58829979623499) (lf 7969714092754625363980) (lf 58829979623499) (lf 58829979623499)) (lf 136905708208312) (lf 8855247889082935050268)) (node (node (lf 26941055131661) (lf 8855473093253559795784) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775720983) (lf 7969849206241004863510) (lf 52232775720983) (lf 52232775720983)) (lf 3326247) (lf 9150404810258172526636)))) (node (node (node (node (lf 286739) (lf 9150539918246993887276) (lf 286739) (lf 286739)) (node (lf 4228243495) (lf 9150666036628746534988) (lf 4228243495) (lf 4228243495)) (node (lf 14564360392) (lf 7969786161343779700768) (lf 14564360392) (lf 14564360392)) (lf 3244369)) (node (node (lf 2214731789) (lf 139650057355316) (lf 2214731789) (lf 2214731789)) (node (lf 16711622837) (lf 139653278580836) (lf 16711622837) (lf 16711622837)) (node (lf 131407143297191) (lf 972881985465417790) (lf 131407143297191) (lf 131407143297191)) (lf 1144050653250650119)) (node (node (lf 1269787) (lf 8855473083357955145782) (lf 1269787) (lf 1269787)) (node (lf 1026937276964864194) (lf 1071957875511640072) (lf 1026937276964864194) (lf 1026937276964864194)) (lf 132507191877809) (lf 116554004594712)) (node (node (lf 55528894275619) (lf 15301640256) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027432077) (lf 8781541968785162420236) (lf 14027432077) (lf 14027432077)) (lf 3318163) (lf 1026906483658850332))) (node (node (node (lf 2483134469) (lf 9150638997438796218412) (lf 2483134469) (lf 2483134469)) (node (lf 3557187603) (lf 8634112170965712289876) (lf 3557187603) (lf 3557187603)) (node (lf 120410617757850) (lf 8781587015776552484896) (lf 120410617757850) (lf 120410617757850)) (lf 3187075)) (node (node (lf 12013707411) (lf 8486340043499488362550) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 9150639028225121796196) (lf 1564735) (lf 1564735)) (node (lf 66528037642313) (lf 118759604682840) (lf 66528037642313) (lf 66528037642313)) (lf 954857684640038936)) (node (node (lf 18143888236565) (lf 8633977048683239768122) (lf 18143888236565) (lf 18143888236565)) (node (lf 15436669122) (lf 5682263784414951669772) (lf 15436669122) (lf 15436669122)) (lf 135255098540210) (lf 15435874328)) (node (node (lf 15503646887) (lf 1117024657037197376) (lf 15503646887) (lf 15503646887)) (node (lf 12396716465226540187664) (lf 891813891221798932) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3260687) (lf 1035913683047989276))) (node (node (node (lf 9740205143286557491204) (lf 1035926877187342388) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3557179412) (lf 16107044950) (lf 3557179412) (lf 3557179412)) (node (lf 15504023779) (lf 909828290939273254) (lf 15504023779) (lf 15504023779)) (lf 12080021515)) (node (node (lf 99516339626131) (lf 8412616117599299239990) (lf 99516339626131) (lf 99516339626131)) (node (lf 35738289045536) (lf 5903624711100845686792) (lf 35738289045536) (lf 35738289045536)) (node (lf 129207784521898) (lf 8781623061066245931070) (lf 129207784521898) (lf 129207784521898)) (lf 900819985864507416)) (node (node (lf 87971467526284) (lf 128655343566906) (lf 87971467526284) (lf 87971467526284)) (node (lf 119311039013063) (lf 7010438364923710062604) (lf 119311039013063) (lf 119311039013063)) (lf 17114783927) (lf 1144046255204073496)) (node (node (lf 90068884478223274941366282) (lf 125357748158536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 828753600967917590) (lf 1744981) (lf 1744981)) (lf 3293467) (lf 9150620974244193681436))) (node (node (node (lf 112711552835717) (lf 8486457135990288580660) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015777091763) (lf 131956025983066) (lf 105015777091763) (lf 105015777091763)) (node (lf 1876194) (lf 8781650069469870669862) (lf 1876194) (lf 1876194)) (lf 14227767307)) (node (node (lf 10256777027746147745798) (lf 1116992771199778870) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 13758963907) (lf 7010483398720960593928) (lf 13758963907) (lf 13758963907)) (node (lf 1144046262788374758) (lf 972891875701358672) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 5771886616)) (node (node (lf 1297054836503805968) (lf 1117002666804314176) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 120410282221763) (lf 7010528436916257636364) (lf 120410282221763) (lf 120410282221763)) (lf 69826908110910) (lf 7822239228152575868956)) (node (node (lf 26391299309580) (lf 9150639012831959007304) (lf 26391299309580) (lf 26391299309580)) (node (lf 4353854988144777773126) (lf 8191291199919214952470) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3178801) (lf 102266124582956)))) (node (node (node (node (lf 1204357) (lf 9150566939844758159404) (lf 1204357) (lf 1204357)) (node (lf 62126769446959) (lf 1117009263874195540) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794139) (lf 891813892027105312) (lf 1794139) (lf 1794139)) (lf 3211615)) (node (node (lf 3288473609) (lf 9371972909123995729972) (lf 3288473609) (lf 3288473609)) (node (lf 34088820293674) (lf 139653412798566) (lf 34088820293674) (lf 34088820293674)) (node (lf 1108012517094375590) (lf 936857586492899398) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 900805692213133336)) (node (node (lf 10404369013426299748362) (lf 9150666024534118629430) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1026937276964814980) (lf 8191210127429340741640) (lf 1026937276964814980) (lf 1026937276964814980)) (lf 974931) (lf 1080980466318344216)) (node (node (lf 55528894275589) (lf 16643981376) (lf 55528894275589) (lf 55528894275589)) (node (lf 6376005711) (lf 972854492306014220) (lf 6376005711) (lf 6376005711)) (lf 3260681) (lf 7822320292945868685340))) (node (node (node (lf 1122437) (lf 100067638165556) (lf 1122437) (lf 1122437)) (node (lf 12282405043) (lf 8855491114249139077204) (lf 12282405043) (lf 12282405043)) (node (lf 69825364451407) (lf 1071944679627227168) (lf 69825364451407) (lf 69825364451407)) (lf 139646432641031)) (node (node (lf 14161207443) (lf 900819985864589366) (lf 14161207443) (lf 14161207443)) (node (lf 35738356211759) (lf 9372063007504822370404) (lf 35738356211759) (lf 35738356211759)) (node (lf 61030076801099) (lf 130854232637544) (lf 61030076801099) (lf 61030076801099)) (lf 1116987273641295896)) (node (node (lf 17594132414484) (lf 9150503897146556252218) (lf 17594132414484) (lf 17594132414484)) (node (lf 44535120453641) (lf 6272559594774731063308) (lf 44535120453641) (lf 44535120453641)) (lf 8121147479) (lf 17046683672)) (node (node (lf 11879637129) (lf 954873077937373256) (lf 11879637129) (lf 11879637129)) (node (lf 16107839692) (lf 101165002719252) (lf 16107839692) (lf 16107839692)) (lf 3227925) (lf 8855419025868775440412))) (node (node (node (lf 106507) (lf 7822320306140008218676) (lf 106507) (lf 106507)) (node (lf 101167217918100) (lf 1080989262411497558) (lf 101167217918100) (lf 101167217918100)) (node (lf 15772475619) (lf 101166210678822) (lf 15772475619) (lf 15772475619)) (lf 837769590141796363)) (node (node (lf 117108525670533) (lf 9371846809433940754486) (lf 117108525670533) (lf 117108525670533)) (node (lf 1597507) (lf 5903633718300100444168) (lf 1597507) (lf 1597507)) (node (lf 62129856929839) (lf 7969930297422576746566) (lf 62129856929839) (lf 62129856929839)) (lf 1026920777309929496)) (node (node (lf 1826977) (lf 8855464078357723643962) (lf 1826977) (lf 1826977)) (node (lf 14027399305) (lf 6272586616372495335436) (lf 14027399305) (lf 14027399305)) (lf 66528440295513) (lf 94568469331996)) (node (node (lf 129205167022243) (lf 136352864600136) (lf 129205167022243) (lf 129205167022243)) (node (lf 5704925204) (lf 855785094336987158) (lf 5704925204) (lf 5704925204)) (lf 3277089) (lf 7379508371979579588652))) (node (node (node (lf 112161729912964) (lf 1026919677798563892) (lf 112161729912964) (lf 112161729912964)) (node (lf 135802505339063) (lf 9150612001129799385178) (lf 135802505339063) (lf 135802505339063)) (node (lf 61029942616103) (lf 1071957877793341482) (lf 61029942616103) (lf 61029942616103)) (lf 15301640199)) (node (node (lf 18143619768341) (lf 9150566945342316298294) (lf 18143619768341) (lf 18143619768341)) (node (lf 15369609411) (lf 720650714149552136) (lf 15369609411) (lf 15369609411)) (node (lf 139654017663206) (lf 1071978764487688286) (lf 139654017663206) (lf 139654017663206)) (lf 131948912050200)) (node (node (lf 2617548835) (lf 116554004594752) (lf 2617548835) (lf 2617548835)) (node (lf 119860459299010) (lf 828759097855049740) (lf 119860459299010) (lf 119860459299010)) (lf 17114718399) (lf 8855256896282189807644)) (node (node (lf 11812577450) (lf 9372062992111659581512) (lf 11812577450) (lf 11812577450)) (node (lf 66526426882133) (lf 828750302701420570) (lf 66526426882133) (lf 66526426882133)) (lf 3309887) (lf 954857684640202796)))) (node (node (node (node (lf 1597587) (lf 131952938975276) (lf 1597587) (lf 1597587)) (node (lf 11215908654132681342992) (lf 126458065109076) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 51683154018330) (lf 101165808025632) (lf 51683154018330) (lf 51683154018330)) (lf 3178857)) (node (node (lf 5436219409) (lf 9150666023434607001652) (lf 5436219409) (lf 5436219409)) (node (lf 105015911276715) (lf 136355548954736) (lf 105015911276715) (lf 105015911276715)) (node (lf 66527500755045) (lf 1071965575314260038) (lf 66527500755045) (lf 66527500755045)) (lf 1035913683047514136)) (node (node (lf 102814874558611) (lf 102260353269818) (lf 102814874558611) (lf 102814874558611)) (node (lf 98530627489893313900199942) (lf 891787499989942280) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 679987) (lf 125351037157400)) (node (node (lf 56628540203047) (lf 1080989262411497536) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449731147) (lf 7969669061156398088212) (lf 7449731147) (lf 7449731147)) (lf 3195149) (lf 9371846795140289593372))) (node (node (node (lf 73735) (lf 102266661453876) (lf 73735) (lf 73735)) (node (lf 12550856883) (lf 9372026969911710318676) (lf 12550856883) (lf 12550856883)) (node (lf 17047478490) (lf 114361557975076) (lf 17047478490) (lf 17047478490)) (lf 11543085067)) (node (node (lf 46732801122323) (lf 12214337590) (lf 46732801122323) (lf 46732801122323)) (node (lf 69823216705591) (lf 9372026979807314968678) (lf 69823216705591) (lf 69823216705591)) (node (lf 60480320782378) (lf 8191246185913173721150) (lf 60480320782378) (lf 60480320782378)) (lf 954862082686615576)) (node (node (lf 88521223397525) (lf 9371900854828492554298) (lf 88521223397525) (lf 88521223397525)) (node (lf 57730333810761) (lf 7305577262904345001996) (lf 57730333810761) (lf 57730333810761)) (lf 8523800631) (lf 1144039658134208536)) (node (node (lf 11812520072) (lf 9150539933640156676168) (lf 11812520072) (lf 11812520072)) (node (lf 6107603027) (lf 720658406167543830) (lf 6107603027) (lf 6107603027)) (lf 3227927) (lf 131951865233436))) (node (node (node (lf 1155085) (lf 8855337974269622157364) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 1117019159478976598) (lf 1499191) (lf 1499191)) (node (lf 15772442787) (lf 855775195645329446) (lf 15772442787) (lf 15772442787)) (lf 1026922976333217803)) (node (node (lf 954848892909928580) (lf 116560447045686) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1663171) (lf 7010438362724686807048) (lf 1663171) (lf 1663171)) (node (lf 69826438324303) (lf 972886378143219782) (lf 69826438324303) (lf 69826438324303)) (lf 102258876825624)) (node (node (lf 1564823) (lf 9150620990736868098106) (lf 1564823) (lf 1564823)) (node (lf 1663051) (lf 8191048000041778364428) (lf 1663051) (lf 1663051)) (lf 8121024600) (lf 7379508363183486566428)) (node (node (lf 1053944578930204834) (lf 8855464086054305038408) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14564368533) (lf 999900282413105174) (lf 14564368533) (lf 14564368533)) (lf 3211559) (lf 6863008545114027376684))) (node (node (node (lf 385041) (lf 1144013269855027252) (lf 385041) (lf 385041)) (node (lf 9076653869361651925158) (lf 8855491117547673960538) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 61029808136231) (lf 936849889374634032) (lf 61029808136231) (lf 61029808136231)) (lf 16107044875)) (node (node (lf 48930482233367) (lf 131953610063926) (lf 48930482233367) (lf 48930482233367)) (node (lf 13758963845) (lf 7969786148149640167432) (lf 13758963845) (lf 13758963845)) (lf 62129856716849) (lf 109956934729752)) (node (node (lf 6644097059) (lf 1144030862041055296) (lf 6644097059) (lf 6644097059)) (node (lf 1679437) (lf 972878683977744396) (lf 1679437) (lf 1679437)) (lf 2089209) (lf 837755298369716252)) (node (node (lf 11812577420) (lf 119860458373196) (lf 11812577420) (lf 11812577420)) (node (lf 66526426882073) (lf 972878684917268506) (lf 66526426882073) (lf 66526426882073)) (lf 3227975) (lf 1144008871808335916))))))
set_option maxRecDepth 524288 in
private def p25348 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xefc21046038086180c6c08d5f1b06002c0d14e0f80ba0e7c3114e0d85ba0d2c1934e0b807601d22fec59f0bf9382616c833d1c0f0c846e0804c8583081416682c09c0b115c2644e039b82012a700c03300e9375613180ec9ac307940bc81ce99cb0164021820f1ac109c61a780f504e20c9a66ac45f1ba9122e24583970742334a245cce5072a3352242c485091614ba174c53d07860fba13dc4711a4109c6138827b05cf0ba4173852e9ac7358c0d14da584c636942e081a08b6f378418841a58b6e06926ffc23704a901ce01d80729bfb369c0324dfb8a1e089a6fcc595009537de221846a9beb105c08b4d7f81be039c05782548b6f35fc19140cb80c6032c2db85a09b6f01446db83aa9be70d042ca80509be308b414b4def85ba0c9a6f6c021062537ae11882989a6b080c23b84fd1a6a068a6f4c3ed01e117c616e832e839f08042f881ce9bcf361c0284de59b0e01226f1c38f00ed17a602d81e502f217a26f0c2e305c214ba6dfc0491aca377a6dac22b049936a61d483829ae70efc1e84d6787be103a142c0fd1bbd09f613e85270509356e0d38d2f9afe0c822f4c2010bd133f60218d5a8c63010c6b94587808a161a0e6c05b039918be1028d668c5b083c6df462b80ae36a2314ccfd132d05ee104817a8c4f0d04697404d807e0132024c03f0091013e01f804e809700fc025411380b2044a0d0c0430341019e02b8066839f016c0e7411580b2045208bc059022d0c86022832080c7015c031436d80ba0db218fc045063d0c8e0228322834b010c0d241a9808606a20d3c043034d03c602080f081df0104077436b80ba0daa032c05700c901a602b80688b6f18b42db46238c5e36d22fcc5f90c5518762fc86228c3717e430e46158bf21852308c5f90c21186630d86288bb7186c2ed45d98c4e18622ebc6270bad162631885888b1b18c42ec40158b1a00522c5c58b002916262c480149bbf02a4076c04101d9377617283269a4f00dc69345e98bd2073a6edc5430a413766084816e9baf0164052812f0225375622e80229ba702ac07a4dd1840a026c166821e9b4b010c1318da48b2b165431685d502dd373e1a783b89b9b35ec2fbc61b0bed171e31785c69b97015c04881eb005e018a6e4c0a301ee03b26e3c01f062d371611685209a3f00dc68f45af8a7a15ba0d1c0430345022e2d7808a9b87010c1318d728efb0f0c68d476b8ed60ae43be416d859a05b26e0c5fb0b2136766ce81709ae735cc0454d778bfa181e31886068b5300fc04585a90c5e164402680051ab517fe0458d7701dd16b604585a90b5a18bc31685910bfe012c003831e9b7f01646df45e584c617926dfc0a904c635f26dec5450a4135866b0808a9b77022c2d4862f0b2201326dcc03f01fa03ba6dbcd870c1d36d62d4808a9ab7356c0d14db381d6251a6d7c03f1b5d36c66c385f280a300fc0284daf805601226d6c03f1aa9359e16682228bcb00fc6bd861b0bca068400780051acd35ee01f85990b8635ea6b9cd73034d36ae2df85ca9ad700540458d6b0b1117b630d85ec8c0b17e430245ab8b56022a691c08b075e348c2d44da9807e0234031804b1b4f361c2d04da5815203b20e6c2950399368e02d81cc9b4305440a74d9f856a0b426cec5bf0ba9366e30885f90b4d36662f6861b0b49365e1df840507a516c62d8808a9b2b03dc1274d33845a093a2f4c5e91a66087a6c9c49f0ab5364611882bf0531363e11682989b1b0efc2904d8b845a09322f5c1cf011635ac2f545e18c5a17826c4c5d51b0f18b42ca4d8581fa05b26bec041011635dc07845f18bd617c41104d75806a01522cfc6310b3d355e6ab822082f7016c021817b1afa073c2ef86310bd535ce6ba85e08bbb010c6be458f806600d40a645878bba17942c3858f0b22180c6b94d838b5a022a6b9cd730099360631685fe9aff179430d86029afb05ec0d14d7b8092000c0764d798b3e17c631885f08b7f18b42df4d778b7e35d631685ac8beb163c2fa4d73800e0c822ddc62f0b7535c6020802b012a03f46aac049011635542c845cd8c4e17326b7c3490625358e6b185dc9adb18bc2ee45c98c6217222fdc62f0bf535ae31885aa8c13173431386089ac335842d84d69811616a42c385d102dd17062e086270bc5359e07680491acb16ec6b1c62f0b2116d631885b49ac306846afc58f0bc9357622284ba9ab71794045858f0b61356610f8d57811617bc6aac62f0b51354e01c80729aa314cc2b74d4f8a7615ba6a6c5330ab5352e08881369a9314cc2b84d47842a0b426a2c53f0ae1350e07582689a830a9c154824503b534fe297801d003e118269ec18903b534ee29f82b904cd34e61fa8d37877a0f42590c017003e0c4258dc2e506ed2c6658c8b21066a2c6a58ccd2f164a0ce458c4d3584421774699c62f0bdd34c62978489065d34be19f8333163d34b631385c09a5708e412a4d298a92159a693c35900a9349605580de9a4718bc3064d1d85be3472690c34906530b741944d1f86ae015268ec38906ed346e1b3841a9a33060c0ec4d1786ce12fa68ac43708460e7c2b64d1386ce1082688c48f1a01343e29b8d0d87fe1572685ca2307ee293a684c5390ab9341e1e383c9004534162ae85190499340e11882b1052d34060c181b299ff0f0c20d4cfd93020fec4b54cfb843607b267cc3a91415) (q (ReplayFast.packedGroup 6 0x28845268a9b11fa3dd61fb8d089ee710ac0e883cd038e22241b7835f1c26008c18588849edf14741274f678a360f427acc4d91a9d0a7608781c706be049c14e8f6f1eb2385c2608f6712753dc610a81fe853b0d7c0e3883f1112130428e829c9edf385c4a74f6d8616008a7b5ce13151612fc5474f699c26130450e87b91ecf1474063824e9ecb0314063869a9ec7031c1284f61856a0b4a514ce13145a12fc5144f5f830607827aec0c707b13d6e4428e1311113d6670b87829eaf0f4c7aac51f049d173e1cf85ce8b4708142d14df3813237ca7a9c49f1e253b4e04c8ed29cf7010c73d4dd9812a376221dc39708753d461aa8d669b4b083c6d24e79805639e2740c3a31d0139d624f8e749b5702a46d544238786108a0e6c20b039918be04d862e8c57009c3154e55893a39526e4c0411b913d3e11c82a49a7b130c69e4f4d9e8e01da7a5c2df06f10dee1bd837900420bac71b81de9e9306ec2894f478032076a7a2c51b08413d0e0918f41885614b41554f3f80b2016c70b4f3d82463c8a79dc23f04fd3ce60628e929e6f12a42af4f358a7a15b22d6c5ad000200347014f338a56125a24cc0fd09313cc629682829e5f35940254f2d84720a9a795c1e51ba1381e26284f08b0f381c2c34f298a8214dc29e8ac099b710d43be4aa9895612942578aa893d72c944f584d313e12c9626c84d513c92c66227849093d31c2c251870482ff05fc58c462782fe2c943138b2882ff336c0bf49df893a12ac25489e893b727844ef89da9e4f05dc10781a09e4b074c0fe4f23878a10aa790c52f1bc23c7e22d80229e3b060c0ed4f1b88ba0dc42644e678052399a78cc1d503ed3c5e102809f0a02348a039c1f500e53c561fc83ff14493c4e29a855a9d9708ac290460988fe3b2a1b5c36b0c120452788c14100e93c3e27584949e1b026c2ff4f0b8b3a0192784c5db03353c1e1f680ee9e0b0e2468e8f039c9a0c42780c21b05a93bfe1c680749dfb05dc0d04efb8392340a77cc4d90572353a77bceed07713bd65688baf066e2ec2779c5c50c3610ea778c19304a1336e19d833d066e33ba2eec2090bb9335e28c824e82ff05fc1a0834319bd05fe66b834519b505f60bf817d0a413bbe227846e8933083c2f244958932148c24a4eed8a22070a775c5330ad93ba61b984c89dcf05dc7684ee5856a3522771c2d906d53b860c9846c87ab0ef41ea4e07802600147034edf8886119a2fec5fd00c9326e19b8c9a9dbb03141ec4edb979a2bec07e8c049db314ec26c856c99ef2c2407f8adc99c703dc56e4ce199c203f40818b9c99c32e9407c8bc281e306a42e080f098df160c1dc4c6d96162f7c07c8bb498c733846368c6308ea31ba670ccf719c211dc6714cf788fa11fc67b4ed78572351276ac44f092d3b4e2cb8601066e0c7c003804a898f131426384909da3080c67e45878b0e068a767c5290a5a062a766c1771d9708440d14ec9806601526d1c38d0c170b7c1bb45ed814a04cc08a45cf86da139c30c860a8b470a540f385a30226000c0078da28b47173c2e685ed0b46073400280629b4708046d14ec7815203c2762c0410b613a66176852e90db00f4189831707be0d723d2ce9909cd1d8e17683788d3b1d8c436869d018a1e92436c0c1018e1c4a3b1c6c30ec6030c4364ec380c204f2760c5350ab13afe22284669d7b145c1e94ebb88d214542ad4eb98a661562725ce4b049d3ade11e80d304b53ad6269844909753ace17983050045371e00b8dc69d630ae4169407b807601ea6b1cd6300993abe0618e929d5b150c22485209d5708c415f8e829d5312a42ad4ea789a215ba5d1cba5174604c459d4ea5818a093a751c5390ab53a861158e9c9d3f08ac1274e9d8182093a74dc4e91d3318642d843638326362a1b0c36106c635aa74bc44508d13a561b384ba9a8715146a14e93877a0fe41e94e9186ce1302704c39b1c113a3e29c82689d1b08c41274e8b85620b4a744cd6501d93a1e01d807687df145428d83ee9d0b13746a74e8383920a5a0c3c187031214ba740c47f064539fe05485fe9cfb01741ce86229cf7083c6c14e7982ee066273bc1f500ed39d625684a913cd277e25184a7093e277a739c3bf083939c6222846a9cdf086c1684e039c060c7a136cb4502022cb2132c2650a3209b2736c027070201926d1c1e700c636646d14e6b891e06ca734c0a9022537961df8d1a8b4337942d04da79b4e018a733c0970091399605180a9165d17fe02085fe9b57044c6d580ee9af30e8c23a8320844335e41104e6385420762730c061070d397e25e8e5d855e071c1524e5b886e137c2b64e5980e2053a72bc4430a413956221846881cf0a3c12b40e181ce005c0704e5389aa15ba728c07103fd0c6628e846a861f0c3c00d83189c9f00ec1c682df062139361e283e09c9714742334423886a108a724c2b50535391e02b805b1c4539162998e269c8708ac15c82689c8314a42374e3f83aa0aaa71ec3f707a512fe26a84be9c7711442644e3986e610a271bc123085538d622a80229c6714cc2ae4e3187a6145c2ae4e2f8a2a119a716c45508a6008a715c3c5085138a629b855c9c4f0fcc2ae4e2581b2096a711c21b03dd3886063813a9c3f0fdc2ae4e1d83aa132a70dc45108dd38660ea82a49c2f08b414e4e158a6215722bdc57b054d384e22284c09c23) (ReplayFast.packedGroup 6 0x137a828c23f058e0a9a827c23f058e0a927d4c4d10a093d1e7a18fa91e8d41360f58250a09714dc2ad5049903a2a24823cfff11f92a1627b851291ef23dc4c682b9150941160c9846aa0871544820c45b0a5d40fe21a8a50a07b3c74152503b83b60aaa106c20d1ee540e615481c70981335e05d8cd6a06f14ac15250359c9a40ce16f9031807a0c4a817c4ad0ab5335e66b855ca05b38cc2ae8535152d40ae22a846ea053377424a50279ffa2082812c6fb1a1e261a682c03d01b921de7198d050326208a361c6c31a1e21da811c1c71fe60b42810c09b1dcd407e11583f3049e02ec726501d9d3e342405d83f307c1083610683c5024e10aa80dc2b905a1406611f854b0a5d401680282d0855b08fc1565017877e0ef45225015888a3b2c3f1501383260c6618c824c841b08347b95011821e071c155500f8a6a1572800c4dd0a7615b27fdc07103f93fe621a8a489feb06bc7fd4fef832634127f6c22905493f7e1fb8a529f5703147184e35821e0aa26edceef15463d3454a4d398a4e14ac248497b87da2d1a106c581041921261fd855c853b08ac6ed420d9e96083414e8fa90f450a7614e8f4b1fbe0dbc3fb44df85aa137c0f947f788de0c2c71a4799855e351a14ec5830539137e09a8250853b0d7c14e8f4b041a289c26f87990fee28847fe897a8f330d7c14e8f4b041a289c42484df90d6288440684df1ffa28aa26fc5330ab6137c50e84ad1371137e1d884df05aa085428984d11aba287226fc1690e2108362c18f4b041a3ea417e84df0f8634e471984010f3134e63ce8d390f653ea6091842b0a5a0a9c1c68fa182aa052a75cc5510505137e75c84df0b06265a26fcfa1053a3ae4106835f09be160c1af8a9b1e9a3e967778a9489bf031c54e88231d3e240c11f84de9f433e6c75cceb9018e3d2c10682fd1c623d8e1fb840113813ae67a5820d05fa223c42d84011d72129c778ceef110d38862a88fec85ff109c297420d85fe3e8417f820d053a0d7c7d28e211de23ff48004697818a1a5a778c5830ed10bfe10682ff0f7a048c215852d054e05540a480bb1fdd0bfe106835f05fe3f3c710cfab1e850bfe3dc8123085614b47d482a702aa3fe40a4420d9e960a7417f820d1c423bc47fa81931ec53fd62c1882e9de3160c5574e21818e3fba106c29d1e960bfc1068fa51ffa3fd226fc0c704a2093c28e84c1038e07a40f28e2105a2043c15782ac841b0d7c14e8f4b05fe031c10684df1d3e3bc43f144df818e3a7c47c420d818e13e411f900f1c26357402d81c7041a3d041528ef1021e0abc7108137011e1fe40638ef1104618f416884df1aad403e0638fa91c610bfe44482ff0b06223441b8d09201b0fdc43a42ff8b063f7c1b7835f110a384c6ae81c71e82109c446823f111e137444385510a5e116c01182ff10b612b475f500b8a86364a6fbc1931bed4026030835f0709401e1158d3aa00b0854289500389a23e72800c5830eb53ffe0c98db49ffb064c7384e9985d63a627fac58310413e6e2c1888c9e9b112426e84ba9e8f3fd47a38f4d02463e6a7fdc5511e753fe605d8e309fef0eec1e941f1832601840f84ff5803a076a7f9c21503ed3fc674f89009d83127c7604fef9f1238c27f6c1af092d3fae0638fda9f9f3f3c7f4c55d0a2e0f427f3c22503ed3f9615782d09fc707147f0ce0103fd3f7e1e6812908553f7602f81fe9fb73d541eb4fd9818e38c214ec29d1e953f5e17283789fab0f0c2904fd3857215c214ec29d1ee53f46299853f12013f3e1fb87ac9f9b08fc16282a4853b0a740938f4083f701bc0fd4fcb8aa614ba7e4c1690e593f1e68383e105be03440114fc5886a106a7e1c53d1f8310d42b84fbf8a960a342b34fbd9a1223f27ddc2df00453ee6203872c9f6f0bec2094fb39f66274a775c4351dd53ed605680dc9f670fec5264fb18612008a7d7c10f1c2d3eb60b382d29f57071c7094fa987ee29227d3c0c51b2d3e962c18a8c9f472a742998f890ab93e862c18a9a9f3f08940ff4f9d8a7e0ae42b74f9b81c605327ccc1af09293e5e00f801b01c50bb6176837c9f2b0b1c2a7857c9f27044470b4f459e8a130224dc54d09353e460f08f8f831211ba7c6c1e100420df27c5c4a31a993e261fb8a4c9f0f0abc2b74f859c3e21d27c1c10f054d3e0621a8a4c946f110c24e8466945f28bc51b4f7f8a921242517c4d9145d279e26a84dd13cd3df626a84dd152528c626a84dd14613dee26a84dd1131189e21a8ed682ff05fc3134f77886a292a34ac0c7018a1a5214ec29d1ee70b7c1be4e3d877a38f214ec29d00e23dcc08e814d08560f340f0801901c53dce0388f5b8246052c215852d14530554153429d853a28a47ad4f6d89a628d27adc42b0a52071c1af8a2108de3dea514c29d1eb628a27b4ceb90ab214dc43f4f5b885614a40e3835f1eb611bc7b44f5b86be10ac29481c708de3d6a514c29d085628a44448f731326071c7b64b25964a27b27b6cf6d129e0ad454e4f7391120eec2bf8a4d0f7a38f454d4f6d9be2253a514c42b079a14b41538a291ee53dae1fb8e289c7b031c71e4a2983a2071c7bb82c906de0d7c7b58a211eda28a27b5cf7705920dbc1af8f7d1eda3daa7bec7bd018e0b1474f88fc9ef7384c50e4f79818e3a7a7bbc58306de0d7c011830b058a3ddc7098a1d149223e47ba8a8c9eef))) (q (q (ReplayFast.packedGroup 6 0x429e0ac80f5003a40ee123903aa1470abc73750a1818a094284cc28f0acd424e1af8e129e9b420484383c51e99421e0918d411c6d039e06c80e69fcb111425e4f89832609327a3c0c51d3d27e611583c31b7926d6173832e889b05240a5803901c5100e20189c107f21c021bdc37b0859044e7a38113024626d46a0844c82fb0ef4521411382fa15fc08940b7816e03d20bec17d0aaa044a1f2c823153a086c7c4810f1fca3cb20bec3e502fa22048408a7082fb27e417e8113136a27e41f2908110d60efc0be508184720a3c12a49f993f2044e0898f47847242447a349f9a10e27e268bc2391e9e27ee0ad82aa93f3345c1f289b510ca27e450689ff04720efc85089fb021e10d420e4d1787ca26d468b9081142628845138cdb1435420684089cd080641ca840c3bf21020f44201c3f508061c72840c9d313b242044e0509181aa096a839c23907b23ef605d825a9a2f223c44488811a2e160c44543e584960f927d9c019003a038a7a6c1231e993eae8528fa7807605327d1c4d51f39146e10d850487cb0f942bf851a9e9b14b41e6903b0032424228dc51b21253d162698a968a37048c08789b51e8a146c7a68f891f46290c79c87269f470efc689841d1f1f10d44fd4f89941a428c5394f4d943627e468983c31425146e5108a6d153a0efc28d4f47a13211ba7a2c11f2109384626a853f0ad936ae26a856c940f02ec0a443e587ca044a226c1231e8e10b21f2c1232125044e089888d022626d4435826b9ed621d20bed073021e3e3c12282471d65044e843817d022629c20c6c1ad092d044e50389b504d6113454d83bf025a0a4c50586830d0220848538d1b021e41444808db5045606440c6824f14a20f940894a0784d62a6c1df8a0b154640fc68d444d9ae609ae4da8a2482fb05f4135444b880a3eaa135c9b514363dac521417da10e112c0be8a07077e3844689810f20a23dac82988111ed60efc6898059025a0a4c7d38dab11ce08ac290824d049e09ac22681910086044a708c3bf1e8a4144087841d086239047d94a07940e38447c48fbc9c2320741df9051209e043c2c081c71c22107454c84311326086c7ca81ef09a20e04283417d9f463d347a283bf1a2601640968293210610141fb8dab21561a14481822b0a7209ac126817d049d42ae6898059025a0a4c29988e7045609ac126824f008605f60be80310225420e6848f819c66240a7a2c8d91e8a34227a6c23f1f460efc8418a0d1c663d161fb89fa8a373e0420e444b936a04b4149866f0cda203451089f906ce3d345138f4511be08ac29c824f049a06440c681130a3613040f4838482271484689844b014a044a7a2d051209e043c0e38f449e9b26d451083671e9a162e7778a1e8227044c2e6858aa153031438550a7941642345388d1315354286850903aa14b01dc0a65083a106344a851c3bf1a25428600c80210621427e01b81be9e8b27e450d8a2106ce3d1284ec3670705426e6a68a26a13311542299068a127424c23750978a7e15ba84ac22b0a72099a849c52b08aa40ea848c0e320dd423e29a889ca11b29c4845c3bf1449422683082a4a0ef42247b19076a113284c51283fb1371421e18582f720d20074842c2f70fed41de4eb83f514a1397e29985390a6a244a4dac9b51b5308e471249b5860e0c0472f90770b0226d444088651112222c6d4885aa0ef0c1c4da9076a107043c7c7d03b1f1e0aaa840c4351a3541fe224907d89a612f283dd05f111941e62798490a0ef220443a88651112336c4474f699ed241d636083ff10e941ce44088651a262222838c87b1a1e1b1a837c2a720db05540a44f35895e21724dac9b51cbf0f140918f35085d26d64da857f1cbd3e1e83082a69cbf0c1c18089b50b023e1c8328e5f20d7419c82f5069a0c2008c08f903aa0cf419c1ff84071381419e38083fb0e39419608d90509cbf397c5385061848a091c011505fa0a615727c3cf87153541762ae90558a7214dc45e50538a6e14e44734fb3847e3e54163854f054a34f42974f8793a6212452649b5936a3e0e79e81231a813cd61838f4a9cbf2a7c50589d71b530d9c6d44d4f8892137472f8d4e9bb715440d7844f092528267c1841c936b26d454e8a73060e0c0450689d906ce0e0c1d48aa10b062a8c52988498a6e21224dac9b51bb6282453784d513123cd47ce88f29e6b290c29e8f8720b528261838ddb136a3cd41838a089e6b135468b89fb1c6b10d479a4d1789aa0d9c68b90530976071c157851b0552043c6894d9589aa36541b390551c6a14fc82e89809b2b25cc7ce88d8941328241b38d949bb729b44c98a4d0a7a10d476b857120be23f24dac583136a29c418089cd20c23bbc53549b5860e3ecc2c18ddb06ce282c18089b520c23bbc5025061894e35326edc5831bb60c047778f4d20c1418e1938496a0c328144e88e331a9a0cfc1c14fb38b062a6c71983011f6535060b18d40a0bf0abc82d505d886a15b282ac8ff11e6135425f90530976071c157851b0552043c2104e35897e414c0e382af1c6a41527e2c3c31f89365633f8a6f154226547a68a93089e417447f822b0a7e0ae476b82691f3a396c168824f05a610d40518d9509c23c3282ec23f0aa214bc52783bb1f89416e11f905982360a9a82bc4d50b5d415615c88f30846239a829c4d5097614542b744df8436) (ReplayFast.packedGroup 6 0x3e0e0ad8fa09e53008c08f8f8694c33ca45304ce39ae62202670c1c91c9131c66708aed19c62b4261ec31d14cd30ee0f282d096f313ac2654b739a3240a25b4c15d02c60a9a0f3c1e718e22de40f48c3c83cf079c0f281eb16e5079e5b481e718751f7e15c82b50fbd0a6615a82988fef1fdc090814a973f04847c14a4598822dfc0f58c80941329145048a6295c324b4200893a95a72b845d38ad301fa2e7a869c0a301dd2b8657a8ae102062f1a57ac0f701f22bd2245c39d091543461758376a19f0a0c866c15f04fd432e81f8a7094db3ca453650b7a16e20ca721c53f1c8543261f68e7ea18f25a41588918a18b0f3409090c386f210ba860c11d085542fe068811f20dd42f62758e3aa1771544834d0810a5d411e8239068914f0ad445350b98052012a2e7c4b90b9d42de56281c912d142d619a8343160542ce237852b04a942c60ec84cea14f11bc295845308aa096c847c0cf0045423611d823d004541ee17c907aa10f397c2ae5081848242026f1c03b1bc542061218022a0f7036482f4df3821237ca834c929057e231a82fceb704b608ec011496392c613744af505b995615ac646417d87a235cc0be505981b2097282bcd07004603441f0505380e20e42454c2b5057222a2375c2b10dd5286e509843514354126393891d886a1c722d6c0450b5922ee48e82bf1175411e15c82b5116540f608e842ea04f0ad414b5015815e02c42974fdf856a3d627c1c3cd0855298629a8a609e83156c6a6908e9e3f075478f81231e823df60b182a89e3f3c7c0ea8ffa9e3f0754228860b099d25de4bb83f712ee1014377497792ee0ffc37643f9947a1d341fc8a648e1f100438746b1901a0fdc20286b08e1f101c3874d8d893e12a444c4d41824610ba536c53b14bd29362508abc94130d9c4fe4a07812a013226bc8310326227a135c2b91cdd08ce16490588227127426984d6811f08cc089826b011e2a3440eca4907fe1cb2135c2330226023c5468e29149108d605d83e0846709ac11c82331112207411f9046846709ac12382450a5a08cc11a8a0707e60f8406b8a091ffa1acc011840705e22002504c23304d614b450383f307c2035c11a8239048a1b04834840705e2216a503ca07046a1114135823f208a2822503c26b047208d411f8a06846b023c1358239204e2232119ca4d046609ac11f82351ffa20343f188150a720efc80a4a4d84661114135823f047208a441b886b0a7208d46c68880846b08d41354a0990223c7c3f14877a0a6156a135cd41141209ac7c18a6d022629348249065153a10d443b4a0994123df44088d0f0d653df67fe8d409e3f342472dc3ff0d65116622c8f1e941335040479013104121de1e18fc3055e2822135c26b1e9a08ca0c6c45b031909ae135823310ee35067be8d4120ea396a7bece251ef93ef609182a69efb350472d8f4d8c4e284c1ff87109cb7396c7198d409b2f1acc6cb880c9e770ffc39b4e5b9cb6350479d8e2520e93cee72d8d4104d63b467ef8a269cb7396c712888f011e419483d4e5b9a8209ac6cdce2914a53506047888d1c4a08ca1bdc551035e116419284968467044c0478a8d011e2084119888d032639c454d42358a5a421a119c08f15361114410826b154608e46cd899706f629c48468d4f04663cec48042338d0614fc15c8f9d0a42396c1688fc305a61384119823504323b4413285ff01ee03fc1e9437b8472048c79682ab1a820554216837b071a052a79dc2891a55366e0478a2484d709ac0898d9b143a3dac5244f0b8a6e14e44744e939a12383e71488e89b3709ac089808f151936561c98d6a8d0b366c1d544d79d2e14140f28fe48983071c26884bc84d7130404784d70d0a09ac8328f6b10223ffc473426b8982023c26b826b0d09281e68488368d0b023c54d8a51111a1a1483289008d0b0ef42228dbc89af289450985371d52135a2b9c10f140d1306260857320ca417c313c40507ee1c722b9c4c1011e294411c87351f7a3a4a260c4c109af160451144c1811e28942548a13011e10448328711214e237c78a80eb17e5023e089808f0b062a2c7a68a69098223e404781131512419454784d51492416c21a853d055e15ca260c08f0226263c2c18a8b151215fc7d18a8e811f023c40e90811112064c7a68a6d1b6a23f48328a9d149a416c1f2c2af1f850a2e04585d90871039e11f903d1e75023e047857f1e9a039c82d82af0b06130414583e51f86293c737881087cb0f9441144c1933226247e1898081cf160c26084d72162039c31384d51f3a38d4473462792063ffc44744c1933226244c08995117e10d470843e59ffa223a145ca4314de415c53940e791023ffc479408f8472039c11c8f4d07ca0a2c04743e5902a42cc406408f9e9a023c260857f0b06189c73781951b2a0f9451344c19efa25e2047c5830afe3d3485a84c1011e135e41187e31f46207a260c23905170a2c12a408f9e9a15fc2c190b5216e3d3c0e3808e832b23cc15c8a72811f0dfc222812d09823f943138f0109aa135c67d8e230d0a06540478e0f1e1542de2c182af1cde189e55088ff14de189c52750b5933226244c089951b5714f421a8daaa167204435983f91ae53df64c08f7d07f21bc2858c8ff1ffe222a7becd7313113d167be8f45154136f61158dbca15f064c72a50ad886215c2855c3671c25)) (q (ReplayFast.packedGroup 6 0x1fac15f87fe8fbf1f7c3f482b10fe51bae36586eb0df51b2e36586dc95db306c576810117851f668238fa08eab45ac45f8753857e2482357c101020e04245cd46a7812a3612348c6910d4e1d5406287528d4f030406187d88d231abc34880c70d4d039601e80e4a2e308442d450eb89d643aa8b7c011063d1d96155815b05491a7e34f87a7018a1d92365c6cb0d9945b641b87e3032623e28b5c2b5057222aa453c2b9114d261e472893f056225fa4a3c94711e20ac44c35169806e015274ac4491d29459e0d781c2a2cb06bc0e051638892134c0e484bca2c3305407e8bd6a2bf03e45d642cf82d20b3a799c5271e65457630e85e6a2b706bc24b852b04fd3d8e2a684571ec50926010801f049145660d7822522af06fc8aacec903fd41062a69040a2a70f2c89349fb83ea27ea6c6c1d121111b4601181291f0d1aee0ea822f80ea07f205ec22f017a093a349c6bb0da2031c3494893893e1d02448cd8d1122128c44951518a3a09328a7ce1f0e5d37066e09090a29b080c0d1514b871e382a2fec09321220e042fe51498f82031c512514789461cea8a2c6c903261cf28a1c4050e5d1da63d580c50ed1450643e80c50e4544fe3a180c5113544f68248736a2771544143513988ae132a89bc45709da132a89ac1f70f323d3a811c2b12046340a897c1c71fe5387e70f872d0b021ccc2bf8735095244bc2ad513389a23f92898c159050d44be29b871ca25b0ac41684d31842a34c2895c1af225313b422b91288507057c14151298a9a124a893c42f224b05742144ebb83263aea891c1d105553d8e27684909bdb00646f64e1f9c3e113c183871105ee0bf48928f631a12300c36a4e1f8afe1cd4891871d0a6e387c1808710a24716043998701224612bc8925123a24644962bf8734a2471c342c087330e020ea41d9855508261c0467791218662419a88fc291037944760108019211136c66d88daea23712a43e25119806601da88ac2bf04620a5a5e6c4d509790bfe17f82aa96f3115c5bc4affa22a2bfc5e6444783d6004c00385df0b1a066c22384669bff0a246ff511789d6381288ac1351799356e10781a6935311f41078d5a924b26a449282bf118533de26281da97ef02340264bd5835e06f25e6cb63025e2d6257fc13317ed16962ed85a495f733dc08480fd17b92b6e56d810901fa2f5256dcafb15b52b6656c810917992bee07f8afe95b32bec07f8ad8a22702a4077511181520452887c18703b14436212860aa217105c3054ba181fa2e82884c4f3092536c66d8821ea20f0c4c00f80dca20b009c0255101802e4402881c05b00b22d5a2f4cb39166617a459b5101803e0c4a6f0c021003e09246f04d9d9b3a03b26acc0f71675080602d820103ca356287fc09d02dd43f60a98148a1f700d407150f981ea005c02a50f785ca0cba301c603064200340098cfca1eb26643e181690e6d43ce7a5842ea1e30dcc21750b3851e42ca3b1c5290ec610ba30bc0d91c9910e621c81150b92185a877c1af21db1544875c457092543a60e38df0a1cb0dd421450e38f821a6c68787aca1c334040de40b39f0e02cc01150dd88fe11dc64e4dbb807e36ea85ec029014a04bc04a811521c2012a852c3e721a542461cd82d9063d41361a48dee83bb07740ec818909913e4626284f29da711442654bcd81fa2f32763cc5304c6323a73fc0bb1a6539a622b8e1c8af7149c29281230af638da727c41115a518261d181770c1138c607c80f715ed380e29585230505365e1f68bfe9a8308c415882669a633f940e381f69a5f07547a74cf39c3a075481b4ca3872a3b4a245c4310915321e2628f8c98fb0b9c698436180ba0d82304c47f1a5e18225ffc0fd1da60cdc6968db90022000c7014b9580b239fa542d04d05a9298601e8b2101bd1fde8158eb28b9f00f41884455845a3a721b5cbb3161203e45ee411982320bb6237852b04ef4244853411988aa0464139c0711f3d082615a856e82331154183845504ee0c2c81582f7004611bc2948451089e04645cf8121085e393c0ab87f68233438c0ef85230a5614a4011832b02320bb421f9077014210541bf812d041232646568ca317fe0e8416c841906d50826079843f20ee10541bf84f9017202ec542827309ee298463e8c690412173a530d07714c241dc71890ca950b02ec21f9077082a04b414381b5150a0e3c0f38b951046432c6cb881494c3298455145cf98fa337467a8cf318d233a423e82d90b9d09de22a902b011e0c2c17b827706e635041e6802284ef023c22a82f706160c1c20a8451052640ac0968f2920c2008c08f906f0156405483b843f04ee42f47278f8284ef0cac2a9825f04ee2f745ff8c99195a39a41f685cb0b7e3b1a22ad02b08aa08947f3846f03fe14ac291845308a200ec2db90bf1f21300e2a881af20c52e565ca8c7d190e300c66585a38122168a718ce31143520f615a883c88ab3bbc87290d91c36077486e82f9061a4294068908108aa008a852c30d2149115622a90e78356062a852c0771b424292872d0dd08de0c3422a90e383660a4402a81c0a1c317242c94a6d8a6629b286fc48d0a5d1b2e15a86ca94c329842ae50dd9d0e11bc29585230b6e00f486dcda10299436670d808ea1af419c71950bfa0c242fa83dc30d20f542fe85f8022a1ab13ac0f050c7807a038a7d0d0c71365) (ReplayFast.packedGroup 6 0x2cf4131801304f236942e18d2d000a357c2cb804908e2356a009c02b166a022410f80951662054c5968157168e055459e8013167e025c59c807f09d22d2c1a7826c8027098c23e833d07da26a400981a4843f02240158b35043e2cfc23e833d0c06083c59e82b709e209866b28050843f00ac59a8089043e2d0402e826104f613a415b8b3d05822cb4193801f04e22cea160c20f04c618c4238832c856f05540af8b3101fa2cb213dc21f1682017404482231f4109b628783b8844700ac59a81a9168e0d141114261843e2d0402e802b166a06a45a3808906620d3c5a284e9044701442c88d870b7639ec59e815f02b62cb41f38e6501dd087e1a48ddc834f13a40158b350086355402c8b2f02b2056c0d3417588ae13142494089810206a45a3839d16820224198821e811302245a5808103522d1c1d08b3f02ea16441ce8b4100a217cc27441a980562cd40b0816302ae2cb41308b3c81130204044802b166a0e941cc8b4702c2058c0d3c5e5167905d66b685c70b7602240158b35035211c42ee81a3034e2cdc0ba800f04462cb41318b3d02aa058c5988b471b720e741f38b411bba0d3c5a2422382b205845978b47073a2d0417284c503c20df41498df4835302040158b3504462cf40d48b4702c2055c596826189322cc2111c163168e06a61ce90f7168100ae0d48223166200340a9815102ae0554564826d165e2d1c59e807f00b22d2c59d81b516922ce45998097040a00ac130834306d9088e16181a901fa01fc2748095165a2d2c59d815f02b205840da8b3d165e2d1c5a48b331672081402c802b044609865a18261167e0cf41d08dba84c3123c1a7832c844700fc1a183971e2d087e1c483b4835317a40d4809b012e0796598800d159106a623d8b3b03722b245a48b33007e0b041308599168e17d42d58b3d040a39f45a081a9165a054c59882cd1e5637442398b3703c62d2c0c18cf683532cec0dc85ab167a081456482c10b3217d45a48261168e361c01f81a9166611ec2e385bb04f6088c5a58b3102a20adc732821f1e0e079459f8d11166d16ae23d85bb0352057c0ad84f1165a399459f827b01de2d2c4bd8e6a856f054c0a8815504f22cb45978e65167a0adc15880ef00b2045c2198d8289e3057c0ad8163165a39947838b4688f7164416082c288e7081c86442c1969217a404b82c100a10126024804f01320cf45a18d21167d06a659981a90bd109e60a98151165a377c59741a983522b24015825f012e01242c885bb050a2cec13c8b49165a36fc1118961165d0a160aa815f02b62cc41428b2c86db0e5c6dd42db8b8a1814191426182c2058c0ab8b2d04462cc2100cb4509d22b240068b3101fe2cb459d8159037206ec5978b3516922ce459980590086083c0bb82cd013636bc67e8ce5040216ac2f7847108f611cc1308b370c0e18bc27c850109e2381c29084b516820b6c1c3836c8bc7054c5988b3b02122b240ac8b2f00b205845a383a5169206e40dd8b3516722ccc23b902089d32d14136810902a62cc203fc4e900fe2d22274c3a507322d1c0b0826c80ff01fc59a821108ee17dc596826d01fa2cc40a8815702aa2cbc7328b47167a01642b58263034e18c42f185e7013234b42fc8b431bd213a459f84f91b9d17de108815316620254160892480ff00fc023827b00fe35f45968b3d02b2054c5978b3100b202543118b3b0bde45c21ccc3a307320e7c59f8b43168217ce1a78ddc85830cc419e8def167d09ee13d815516620b0407e82c383522b2213dc1a9159209ec02c8b2f02a22cc407e82c284f72b2459e82130be603f459d8b31036a055c59c8b4916662d1c04b84fd00560e942b58ec51b76186419e834309d22cfc13d8b428be72b2459e82c3166217cc0158b328be7055c5a383a5042601046aa80970bd3373459c42c384462d22160c1a902c62d1c1d2815b165e0164564809500fe2e52111cdcd04450a161428b2e844717cc5a58ac9012a2cf459c8205059a361412f82c31af615a42fb85f505823744111829303c613e468c84f3096a17a26c2cac9167a0b341028095166600ac6d881e303ca2cdc0c18d111a02076c59f8471098a38245a045f39592025459e8dcd167213f431785f31b0e36126e6c1b516750b0e04a82cd1b9a0b0a8b8c1b516720b34864c4fd044535f60aa815f02b6058c5988b2d165e2d1c04a80fd00b22e568648b95167d01fe564807f04262cf40aa815f02b6058c5988b2d1cca2d1c07e8b33005601242c885bb1b723c1c1f38fa1167d2e565ca83e71f4125ee6be848f12f535f6010832f12f725ec59f41a983722cea006cd27168a00dc5a480551a3e0d345a1800d167d03c6020826301e2360c6be85e1001e06a2078c009001603c27d0ce0d1689348e1cb8d229b5f08143114d859b5e2cca6b1c58308252e6e23e8b4892f7058c4bd41a1801e0682006caff072a01145cd800d02aa2cf478b8bc297372bfc1ca8b9b063e0fa40a98b2c973736043078aff072a2e6c5e1cb39174706ec59d4b9b813e14041d74aff866e0ccc5648d271689268e68f8ac892c30544598495b87123d2a492c47722e200040058d628bcb2cb413685e4924708c474148c195fe2e8a457c92512c20ac448948ad921a268c158895a8fe71fcc46082bf12451fce15c82b511591fa649282b9056a22ba3efc7df0fc2)))) (q (q (ReplayFast.packedGroup 6 0xed20d0c5bf0bc206846ea4acb80760b7c1c68312959310941be4221812208840314ac38a4a3cc255ec56b1d352ace06b80d108b1279616e8d6e89b7127c4f24217842e136c2824aa985622932553c0c3174d0a8e26c850283f70a8c0fd9060950717c41ae4a4d8462350a4f9c1110839277e15a8fc293b7256c71549b789423b7a4d4cd4102f6340a4d1ca8302221f4a2efc5df157a137456145df89aa136455d458995822b1c2698ac4888f4584580419982ee010c0f5802f00ae177c223859f0b1a16246e580bd033125ee03081f292c313b4702492588ae116c0f0470f924a0fec3874925924a0ffc20289b6924b1bf41fb86fe8807100c4dc871107fa284a45ec3df0c2d17ae02d85ea90e3075c0c547a9980e2f3c07e8afc8f1705a46a54767a2a211a2375c2610a5243c236fc35f1c551b2e1ac830e8d8b12ac25489f68d3f03f407f8aca8c5f0e545ff462d820a43fa313c1032179186e06080c50f151866892812a8c2f00f47cb831485cf0b9c19346058032007406f460381aa033c22c45ff8d3e17fc06180c70d8917fe38a80c110dd17e615882bf12e117de01c80748beb43d40b98c1a8be7423429745ef915222f22f4c4cf1b4607f22f3d0cb154507960f28aa90bce12b42538aa68bcf2aa45598463155229322f2c02103b1178e0ea81fc8bb303540d245c5878e300a263d11716f22c6c26345c38a96159a2d5c4eb1cd116a6846825a8b3305a416945878a6e290a278c01f00360372274c4e9018603143b344e98f520304438447b9e2a11ec2028a128933450c50f447b9e2a2942239cbdb176203e4583436b88e61cd2083c36b08f62e740838adc88f7040407d8ad088e7189c38843e58a4a14b4140439986ce107a1b6cafb15d90ade11e80cf04b509ee292827b06da0adc1cc8e3307e60ffc1f0847301b21cb480986c087330adc13d83991cb638ca1ccc2b70a4a149c1cc828506da09ec71983f307fe419c17883030e4e415c0e883e505490ade292836d04f60adc43a80d908f50ade15b8525203a0db21ccc36d04f60e644a084990176036469988748933149423dce4507c10e661cc8d0f0dc50e6615b827b0a9a0b0c1cc82bf227a35121ccc2b706da14941cc83f307c2185c83a80bb1d1911ce1fd83010e0110ee70d90f2873338cc13d436d8a6215741b6862714250db6298855d07ee343c388434f84d20f9c6a242c387fe38ca160c35507c10ade2a888e70daa0ffc70a428596d238da13dc54d14a63cec2a88d09120509e60ea84ce84e3036c0d2426186e6133a111c0db04b5087e0708c7084031b2c37582b9057e1b7a0f2c9db1cea277c4f941a980763eea0d3c0951b2d069611c825a833f0cc46ee40f1869a37ba045c3550769022619e8d7880ff13141be40498b2e0142015c42b06f9004e24390de801b0e4c1d54005812a04240254001800a2b2400083310026069c59f4005800200145a18013167e0d047d04001800a2d0c0448001072e2d1c00681a9159100360028b4300020e4c5a08013167e00345a283531bb900360158b35000a2d0c0008397168e058c59e8161165a098c0ab8b3102ba399404480ff034a3672000c005168602240158b35009200345988001159203c403f8b3d02be056c0b18b2d1cca2d1c045819f168a0f9c2ff80ef0422171430a861b0816354421d419f80022b2400981e5167d022e0788005168602240158b351ab206ec5998ee7167101fe0028b43011201240008ac901e200345988013167e00ac59a8043041e022c2eb819f165a06940b8807f03cb0d4c0d3c327003601520d2c2cd178501fe03f8b44833f00ac59a800516860224078820f1b8503c60028b430112004c59f802b166a017402c808516822cbc172815902b605745968b3d168e03c41f3832706a62d12000c00d166200145a1808900562cd40cf805900020024597815902b62cb459e80fd1e5e37520cfc00d166200145a18089009200ac59a85a9041e080c59e82b700a2165c2eb82d102e100360028b43011201240158b35001a05440aa8ac9165e2cf402c820f0b51022604c809d03c901262388013167e0124564834d00260cb459f404988e2004c59f808900920cb2044c02b166a083c0cf8b3d056e0984142404980922d142748b49044600040d3404980260d2c59f401380562cd40248b2d02be2cf410780051686054c598809d00262b2419b83951736161a009c02b166a010c0028b4300922cb40a98b31013a0e540ac8b2f00b2057c59e820f1b061784044801304be43e2044c00516860e540248b2d02b22cbc02c802b166a010c0a98b31013a057c59e820f011617646c18d8102c22d1c1988d2309f20d645a283e308760c8c740856908e213d45a5407f8402178c5a54049800a2d0c1ca802b166a010c03f8b31013a01241f68b4702c6057459e8b2f041e098c02c8d830bc2004e0158013166901260028b4300fe2cc404e839500562cd40218089167a056c5978059034a01246c18d8115fe0c8a024c02b166a080c59c8005168601fc5988395013a2ffc02441a580562e6c59a4089800a2d0c03f8b31072a02740158b35041e2e6c078407f800a2d0c1ca802b166a00340a8815702aa2b245978b47167a02641f6862c80932e8c5644005800a268a009cf27166500165a4802b166a087c04a8b3102a605440aa8b2d165e) (q (ReplayFast.packedGroup 6 0x2acc1f046bf8efe10d43c0463397b603f45834631847e37a4153437b9b76053a18dc03d07c10a0e2898d1f037d09d637f84ad0e3d09be80686bf07fe21a2104cd0f0b02082413a826f20ea38ca13ac209111e09be1448e5a841308244c0826f04120b0c378426fa04a082610490d7041209bc52d84ad139509be10490671c5108262aa837b0aae0dac503826f0e3a082415782750b321eb213acea71d35082638e81af0aa208243d681691ec239d44a04209835e154473a8e9b12821344104426f86f6281c2aa836b0aae0fcc141824b1a1e15440d790eb09f20ffc62e82af04de09d4576869b0636351c1e28e4d05f614bc3b18d0486370abc1ff8a070aaa0dac0b186e305a60ffc31a8633066206bc238825f02d60c6c6cf8ee50ade1c9c10383e7074a348c4ed863117a12bb65768d47a092352262ec551035e43ac198847109f2097c6a3869b18ba1b8c6b6c23f1cd5317615a82d3056a18d4319816b1b3e3a94772856f040e1c9c21883a51a46276c3188c5c9a8f06bc2a88e7515da1b8c8248ee4940f3cec529437b9c66366a141c5550aa206bc141836b219e0dec181908085070dec2a881af140e0abc6a3805321020a0a503c55122b60d2c5034d5b895a3ee26a3cd4722cd281e0d78c5306f60cc42a8847104be323c13f827d1ab642046b6802500a6054c2c88b09140e306a1f8c0ad02550c6e21a83c3035e3bac2b884d1055e3e6489d831b01d20fc2752c4351dc9343e72284a9149e12a468787329d3706bc2a88f99092614a4559834b07c13a3652783ff0e653a0606980228e270ffc1fb87129cfb0f0c21a89f29cf70a248674e75847e44c41534aed878a2bb418182fb05e2008c85d8457218939ae15381592275399673788189cb706bc2a88237219d395e74e87389c8b2924687872c9bbf02b406f4da182d23ac26c2c215203534c66c28163039921868548860973b271c4eb49cd9ffe20124e3c8cd0bbe34224e0c9cd086a27024e1c0710295235e21a8d448d8b235c36289c309521c2416189c69387235c36287030586270a42cc85913c701c486d48d79a9a232c46b86c51d45229e26a8d308d8b232c4f186c513e917e645385f9116d246e2808cc68bf3229c2fc891a914f2e7415888a711ad30160ac8f2c846b0eec11a48cb8b02377a367c6cf1a1e232a5dfcd0707c12ba62a684ed0af92b6656c8ae9180a04045df4ae995b22ba25fbc41917ed21661f083c70626391401d8da08d7b218435e83ff10b127864f0870307fe270a607cde106252b6e56d8c0e9bbf15fc6ef4e459ade0c4a6efce45139e377c6aa4e458bbe157c4eb4e37835a3b3a717d16903810b9e0ac90fc8493092417345c58a521712704c15b20d91a5e6f586969beb181412d4deb818e030c35e4de982b20a026efc4a913a934c669885048b8338bc2ad426984620ac429c8d411a123dac13484050b8137567b18b1b12c137460b18e389b9f075481b82789b9b0dcc0ad842c9b870f3487280228ec704a43b14dbf89da39a20e6c5d9039936662768f631bba38120e6cf431c6e07441e64063805e07a40bc80631b3207326ddc0d5211d36e60ea82790a561d926d8c3c31cad34b606c8db11c49328e6968ca29b6314b41f04daf872a0c7a6d2c41706ed367603b8146997f03ac5e34c6199a2318423e8cc298770ac461d8d0297d332fc5f44d979d8e2f726c2c2391f79126e22b84ed093535f677485291c7135ee65f8be69af314b41e68d7783ae0aaa6b7c03d1f4d35660ea8f7c9aab275c2558a9e99ef443c2674cb3846208b441b4ba982d22ea20d3ccb3193a0e8464e8c1f19522f840d38b0c99971ed43d684350f852dde7af81f696bb33dc440409181222df404f8b76812302440498c7e92ff286c4bf4b3b80ae01745ae42db85b603ba23dc53716750dae23d836a997f32fc1f683e7197932fe65f83e919950c961928d389a4314bc1e6c3cd0796008a688c917135e0ac44b24b9b8a522e6a065c02d020a032a1fccd0b07f133f62099034986b117c0e984ca9813040461a4b318202302254cd15f160101360268b31005200023b5cf4515311da63b587690f1133de447843510e933967fc8a8e985f08347154bd38082010c5e94c13806e0c5a363ccb721ba315a350c4e90d42031c3634c0d878a0f3406f40cb814a04cc0654bff859632322efd06713ad16262ef858896e3016c02b8b7097ef2cd46bb909097cb0f8c1f38be49787149c2958492974f074c22f90e6974704445a54b9d914e24ca566c1111b2121ce27e82d08f2b03fc566477b838e2de23b5c7690ed51db60f28cae8517016420c839d05151da63bd8795057e1db2364c33100991a8e35187690186030443946a38e321a8c06386c8973702e422c4b95856a15c428c829896970ac46f5477b856a0ac43bd4b49845a3a925a3cba91c622f225a2cb45181a13f46174b458a0213ec6094b43952a2a6c8008aa29683083c1058c468f7b264c3de81690e612cfe13782ca915b04bc7b047f38fe622b22eec2b51b1d17066f58297222617042ee4b3d8a4e14b40c381e0967714e429988f096733f442a2891893ff0ea44ff4b3786de454a59ac39b1dc52cce04691049663009c5fb4b2f81f64292536c56914d92cb60a285f686b70d6c6ba4aff80ae440a57dc54909252bd607d8af495db09048214add8692) (ReplayFast.packedGroup 6 0x1dcc05d8e4d15d9138606c84e08ee72214699894a8eaf127c40d8fff110d1b9603c87570dca112a3abc079093238ca3a9c2090fe6127c3f446fd95563ffc44e46e58dca127c51684050e7d1b9651a84050e891a4610480791cbe1a44503855c8d570824486849f12251a4611a8517060201e431e8691093e2a2426e8f9d131d1a464c882b90cb33414169463d841223ec24f88f88933126424f87128aaf04a481d45178aaa0dac225c209210e01e62c080790276112c1f98d2d046a04ec22580790602281c04783f30aae082483a85171a66362c05d8e4d07c20eec6e284650fe62bb228bc6e511563ffc11587df0d56350c3f644e19d0e436a145c0d904ae09d618182f1211904ee2c08f4d041204ea134c25504ba0354846413b9c661574684851707a2239203cceef0b0201e43e1813b0aaa01e41048e3306d61dc476b901b1f3a10c4665821509a2276c289413b8f1a01e62aa8275041201e409d826906d6281c1458d850c790a2e36a83ff11cd09a611c8e3321ea0b4c15782a7021e09a409b413b84ea082411a80791a5622fc29c855d07e625dc50382fb02760abc6a2856f086213441458e4d13b638ac7a482f11fae21b2145c773209104ee11a82fb04ea08e4153810f027609a605d81a48277343c09d407980f209a41458659042a18f487a84e105a518f676b8f9d1d6210c426881690a26276c824428b80f20824145916b12050a2e16981690da909a603c8235051611c432c863d144e09a44aa463d842a14e427c8ed7057215bc75883a509a2081c04d8513074e0ec4348863f0c7a355a348c1691cc21c3232cd01b05a2138615889548517082437e8f810aae1a4416988f911be026c48188ab11fa1f8c32c8f6b0ae215bc67084e103920a2c7094715874a2af237ec20905a21a463aa890280f308d4104871500f222fc29c87530aba1a446a2856f0862134428989db0ee901e638a82150dfa14e42ae82fb00f21d5c0da87530d2235142b7843109a212547eb8e2b0eeb44f43b9c3ff13011d5e16581730ea61a445bd8c150262364449047538ea6266238ac8bf0a7225dc2ae470f8392302a37ec7e1114a23140e481ef00c20bec45c4691925623243ff8923135912be4a083ff0dc5129e11d8df484eb3bbc2c08275094e12bc3ed8889111e212c7558ed7107e10c41068e2b16b912be1048836894f12bc25387b91ffe1d5a257c4a704ea08ac257824f01821cb2257c22b0a7209361268465140a1482253c20911f2082480987e284eb09d44358275095e36d413a84af0456129a257c20911bd09d613a8fce894f1a44127427584ea14e47bc8f8484eb082413a84a70ee639c43ba44a784ea082425388891ce220e2253c2091fb20fdc4734275841245b211ac5550dfa08d413a81e5094e40ac237852b08a627a412d80bb0ec626ec20283d8894f12bc13a84a70dfa08244de427584ea0824367c555138d09d637e82350d9e1c5417682748d9f082435ecfe7044a34048ab44db8a6e14e447542358e1e1f1411a86fd11aa217c26d88d50aaa34244e283ff13d1136e2518e5713d908d611a87c50dfa217429a85550d7a157211ac7c50e1e1bf42aa86cf1c1e136c3cd822b13a2112411a479b8412233c24f88d089b71bf426d89dc8d9f1e6c38786cf1c824072367c2090f8a1b3a3cdc79b093e1f14387820913ba233c72bc22b1d5a28161dd901c8f371f1437e820911a21e6c115824f01821c123e2c6fd0f8a129c44347c5894e12bc37e82090f8a26f648785390aba0fec52e47c58f8a09d42aa8e0e8f8b1c3c38a86fd0f8a0c1c482c22511c3382c0ff47c5894e12b410489050f8a08ac72b471584ea129c37e88e10e2a0cfc3dd881b1cc2281238ac6fd1a121c52470c3070e1d1c56253820911f51c3e38787151379235610488d10946235238ac6fd094e238420084070e29383e2c08118937b342470749bb9376128c4de4e0f8dfa082480788d091c3129c37e82091a123fa447046fd9cd614e437e8e0f0ab939ae37e82090d9d383e2aa85de9ab7342447f4cd785f208ec3b146fd9dde1bf24abd0b5160e0cf464b47818b02420a37ecd5b0df909d637e83fb080e09d237ecd09095a082470745cf81821bf2225c2092105096675589568413112c10483010b9e08242258eef0aaa104c186825920ce217c8158d0719ae0f822e7c5810b9d06c622782f920c606c43c0444b9bfe112a4f4c9e90e111c867f081be889715541b587210aba14dc29a844a9bd3405406f4899889e3b5416e90628f030be43c04259860e096242fc85f09463cd242fc85f094e22626cfce8d0ab9366e11f8d4e9a8f02c48634781889e0c343c04d238ec6417a2e7c2090b9e0c04390855506d640b2687c7f900c225ca672c83f056a212a2e7c72120ce38cc67289d884b340ac144823708de096422987630b9d34163dd81690e5d33962538a96942b452c289494388de0c3471647219dde0822225ca1510f2112c39046e592860ffc37247138e262922104cd0f0b02082211ac535201e148412783f3046908261048e4497a3089478c42098412127c54b849f04122f4262ec2f120ad2f463978e3307fe292a576c5711567339453441dd83ba133252dc3c5224d1a76683852e8d231a740c9869093970f1429747819a0e42ea3bfc0c119951d8e06d8e808e3f057421746ff8a52))) (q (q (ReplayFast.packedGroup 6 0x247e1ae8dfb038924260958a471a5a41dc1d9891f121205fa656c3d911c5291e0958413051610424a3c12b05be09a22f7c5ef128d28663ec856e923f0b2c65648a9948e35cc50c45ef8bde0afc454891e947728fc7b68a3a99af265c7ce890085cb0b9469c48bb87b222ea3e6c7cd12ba29ec566890e999706cc0e04aaf9d562aba664ccf913ad2e86760869091932e844644c8f81fe0b4a24cc4990ab528060b48996926f12743a6482d895220b21f8c7d9117610143b487d90eea22ec0618558825704ac370413b9ba60fc409d47758fe61dd43ec47a185e21d8a095c12b04ea09522fac91701d6299212bc9370f4104ae09587ed04aa149c11c82571402159c2fa4a01881e095e12b8255047208ec12e812b01b61d8c17a86ad80ea07f212bcd2b0d5a04ac5008c8f04ae149c2b387ed0be9323e64780351afd323e3f68cc90b0617d683b82cb191e411c2fa4cc985961fb40b98dd306da08046648d2909de100c6108ccf21ea1ef426a873299931adc37486db12461d22500c40f0d5b34ac12e86ad140204ac48480bb0fda05cc12a82290b0633241b6815902c23c8c4a98a71132e1e2c3e04cc98fda080435b86e91d061d22500cd630d5924de49b8a010f1625d2356cd2b025605cc12e82551d6e036c11d88c91996335c35689091ba60db2356c2010596338469486ad1f760bd452d83b30e1a10fc6644ce18fda1cd2665c3df04b9332689e8cc8981708e484685e5181532b62fc8c8e96e72de488b84eb16e5326e0ac815f054d04ae370825504ba02bc695823b0ec6326c0958dd3027710fc09d43d3a02e0f4a64dc37514b5302e2958ab52119112e2258aa497430dd48934b679fa215c25a9c72307aa1c62556c43f15592ad61b884ce95672acc54f47c589a61f12559ca8d146e2a52556c5e71959112e225849d1565112e2258a968c133374634860918852a6669b8a3c9213015401a825c904b2a645eb4259904a242455a825915592d1e5a3810317412cee6b290d2918b0364462469f96a61a7c5b34ab19c622b8a386c73307521c324f8cb3b15f91db607c8bd88e0f177c3b646ad8d5a1c1a2efcab10bbd1c2638489f09563419c5584c05954a3e3c4ff4b7b98a604045e74b7796ee11dc23e8c9e96ef313423a8c589677313419b8c509673057c6024b2599aa132a576cc33165203f45f94315807a0c524f5c08d012a2d8a4f3c01f0036037a4e0cd7f04b908d605d82530469255e4e089d8800300a401380008e1327ac4f346ad8d5a1c22382c9570e092af61ef88c585ea2312558c73507fa2942555c307076506660bb819922991c165868ca9066e3272356c7050d5a044c38149f5894a1ce24e4c9c90f3a26fc757870a93cf279c4fa4aa5949e2a8421a8a6e94bb326c65346e18dc2097252bcf6708cd27c659289f093d30f144f482df085d156675e8558915b453c39b45dd8bba22b46994a0580f23532185c2f7061616a24f6c3c305392316462825693d30f1486149dd811e24ea4edc1c722291bb60b487708d2b05a43df461b8d2a186c37649bd9f76414a38bcaad154a3be455846a1937a1af2274c6a109d21c5a4e3cce5111d073611c81cd0af23ef234bcdeb0d2e1d7a4e2c1591ba6054c6ce49bd8e420ade15b87f69377341c0e88ece935b0be4815830d1a45269618e8c9c933f1ee47e4898e8d8b155436249878a6e2ce2317c0950c5d24ae1ee8d469227007c862490d80b22cea1a7c53d069d23f66e982e68dc300f46bf43f792760fdc20286e091db097412a823b11d635fc03781fd83c207f2475c1e11ff523a61bc8a5a91ab00f418b469d8a9a1a72468c85d0abd22ee4c3916b11751a7622c869c919f00f412e46d385ea2312203c3fb080e3a8c36948c98ec60972462c30921191b5e2a886d6917306bc86748af80f23a8a42ecea309c11fb603c88768fd301e42af46d7835e39ea0c5c1ad031508d67fb852e80f3082403c87e909c23fa471488dc80f308d4104807909521fa447485370dae15723f4c5390aba01e43f687e88eb33c043ac47ed8fda08d6180823480f301e4104885c914b11644e54893933e127c4d2485f81ea374c1e483e090bb23fc29c80791b3d20e652b849f14b91ca65668728905b224c39d47ff8ffe128c88d418b83a2062a37ec6fd1a0d206e24f8a928fff1f3424f87c68fdb15541b58d088daf23a41ff86d68fd312a440e47e18a6e14e447647c589aa2aaa3cdc525031a341a37ec1d11c6d1aae06c830305e2417a0b2c553202904ee165817302c901e611a807905f604ea03cc079044a04ec3cd8f9f0dfa3f9c3558b3d1c4a380237ec079044a1e6c10485550df91e6e11a813b00f21e6c3a9822503ee07443e2479b846a01e409d879b1fce08e41118eb703a20bc401147c585e242fa3cdc079044a08242aa82911fc51dd624f86908ee7142c24a47579a0207da3a9c06b1f3d1b9611286e51fcd1c8617e89048dfb2ddc88f46e59a021c82093c1270dca10b42968b688dcb049c21746ab96ee06fa092c01f002e04947c346918fd222ba03cc58100f118f61b5855c8a2f157426dc53509b501e611a80790602145a270c6d5080a237a225cf7714d501e611a807908961aac34886e505f6138431e849f1562395c44b463d8dfa20b2225c6910dca082403c8e5f046a023c22583f305f61d4c31e84e10eae) (ReplayFast.packedGroup 6 0x4c11c812b051e0a0c3f68aa31482251c6a789150f7a3ac2145ce5f09321572141c12b07e2004c0d28305094e0a2c0d981bb05050c16009812b051e116a145c1a5017604ac147801305160fcc843875115450a2e0d2801313ce06241f888d507622a0a0c4c2390312386c815863c831304ac147828b002608e431e84a7090e1d940c4802100320c142a989ca860b1fb418244879a021d92145c12b051e004c11c81a505163adc06d8b2519aa075c2648763073f154c74c428b85160692182c37d073d050e37c8a010f25004e095823919360fc414783050fda004c24382251a6238940d281ff02860a9c208836b087e179c1578bf116ce1792243c013060a023a009c3f1060a1fb4095828f0026121c11281a503fe1234268869f99ae2a8a246c513076217da243c0131dde0c1411c812b051e1d940e381db08f6008417d83790fda2a3409387ed0bce2a8c7e887ed154615c434f86cb215623da23dc239094e18f2009c3f1047211ec356822503fe06947648039037e123400984870dfa37a2356c239060a231423d876503b6008469e812b20c614c477781c709a21fb464d828f0bbe104c49f86ad0fda3f9434f856e8d5b1fb4546447b87e211ec1128a1503fd18f60ed876488f708e418288c508f604ac1479029060a1fb411c81a501b60e7c5b48e2a873f104c2ef8173193610fc2f38c6919d233d46188c4317e20154108805d073e35c4593447b84720c144628495034a279c193430587e208e4095828f16f2445c0eb81a5060a11ec3b18e9906ea14c455185e7132e15c415c890088f704ac182828f06d6289469b8a50860b0fc41828b7903ae06943d0847b02560a3c31e430582560fc42759117205206d45bc81d7060a144c0d28e1b0516267478d83b489731be425c87fc860b069475b80db1f750ade17e82b720560c143564aaf838e41fa52bc1d11a2d251e4a38742948f112425e4a419356353c4d34a3b82d23c02518c9ab02261ff2517c9a71222408c4af49c5886213446be499d847226746dd49bd847207543b2499d83ae1d924bfc7df0ab9116e11c80d301b633543b281d708b5258e4d389478f9e3684488445b9a0e3f2a0c5c45b031524fe0b990f50bca2f1a48dc99f12162adc75889a0921f28e4407893d11c63bec4be490982d21d6a483cccd17ce321468f891b0be9233e467810901fe2b7a467caef02022f12462cf1d0ec916663c386e90b3224a2454c7d90fe71fcc841482f88ae132c68c84928fe71f6410083ff0bdd1f7e746881d0f8b12a443b475187b21eac471897d1b421c6238bc3df05151b2e46d89750572284234fc9ab057224522fac5f50e991796533875101d6246225cc69f1db607ac56d4479968e2ac456a43f182560a3c2c24325882634b2179c98f1cca2a2a177c35919950b961f882008517279c18a4259995e307c07f8be080ef436c605807683d3048c1e58375085d079e4be8a411f3a238a095cd2b025609a40f3825905160c940f482251fce3d7c0de41e984b20a2c17985830596079c1458259064a00840ef85e5119e1fb445482df05ba0bbc74382e50d961c5c221846708d611d465c8c79170612e40f4882e85cb0b2c6688c7b198642dc17284790add17960f3825905160c943f685830fb10c9600d801f00422c940ec8255044a0c940d981bc851709640f3828b0bca095459e8fe68bcb04ac12c858302322e740f3828b0fda1f6416582dd0bca22a43e286cb136e1c5a3e2ccd109420b9638b895e8517117414584c904aa0b9435e471790562aec5608eab12211b2e4b189688c573afc55d428b8036007c01081d91649096601081e702560a2c78d862b11d60bdc46282ef0d961f7c12c87090f8a12ac2508ab9105225744878eab157d1b2e34887f30d9612842fc42598e2e09623efc2cb19291f163ef840314ad1c5e3e2899d0e2e241a3efca3b146228ba365c7f31dbe1a42315c1e705ba179669c825485170b743ef812b03ce1794484862b0516426429382548517007c01087df1d6604ac484828b0d96332a315c02105161fb416587d90b12332c1ac862a92131f7c0f388cf864a095245dc47708ea316a3efc2cb025617943f681e705c6233c3ef907b21661f642c488ba919f3dfc2c248bb882a41dc667462b86d6333a2f2c1e708ba0b7c26441e7825609a416e812b03ce251c2f285830a160e44462826905de18ac5ce48a992b22adc4858aaf104d18ae764841502fd179609582690256079c4a385850bca13bc6948abd05de103a2f2c8cf04d209b6010801f05c60bbc85889bd04da3942223c26908ba179455a41e783ce160c0f38909216604ac14589471b8e03d4467831705c60b84198825d04aa149c2b38359038a089c27981e307e602ec16584cf03ea22ec223813f02ae10bc648913d0c560f6450d462b91520f644bf88e5155224fa223c12d0296111c08e815d227a2c5c3158b88917702ec45d491f92aa266415889029213079c85987df8256416418741e783ce095411d8585044a3f9c86a90e083cf247c0958a470fbe0b2c4a3890906ae44640298d2d04ba09540f380bb0a5a149c29581b719ee1fb44e2836b1b2e32b248fc12b148e1f7c484850b06b924266968119061d1f7e52389471212247c88c8357044e079e0958d2d06d61f7c0de8d1903cd1f7e16587df198a331c5c38381100d)) (q (ReplayFast.packedGroup 6 0x33e46774479946e1c3a13ac5a904b60a242a18479047a03d4147803904ea1d2424642759c9a09d4209454385121b9223cc28f0b52069401c828904b608f407a852b08de08a40b98175153e1bf43a484790db61d0c391872b0a8636c23a4c1bb1fc116a614480130b0216a20cac1950fcd095e12b870d052e3b0a389c2b10fe11c3e3e489a114ee1e2c4ac470d8ef21ecc55487868dfb05d424e895f134e297c4888aa90e8516a614780390b522a7a376c4d31ab91bae14b82d3055e0a9c08781370f8118ae51b862a8dd326bc4d08a31134d1b2e54c8a648d7b1ba435b86db0df23bec3a4417582ea268235ac6ad027a0a5c39a46ad8f0e408c3bc46a98f2624a44c681431a951a864a9902312011a7e4a9890115522942304c6090ff90436737810d05a516a64cb85a9104119664b2874d135e245c5548a6486e339bc1b886588af71f444b2874d0af626ba1b8c29706e119661698f010fe20ac43f346098f2625d40a18ec28bcb1ff43f886b70eb61e2c40b45a98e6a166614b8f008af71e2c54041d9803600640ec855386ee133a246c17306d6393c39a43718dd20ac436d410d92121ada01ccdff00261fb424684ed0072095412e810d1e3600f4846410d807209542968dff0fda004c24683711ba900e60868dff0fda004c24684ed186a115c2a680391e3644a40da81ff00de16a480a8022807304346ff87ed002612348948dd5007210f60da81fe807313b461a84570a9a10f412980391a4110f612d852d06e310f4574815b085509b60e990db01aa36ec78d837104d905de6358bd3188a2fcc5de8c8919de33ac0bb82030062028c04f805d1b29145e21e90c0891b37fc00985810919132635d80390bc512362468dff0fbe37fc28b448d9bfe123224cc70d0e0104366ff810d091b386c3f644878aa206bc875410d9bfe0432230c15b02c610aa086c2f30219116e104855a821b37fc08643f18a6e14d452a439f833a0d6e221848286a3136428d41659696059468142e5912612a4251899a821b1fb400982e5021a1fb2182cfb71a590b9618282e4846308c41588e8e860b1534276882e821b004c2c0810c85e71604009410d821a0692161c57b024635e4297410d821a0b0c06c8d0b1ab50b0e08687c501b2079e3898e92821b08e40f382af054e0a940eb82c305e6069411c82af054e043c05d87330d2a3a3409b810d0eee03ac3d842f38472079c15782a7054a075c3e282c3133e069405d810f026e1d62161c995002606944c782c3047202b406d869d05cb136c4bf42c392ee3cda0f3c1e705860b94179869505a50bce25482d31d461bb2172c99f05a50b0e1618733095239bc75186a885871cec73786b483cf22fc29c82f31d52265209dc5791b99004e0f3813b07e2386c7778013056e1af20f3c13b08de14ac13b812b051e04ec81580131c36077c3f687d9059633840f382d3052f05a43e041e782e61ff44d5892902861c3a09dc1e702560a3c009813b0fda1f6454d89531202248c811882083cf04ac147801302761fb41f889ab118e26cc49481e70ffa276c7f341e78fb2231c491892882770fc409d8fe7038e04ac147801303ce0fc409d8fe7038e004c14b82c312aa340c48142c387e204ec7f381c7052e38cc16182e507fe340c47342e59a061b52161c013095d0a5e4cc86f10586260209dc12b051e004c454813a85171d5448f413b82560a3c09d801307e20a5c55189531202265c5468a951042110c29f856f1a8230ec145429796f2071c0f3c9531202340c4cb41958fe21adc554881282eb1cf448589591552296209dc13b02560a3c0ba83f31a5a0daa0bac175210d06260ca898882eb004c1f88b79222e346470a817482cb071c08786ea827712d4095828f00260b2c1f884f9027605943ec891b0b3224041188297038e2de40f384430a86099c0c482d305a243d404d8d610ade0a2e23b8468831305cc4d981430ade11dc611416582ca397c0c487750ab5062672f82cb00f606242ad849f0cb226420c4c173133e2d9440c87b900c2280a0b2c7f3222e05942758b791a32125458d81750a6205cc165855d07e60dac726830313ca0d346e98513119e085416886f082cb2e745b98165123626dc0f341659cbe2e7481784870ab904ee095828f02760fc40b282fb0516004c17283b1154606242689005132d0a2e09d816505f60a2a141ca010f810596095828f0bbe05920c4c1e70a7628620b2c01302560a3c5ce8165151a04ec16587d9082606220f3c74312c62b020c4c173184233340a184a11a090596095828f173a059489084ad002604ec095828f05962e842098ccc82cb121c749413b87e2004c5bc911709d634641b98bc30276096a009c3f1002606243508189137a1fb400983f11fce340411281a514ae04ac11c828f02ca34c47128dbb05ae2da427b81e7066206fc289835b06a20dac2f3860919e905960c483f100261b940b282fb03cf06241f880130d7905960c481a507e208940ff803914ae26f4009812b051e279c06f846102c906260c4808f031208e4712812b051e0dac22d812b051e0a0c268907303cd0a0e0c48013025608e414781a50bb2033c4ce8cd5073e13220c4c013031213dc70d83050505121e7dc89e0860b0c140d2445b8026421a141c12b051e0624268869f00260a2a0c4c1890506386c180847a8507) (ReplayFast.packedGroup 6 0x84c38a41a1841e06820d2c4010abd04ee180813a816302c40cac3010aaa386c1b587e88163419c058418b85f20c3484089131c5a272a0bbc12913d105d606b90da827715440d78898826f0584791412b83ae42fa086c0c70ab1036e4ec83a914190356088888281a707542f440cf8d7600ec2f140b18abe01b670d8078807300e441040678a562e6a01cc6b307fe2042009c06700da08e436b80130afe019c009854d00da08e405880cf0c06035401c82c31a42062c04740cf802602c401c80670a9a036c036823900ce09c406988a4807302c405d8039019e04ea06dc06d047200f46ef82c9054d033e033806d0472004c05880db01a61a741ee904081630694036c06700da0a3c2a4857f002608dc45c406d80ce01b4067806d016208dc03381af1d72153486640b18072019c0588e1e819f396c00940b1920229444a98aa9132d01b60368289002600e4058852d045e145c0bb836b202e0f42058c25b00720a24036822f06d605dc03380130a9a180c11a406d8512004c2c0803905120f641b8406780ce0a3c036812a80ef10347df406d8afe019e6ff82f30026019c11c803900da01dc71281a5039a02ec09d407780ce01b403b808e80db01b4009806700722ce40b980b108220dac06786f9118e26140a18cbe819f01dc0678067034a02ec11c8039226a071c0ba82d3055e0a9c0878a9b026e1f3c83f87d0819f00e403680770dd2019c0d280bb019e0abc0868a9e819f019c7a781c71e5a043c01c8175026e0b5c3ad407780ce01dc11c8da9002600e40d285d90176033c66a82c302770dac192407780da004c033823900ee02c409d85e31c7e06940378dde827701b403b8067002602c40d289e70c0a065409d803d0da1065611c803908220dac0d28c9b017605cc0da82af1e5a377c1138d53006a12e41e98194836b0f4c13a8a3c832b1c6451e8599101d02c603b803903b101b61768e1b00ce34ac11c80770616004c18382fd082a00e425389c913ce0cac03680b1044607fc0378ddf0da230342bc842a81631d940e3907701760f4c5198a39089202c20baca9f1a0a41fc3de40b1946628f483e8a3880db0c1c23d406784760adc058807706fe00e4125858100da05d40f18dff11d601c4728801911da06ec0da84110cb20dac85386fd18d631145948b971cf200bc04685a500cd05d66ff803900da160415b826d0176243c32c836b032a05d2136c03900ee1604036830b0d7a1a7c374406d816201dc1368447051201b2136c07104da3fea036c07701620adc01c836b00da02ec06a80cf19aa05dc1e983731dd215d408e842c82ef25f40bb871880db096c605806d21b50ade03b83050161097618e870a84ab30f44fb40b1816208ee6ff80128163160405882b704ba02ec12a823b1bfe00e46e98173059e2704208836b006a0db45a942cf807237fc03b80bb0ec62cdc26441d985f60ca40f281d8856f37fc21d427587a625f43d5880f0e32086c16741d982e6232c20985df0a860adc66f419587aa297c4a2916314c505d60ca87fc8163160423c8173051200e4058817506d6076413a80bb091905d601c82890cb205d403b86d304b602ec26483c5224e0d7c1b98275134e1bb44c945438826177c61944c98d5209d613a86b5042a3f72058c47900ee00e417e830b060e41dc05d86051c3607f403780df064a02c41c69126891b0dac208873502ee0a5c553870c83b326144be81d907a911e62c08289087700e41b8c65910420dc44cb422385fa06ec1dc817e83b31e4c37c80c312f901de03b8d2b00ee04ac2bf8dff007201dc111905904ba02ec0ec432587a62892111c22300ee34aa16bc1371e021f4213bc1610855095e50b8a33063a26fa11ec40f1f7d088e03b8223025737fc0954223844601dc3704223847a0c9412b88e90042034c06d8fbb14b507661b589970446076211ec277046e01dc192823b047a0b5c13b823b0a5a01dc46482578afe09dc12b8039046e0f66350899684af0c9401c8277046e095a192c07704b90b5e06f803519950ade5288143063a341212bc0bb04ae179213bc07704a9095e30482570e6909d6356873514020b52129c4fb0975088e1ec817791c6285c554893c80ef0a3c01c8289002601dc2c08ab280ef088c03b825304ed01de14480130b0200e4144828f0446096c11e822f06d6069417681d9082203d432c86fd17e62ef407b8c3300720a24147801300ee088c176825b047a03d4246822f08220dac0d2823b0a56149c2968151029a382403581b3076e17cc54182d705be06ec0bb89070dfa344203bc22300ee0a24009825b0a5a145a03bc2890026160403b41d98e4634dc38c407780720a241478223034a096c295822f08de0dac03b84c90d9501de12d852b034a076403b422f851e1aac19242238512004c14780390b52150c13a8dd308f20adc21d848d0446279c46a422384a6088c11781d10f4110ee23789ad0a5200f46ef843a856f00e42d48543051e15ec13a8ab3135a0adc530457b8b52150c14780391c362aca23cc28904ea094c05d85a90a860a3c01c84790e6a16dc2fa857a8b6f00e405d846f135a148c01e85b7056e17d63758996891b079420985df091a17d45f9457b817615ec264c1750dfa18aa23cc28904ea02ec2d48543051e00e470d84c90af628bc23c8734891b232c1d984130bbe))))) (q (q (q (ReplayFast.packedGroup 6 0x104c1968c990286117412b825d0c2e2eca12ec861227e0c748a041438bbe104c0b98c1b0286294414b825d1a090f560d7857507aa15fc2d281af0aea3efc203844b117a06bc2ba8fbf07660cb4382840f05ce129c1e2857b02ae4302225c5751f7e103c38b81730766112c09b832d18e21c14380444b8652112a253c3b3087e15cc2398c6d12ae2a9425380da889705cc1d9843f0ae616644ab8b0b176a040c60e4407835e15d47df844b080e16960db9154889722f44f14407835e15d47df8717035e15d47df840f05ea06ac203844b035e0cac1dc8704889705cc22544078aea152c20383c50ab23ec2225c43f0896255c5858bb502061c022ccc43f1dea16645ae877f2279166652e8b0a8af731c438043d5a2d20f52225cc1f08963072083c2e7020d15d620987068ae710fc1d98499227a329a2acc2431a7d150e1048cae8a2f451435b410797ba2c2412f81071766399c0518e8889ff31341d08c54899310fc277870912ae32d225ccb45185a30dc27f8c10894f2a941d48c04891b2b1485b8a47158111ee4fa870288f305a43d644698222363a200c1af0026100487d81c088c329b42b8424184822e9a13bc1af08c2056413b854b0a5a433a09bc159026d11860d7827d15861182203c3c5080d117617a830920ad100612180ab0801115640184a11055111e44f849d113510ee11f8e18882b332454f4125858a0492203ce3902ba43c212ac255158110060d78eb887b33dec44443d5844e07121e9c51107210bce0e982f286e3074488e417580d605d21a7c2410356433a126c30905ea0a3a11ac34f046a12b417d86ce846b093411a434f8aaa0dac3c0823485cb01c472c82e502950c960af8c928617047c1554235861612a423182348617118c2af885d05f6101c36242f3973e370a172c0ad218d0b5e1b98126857f34cc2b98d8e851f0bcc794425b854e091c22640d5802603520b2ccc108fe317a06ac0d50b8205942548e8d1a1103562e08165095203543f681f1106e08e40ec87e4847312a40c9828e82cb160406a87ed03e205942758457222e16ac5bc8ee9038e08e41d88513042a096c15f82d720363ffc41142d796ba3b5c44742bf906e07b43f1425b8fda059406a85ab0b82127c45f825b1ffe1fe212dc25b10a908e63f685c1093e12b425484b52052067415f88cd0472401c4e642398ebe218c324864b04710afe42388b71ffe1fd20b2c0d50b82127c3f684b502ca23ec3dd8a97093e19ec25486790471059624f87ed03e2230c4278fff03b21fea06ac0d50616170425487ed069e059415f9137038e26546818950857f127c25484630ffe257422a882c82cb0d3c06a830b0b8212a43f684b503e20c9416b8457057e0594172837113462d2a1b8c45509521ca2172c49f0952259c3308663047105960b28ea10dcd0afe49389b1159a0afc4c590e904c10b5e1a7830b0b82127c25487ed03e2118c172895d02ca0b5a1a7c0d50616170425686cf0fda07c42c083b1064a0d3c275845716f2144c77481c7042a0dc4681901b12a90dc67ff837113322b344c44371844a1faa1a7c1f10b821fb42c083250616127c1a78371129a0f4c5d18a7c87a7127c5668a6a86e3127c0b2894c869f127c4c8430b8b820c2c41b432581aa17041858539095a1b3c25487ed03e21da419287d30f0a1e440b287b71f821ec2192c49f064a1eec5bc81c70f1a340c3c486bf1dad0c9624f8373222e0bec3d38f750f5d0c2e254830b0b0223fa185c4a90ee20c2c45884550db10c2e0f887ed06160dcc481828b11e63f0c473430b893e1fb488b88fa81ab170425487ed03e21d8441b830b0b020352185c1f10b8212a425686cf106e1d843f6830b064a214442088a111060ac47e1887a864b1fb425686cf0616127c425888716f2071c5ae8d031dae2112185c49f095203541b9911705f621bc7b5887881ab2144420816501aa2d2a0ecc1d51e32178c0ec806f20c227ec84441fb83aa07646798e19055214340fd43059f3a271476b429d88860a72179c1d721110b5e254849f0f9a2afa167c4d11cd10b0e1b982791b9e14a46e842b79b6a23ea147cdb511fd07c600981f10412412c16141f1856e0b0c16782d7016207c478587ed0ab623e4115828f151e160454584a31baa2a1a16bc2cf058602c40f88f0b1ed6157450e901f11f10b3e05881f10d850b0e05881f114910ade05881f1131d083e122820e851f38cc15c834e85133a8437942759c321e6478c4271841209b683a855e83e307c411dc2090b8108de20b8b1a83e307c400985c104da08ec29c84a90f7e3de411b8a2284db12a447f423b895241c20f8c1f104761604506423b8026155446c897310ca08ac7ff8807044a07340ce8d3a83e3093413681f1047614e42ae8581046e3b4211dc22b1c663ffc6da818f04760ae480d8d3b1f3a0b4c04d8d34847714e411b897683e30934136823b0fda22fc1388b79038e1dc42ee88ab17a207c43f14271893e23ea136c49f0fda004c41b825b0b02004c447425b89f212d442587610c9a193c11c424d9a9a3a8c11dc581120508e675882b905a205ac6a88d49040e0e943d24237845609320f6c19303d908be221822e846b1f844bf422f832611a2111c2091a99084e1f0831b220d083e22f88708343098c0d041d988ba2ad20d8c30103610736009911e836b) (q (ReplayFast.packedGroup 6 0x32031cc51012600d45d5802d00aa349c57e8063189e168473640639a4e2bf46288093006a017c02a862d189a27c42ba85910b7609a4603813318aa3c1c0314133806a0154049805f0c5a31342ba859b0c220e5416f837702ba04ca34bc0a3014a1a5a317c34d1bb904ce20b813317f5129e2538c128c5b0d2c6ee408b8712022a134c035175604d41344133806a2eac09980a50b22171c08a45d3825a04d48a58b6a8b9b174c2e485cc8bef00d45d5812f18a617dc57e862785be00dc1ab8f048bef00d45d5862d18a2413468e8c4d082e0cec31345cd822a105c68e416d813605b22e1c0a307da3bcc78345b7806a2eac02a815702ba301c5fd812f02dd0dde1bb8da306fe2dac04983aa8b2b4134628441180aa0cc41a68afd013216da201cd1f15f90c7e1bf838d04df1a7c1d54269811a01542ca8b32836b05bc1f481310ba10126137888c806b00d420181b506aa0d5c1a4804915fa31346298bcf07d21adc1db858306d501262018035036a0d54629836b0b86374a01ac41118aa055c2088c55036a301c024803504d22f3a098c5fb0b760c7c00880ee80933144603803d08060cc457e80490b9a04c45b545cd813a01542fb85b786fe0e3462783931b6d0126603812d15fa01246298df318a110460248c5318a206d42db812d08222f3c01a8afd0b9a37cc60345cd80c61046024841118a516de0248c53007a06d402a8d25179e0f9c38e4131836a01546ef81310d3510461f386c4806b02ac01a86a884d301246298c51036a015400980e121f604b405690ff17f616dc2bf836a81bf2bf402a8de68093314406f8c0704d201243578bce8093100c1a58c4d06b22bf404e8331036a015431783ed082231542bf8049087e105c09685cd22221ad60ae8bfa84d306d435a40df98a2100c19881b500aa00f41ac834b15fa3134134815701be349462a80a1179e0fb46518f0684d3314457e809900aa04b40a2813f16d62fec0138b330b22164c2e3859f00ca39b41bf8c4f05be09a42f480a122160452201c6c3036a100c62946c3836a103a35bc055071e0e245b586b7189d06d602a81b518a20f7c62986c30e021b5e19f8c568d87315c1ef8c53036a015417d83010d860d3436986d715051b6e0ab8c548daf1cb439a84a903e209ec74646d39a522a0a361c3df18a6015436146cb8d96451c39e46cb893e24da362c0550e3906d60da805507be2b7462986c3989a1c741f483e3179e1afe0b08c548d771c7c21f46b78676370459945fd8672315a0dacd1f05f63bda02ac6b7180e17f457e86bb00aa31447a886b7180e17f457e81b5175517f602a807f9a3e314202ac0550d6e05cc603405580aa1adc6038145175601fc57e81b581f2018a03fc0550d6e301c0a28bab0d7e2f3c07d86bc80c7054c5e7405583821adc60381551896055c62a815117f61afc5e7804116d6024c02b8d27006e01546298c57002630e4198834d01f60f9c62681b5175624ac03180e105f63c8c3058c4f07022fda031c02f012604b486085fd00c6313c62382df00fd06d662c8b7709f606d235fc6b702a6301a35dc15316f51ade35b8afd0d762f3c07f86bc8d771adc57e86bb1756041435ecd2718a51aee0b086b715fa00d402a8013015643ec1a68c4d18aa0d6462b8c5307c603d403b820914a11ade02381670212314c0818bab0d5e1ea235ac01301c11abe00986ad815617a2354c01301c51a1634280648d43189c5fd469f8726313a34ecc510a02315a098c13117f51a5e5fd869582b22f3a33cc33d18ad19862778cb68cb305340e38fae8c97048c0ea864a84ef0a3413b42f383fe07dc03582f286fb0c6c399427384e6270c72c80ad210909ce70d82730cb20bdc842837d02ae2e7a32cd05305fa0ee209eca850279192e6ac8f428c930b448978df08c5739fc7d68e588c13059c15f46058602383a301cf6f0979173e2e7875f1bd6215a2e7c6970b9e1e5a12bc2571af517d621283768be714a429580b88bd30f7c86345e581d60cc41948beb02a6374c87c8c271776040c58f45e3911612744424185830a1d92223c44711291766009826c8b6f174c2e480a9022a16a620b843e84330e9410382191ad1098614685a881a7114478f81d501a6098406745a98a9618c22d2c28d1fe9166614681068af714fc1334575866e13c22b9d0db02e5150e41e88468a2f028c07644f18002012a253ce1b1e95080e1018efc88ab34144c8431b8d2a265213dc5550b8201e410484ad08ae2de4275827b21d612440c18b9d06060d2c62e427b8a6217042ae83f300f208245bc9117046a0c6c7e3818304f643aa18dc0d70636393429284c688972c14585841915cd0a460098290880f03fc0808af687ab38fc2958278879b064c1e6424984920c9a1e6c01310750cae2dd85fb07da0e848b78f06852f2b4c357829715ea041456b42978d5e1e54567425d8e6e1b5415c86f084af2f945f441439d320dda09bcec921b5041e71781070aaa104c8338542820f0f542c083d5026e08948aa85830826177c1128c81155a06bc08381430ea6185c0d583cd1f8e40f20a1c5df0826050c278832b1931041e5568e4d1766041c351413787aa160c2ef8413035e04dc0db8ec9195e291422a8826826f0f542c185df08262ab40d781ab04ae310428b830f08260f1467e8137085e05441b642578bbe) (ReplayFast.packedGroup 6 0x12e51282091a9a289c009886b1d7628742c08a230ab6146c29a84d11bb6287a01fc035144200fc6c58193008b386c50e403f802621aa01ac4b5006a00fc2c18035806a0724511821b002621ac0f6907f0b16287201ac035096a160c01fca25140a022a01ac4b503c6277451187a314761c42019ca3714463d4c2c18a24801f15fc513400d96622baa002c03f001a01141a48c51001e313c01a838116d600ec1bf8005180e3c445fd803315fa02640318419033d00d602a803315fa01141988035175600a4006834918a20264025859b0c22003c1374063808a0d2c00640459bde0032019c0f1001b00146038153189a00146038bcf001a0fb436d400d801a003c6278c4d008a16f43038b350066315420c8bfb000a0c8a022cbcf006a2eac02a90d2807f3154019c00502ae301a006cbcf001a31441bf800f189e31341cd8035175601542048c491a3e2bf401480970066314c1aa8eed076500ce19d83e9009604c42c8400d86fe003c6278005180e0e045b5803b1c163c440968bfb006a2eac0518005180e003c627800d0b7a172408a84190db5003601a8bab014631340028c0700aa3c1c36d400580aa0194628800d013a2dac019837f1c1604b40b785d500e601940068b6b00660dfc01d800505ba0c4c7778328806701940068b6b000a00cc01f80a4806700cc0328c51013a003c627839d00ba00d45d58055008a360c6b485bf025e2fec0398033006a2eac0ac8bcf165e38346294045800a01145e780631bde01ce0028065001a2dac62680731d9227c2039c00f189e0b646c38d8100ca314404e8035175601546d7807f21722bf2031c06518a2027401a8bab00aa17540b7812f02b22fea022c065001a2dac628809d00aa018c62480450b7e17540b78171025a01cc5a082d0808b00d45d580a3000a00cc02a804480c700d45d580a3000a00cc0328c51013a003c627839d00aa018c1d6860f0b7e0116783804480c7019434e400580c631341988065001a2dac628803517560d2c1a68c5315fa001420880cc80c70cc4032800d16d600cc628809d001e313c02a82d901be314c1f18daf0c0236042eb806281bf0cc4032800d16d6314404e805506b2037c2ea80638c1e018c0b740cd825a382a052cec915f9022e2c08a2680ff00cc1f186bc80cb01fc68f8afd00ca315a03fc07f080600d45d58055005202546fc4005805200146c48dd880ff00d42e98baa8067003c627803307360e4c2ca8c4c806700cc629807f066237bc045407f8066314c62a8035175601fc57e8029012a00142cb85d70b6d01fe01a8bab18aa01fc0ae8bfb025e05845e7803318a601540da80f1189901fe04e807e811717f46264063825a0c7c70540459bde3132019c0331c1a3134693867915f900ce02a8035175631546938afd0052025402585910b8e16ec0078c4f1c1a31341cd804500ba1afc5e780a301da188c0ae816317f6312c15e8dd6801b00d45d581350019003e0198035175601540078b6b0c5a31340318c51001a024c09a8c071a4e2bf44f884f10b22054c5e7832b0db5018e0458032801f0b7c0198035175601541c6803b00ea04b40318afd0052003c198835518a2026402585930b6a029418b83cf0d2e0332052c38d205606a401d80751b462e7c09083aa801f0e3400783b518a1003e1c68e87007601d416f83111596118c1e780351756018c57e8029025a00cc3168c4d03c6015419b80990096164c2da858d019a003c0cd8c3880c7349c019c03504d22dac0998033014a0e341a68062814b09a45b5813300663bfc1d78c5518a631341f184ff006a2eac16d8bfb014a09a45b5812d071a442c21c4133875e31541348b6b06be2bf40998377012e3144624838b081314441db43af84d22dac1c683ae875700d41d543af85b609a45b580351c160eae0ab8148872b418415542db84d22dac16d8c55084a368a16dc2db18a209a45b58c53006a2eac02a83ab072a0504603809d02de17542df8b2f0d290e561348b6b06be0b6c628839506ed0eae1348b6b06be0b6c6288377025a0e561c68e0086ef2bf404c81328647054460342db85b6109c1348b6b02ba43048a542db84d2368c5b5426984d2301c1918c550d6a09a46038035175604d400680a50b9a17da134c35f05b609a436d42db8c5e314c01a8c4d0c4e31441998c4d18a600d45d5805518a2024c0a98bcf02ae31541f480a3072a0cac16d85c30c1a184c1d78f8b08150c8e1af8269006a2eac09a8627001909a657e808d0267313c629813318a22bf41a0839700aa00d45d580290096166c30883ab06fe182c20b819f95fa314c6288341006a2eac02a8029009616442dd8b2f179e00d45d5815302b21a8460341338862314c01a8bab15fa00a402a8389076a0cc402585910bf616ec5978bcf12b62b7462684ff18ae0f8c191815f16ee16b462584c51681019619e904d189900b60f5820709fa0882006c03517561a5c0e0800d0c5e00b2031c2df1e062c6a016cc5100c6314c0068065006a2eac0168055189a04cc1bf819f019a16cc2dc85c70c2a09a462a83e3081109a616f8035175617d43058bfb082e17b20cfc00d05be04cc1bf83cf094d04ce6288c4d072a018c629800d00ca024c01a8bab005a1a12032c333033e3132006c06318a6314436b8035175600b46288c4f0702024c03285a70c22))) (q (q (ReplayFast.packedGroup 6 0x73c0498581111e16ac0698b79038e115c42589cb0452409a049c865001e16040898133110e073c2d580d3222e0d7c5bc81c71096078c44789c707060e1414d90270126147c1e883d701960b4a0e7c5830b02223c502888c82df3bc4099c16f039e082444684711096160c44585e30afe129470d888f10b622241ec82fd0fee04cc43288751226336c44041cf82de081c10c81cf111908662bf820782de212c1038219111a09842c185e284c30864446888f1c3640ac23788890a5613742c1888b094a41fc42d81c71d660bf4155811f0265086608984a300f22f444454207911e212c1038f9d106d081e0698cb3109620dc44782b902de11dc2bd416f88e205bc1038f411119081e0b7888f0b06222c42582071df220da103c583111605bc447884b1fbe3d6406981b5047e353c44441b582260abc21d89c682df15fc789888c8227081c4458113110e06d4446884b02de223c29d84d91df215bc41b82af04c2271a089c16f036a22342c182191096223c08987db111643bc13588368433044c275888b09a2212c44781b5111a1f6c7ce8837051a39bc1578ff5138d044e103888b111206d44468113106e212c7d182188227081c137888b1112221c134888502261f6a14cc57f0cc109be0da888d040e222c444857f111e135413b88751c6a2202134ceef04d109b64458fa3109505be0da816e84d3221c0da888d040e222c134828d106e212c77c821884d3221c43a8541040e222c44484d308921f6c0da888d0afe223c2778cb7094a216c180800f0ade12f41de82af038e07242908fed01a508662bf888e840f06d47cd41cf8946160444541b5836a221c29a80b11b2622120dac7db0c9a193c0588885036a20dc06a8539025a212c0e7888f05723aa4445827b001e38cc2b8901b0ade0b4c2028218839f16040588885036a20dc29c8ea9111506d60da820922563da20dac07904d9067e88a80d28303088c44641718afe09b4446416f8afe2232099c889111e05bc007813308821454224856d0ade221c67282b9106e154411f89cb16b905be3b088751d5e1b02099c88f10ca222443a853d19b622042b684310dbe12ea098cb950532392421b851f0302344c2f5410d8326137a078c1af0009034e009883f01be22ac069810d001d034e0698301129603c4098895281e3037c00980f1107d04c609889511e6e037c009883f095e03c44a9413181be04c44a5858312a60354099816f1ea625320b7c27b07ed04ce2c1895301be34244554131802620fc06981330dc5037e06f895301a601dc009883f001e04c437140df8412412c4a040d382e224b4069895101be1294777894c81a7034c0b88eef129a160c4a98ae1201d037e4a880df129a3bbc0b8410d9e8e1b8a06fc0df02e224b470d894f09a6248483f851b0a06071c3f783a91ff624d206fc0df01a6003c496810d07ea2502086c783021a254c0b78171125a3bbc4a68583094a25420b7c0d3001e1e0c063810d12a605bc5de8565176d05be069824b01c10436069800f02e22b84009806d021a20fa069c0d312a602c40b840d382e224b42c180d3051a3bbc194894d02de26944a040d382e23bbc0b8858301a625420b8c92d02e2254c424894082e3004c41f859901e105be4a68951093a12944a58301125904ce180800f02633ce44a040f18dc622ac4a080eb124222ac2bf8e4312a9037e009883e81a722ac180892d1282253418e84a50bca1b8a066cf39001d030e2bf828a814b2b1c15a89ae81471f9c38987fc809b02346d3804c80c7018c3f3409981821f0204bc097081a1cd204bc3f31c521c72045cde1206101fe16287ec80cb1fc441982b50ff9015616b8127002601541b78065041a0064564816303b60aa2039c01d0aad01be5bb86c680cb08341b9836f1592058c7c34063879a242a02ac127044a01541b781ff03ee01bc0e8802280ab01541b7801d002e058c3684055824e0b0c009820c8097030c0608834808b01c432c8ffa807f2244223400f92f2003c019803f101a011446f8583051a288c025857f1dde06bc5138a1d114e06f451082151f5243b2025c033008a237c2c18a23051a003c50f8a370afe28745138e1b09b21982022c0450f46003c009886b0e2205cc07080c1175101165098045143e00cc2c1857f14463be451340459dde28742a2803f101a003c01985830afe288c51382b9203615c410a84311436229c1798a20801f00cc0078033007e20344bc8045055e0ae415a88df1276160c11f85a50876288c1528a1f155e2882022c033008a012c46f828d05a215bc10a853b17aa287a025d097008b00cc2c18873144500ce01f866d0cde289402288df0a7200cc513804b143a25e415c82d11a9a15bc2b882d3040e0e9404d84a91aad012e0198a2500da426a019c03f101a012c02a8dbf143e00cc0698a1c80ab012c25a8a25008a237c009886b007e24ec4bc8ea30562362c02a82d305a2287404d8d030952063c0e7405580da3a8a025ca25008a22bc46f4045944a08242ad8537142500fe4bc8035808a00d446f803f12760ac4168821b009500fe01f8045802621ac01a8a250fda237c7ff8044807f00fc025c583144500fe10d803511be078c009886b05aa3ffc50e8e1b0e22023c0b487a2806b00d4510803f1276012c02a8a2304360b4415785a5143e28dc02240558b06) (ReplayFast.packedGroup 6 0x2c6c5b883ed034904ae1348239046a01f402b8c870afe050c2a58549059619ec87b8d01046204ac0ac81f0846309a42bf807d00b2015c5af8b6104c22d6a0a1c269047208d4643857f00fa016402b8f8d186a050c78d8f8304da2d7c5b0814d16b615ac6dd823084db3c6c61a857f047201f40a8837b026208c20f8c27704e1050e134857f047208d403e8b1b028609b40ac815b04e207c43344277834a015c1308b8f07da2d52138c05717122e0c5a783ed0ce109b6134857f047201f402c805716be2d841308b5b167e2d62134c2350afe10fa11cc23500fa08e402c805700b6046c5ab81d51ee509862b586868473046c486423580fa07a4091814b02ae3d6a118c6651e7e19520f4c57f03d107c634381d3856a034a0d2c6670ce60ad432e407d8afe01f2041c1d505920aa203ec58300b2016c343807d034a19a203ec07d03e201c433a81d3010610d433841d380e238fc1ea81d3048e06a20f8c05d00b619fc34381e90c9612fc33e41e98d0e04c6334805900b60692041c0590cd619f41cc867480fb15fc03881e300fa020c04280590cd219ac34381e90cea04c408d80d283d319a402c805b0246069672480d282572db45cc847f171900e601c855502562e720bac3c9078a0f1c0e98175004504ae25688768093003c01c86cf095a069201cc049007204ac1ff86f0825700e482e4049930200e601c88e703e200e629c80d50fda07a4118812b046a0c0c01c81d31c4e317201cc0490aaa00e42ae423181a608c447387ed096a012429c900b135108c606981f1046207a406a85551ea622b4397856904f61612118c0eb046107c629b8d0d0da907a646884a9093e07a47b5800e83d307a402481f11272237440582b10026192443441f183d21fb42aa81f11fd213841fc8d030ef6292a0f8c3f71fd107a60078f6b0fda15540f48fe907f216ac52541e980921ac47f44049809209a411a4049809207c2095c30303d2048c095839480933d4c024826d04722a5c13d8aa109520982136c26d002609be0698363019509b6299826d08b60352136c013047201240f1808f04da3534104849f0952032c0c9826f04f60ada137caa511fe3b5c4ca426d878a07a409182851ade4182024c013047201247688fef0472223c024c55504da0124719426d84463ffc2708e328473004c06585811d76082411c42698412098675d85d8847b060406542299fe2032a10cccd5040e0b7c13c41d38042117c0e98552840f008c830912283fb055c0a541e185061cd20dacaed080e06d20efc371011d073e7e8898714cd06d65718109179106c60c086c080971a4c025876f018a1d720bfc32902fd067e24e84a113a9062e0c580b11039062e03c85c0830334cc069417b8026032a057c01d015e18f20bbc177151a2a5424e8a9e82ef05ec0bb8839094629520bbc1770412136c686417b8952206a0bbc6cb0e821ce40b8c4a9152900360068bc082df2be46048bca823303147ed41138026211a072cd8f025e34ca03acf45152101ce146801300ee041a026d01b043a044a01bd071113d009646689cf00ea009470d823f1dde02c44fb89ef1a9e2a52012c0751c360a347778583004a250c18381770991009603981e308de160c1468eef0e1213bc7df83f304960094590827301c201cc2c1828d1f7e0fcc777870909de11bc0f18025164209cc125816e804b38b4012803b007a00dc5c08b0f009a3d744dc40738b060a34777870909de092c047811900e603940b7c5cf177104664a1807380e6132203ac16f047a386c14689d92056152c08c81711dde07f418384c9061a062c03a417183be034c2a589d513a6200426a81c918ee06c4277416f8b0a04662c18119016227dc498879d0bba25ba099d02b03c23f9a089c22b1f3a3b5c6da8d3b074a3b9a078c8fb152e0ae44c840cb82262224049888b02de22140998887019603c441b8ebf04ee12a444640f181e2223c0898889012609b2065c1131112032c432888101e221d45ae877c81e315fc099888702262224446807901e1044e4258133110e05c40698113226e071c0bd888d1a0609c441b417b8afe044e4478181106e05c40698cb3138e212c25a81330226078c681817b0af5060644781810266221c22b819f09a206bc57d419f82e2271c44785af10e905c60658133110e115c0898dbf1c3a09e40ea888f09a205c46a8888d0a92067c11f901905fe43420cfc133110e044c4258093111636fc447819f106d05c6447884b057206d441b40cb8126222c099888701963bbc44284ab10b60bec0b8419f9f463e74167888882e3003c0658093111604cc4438eef110a12a4446857f111e212c0b888371f7e09dc1f98ce282e30ae429f856f0ae21354444830516b9032e0b8884b111e032c41b82b90a7e024c445819f1ca622220cfc133110e032c41b888f1096044c0e781c703aa067a0e7d0032271032e06588890266221c078ceef1d7e2212065c88f0266221c6a6888d019609dc44040cb911e06d408980cb01a607547e640cb9a9a223425a81330196221c08981e302f60a3407840cb9096044c14d810f02221d847d689c28127024c2c1888d0b0208242c18f691119024e0498133110e3bbc44282351f35024e0898133110e073c2c0888f0b56034c5bc81c70126445441b40938266221c0e78551098e04cc44385510226)) (q (ReplayFast.packedGroup 6 0x291a06ac44108cd01160228d32814f1574202800e810b029c04d403f807e160c042403f802629c406587b501aa00fc01285870aba0fec521403f860200fa06ac00f1c7a290a01fc04d007e035447a4085810a1c9c00980cb0f6a030411e4085831605c453789890026032c004808482e305c4479418b82e223cc53880b1007d05c6026823f14e2152c16282a702b20a34140409f87e63d5a02ec583129100fe009825f007e03543c78289109900fe29c809f00ba156c009847104be03542aa84a30b0200fc0b887fe80bb097c06a805d0f96004c44b822b1d3a1cfa04fc05d04be03543dc801301963a84456405d8a72156c12f85552036085402e9007033a073202ec25f01aa027c27c805c813f406c15c809f04be035400985550f8e00dc0b8cea10e75017602e8a8a8273003c7b280ca825702540d2409f89fa3542021c49d02e1009601289d100863bbc4e74043813e010c111811388c601ca073c2b50c91027e0218223051a088c0bd802513a2003c1288d28808725ac09588cd004a026c0bd4025804a04ac089826108e209944ea87091eb20abc2fc8043038e291c012812b0226234c77c896c8087039c130811308e21c244ea82a50a5611bc4e7819f1fe61412012c12b022609944ea8139008625b47ef892f047e098408984710e1204ac29d856f055e098408984710e12088c2a5825f025614ec146802504fe067c1cf404382720984089847104ca1c244ea825f025614ec22484bd0ada15bc1058025033e0d6c74b82a30a0a010c7938d5f013d04e6130811308e209943848013025614ec4448d9b0a8615ba095c26113b1044e70d89cf0446160c51b89d481cf039c70d812a81cf088c095858313aa044c09c821b04c211c4277870901ce004c4668ef910c608e43cf808f225a24ca073c2230b062754231825f00260a3401288632146088c2a58013192a039c2a141398256044c13088050446160c4ea8463002608ec3eb412b939e09841118269025608bc402412b939e09ac31d82690226088c053858313aa067c12284d90a0a085c10e818b1abe04aa053c53b08863b2c7ce8e9f0572390c76b82d32036029c27284e301ee0fac09c426b939e09a4117822284d3044c009826110c61f5c13289d5033e0d42132c5830445044e11187f50226273c0098847045f08bc2c1819e8227044c111858313aa09844b884d908c614ec2b7802504be17e42378e1b0a56353c4b642618afe088a128c3f31dba1c020f9c17903e5091622184d90a7612041d08ed88477002401242399d421c02111c23913ae088c02689d6847302c44eb40099df2002211ad1631f4908c67508734844700e44e74049809215fc51542099bba2c62101c2451aed079e11382910389020e08d80828093013402480b103cd07ce784801482fb07cc0be8e1483e7151c528800f077a0f440bec54706d5026604c80ca82cb095c525816518c104ce099805781662da402b40b38a5611ba03fc15f0165015e23780570e42015c2c18905060e01540f9817d001d015e02b845320561d4c79440578a56113c2918529041a160481589b50b0610a427b82c500fe06cc02b41f3860e41da0a1c1511451026e7ce8ed7074a0ae411582d105a636d469d809b028507c6026803882cb22ec0b2409f813e0e5c095418b8a76136424e84431caa080c241404d8412157c026818b225608ec22d80b107e101361048d4d140e157a004c009009907a60048d68834b00246d641a3801235aa0a1c0091dcd04e60048f0c82630024311412b801216c200ac009002904360b9836c80bf017c70d8a5880bf29944098f0102ce086c08681930f6609440f980bb00be053a077c43511cd021e1fe8a42810b15fc539407994e601e42c08a6e80f301e4058807914d212a42c3855a80f329cc2bf8a7080db077c794405b80b6320c2808caa80b713ec27e8c7e80b32f3472e8e52808b02ec02240578bce318c54a400b82de03fc0848ae48013015c004845b0a6a19ec02c912b00ae04e4004c0570cb614e42ad806d0016002402b86690cb614e42ad84a30cf612a409880590c8236fc73490030d15002e3348e470013196c02c80570cd2155429c855b00f20ae47ce8ed709a20024238847700b63b4c68082910009002633480571a12016425a800b0012021c04284e70c4a16fc2f081a304ca0f9c64780ee80b7015c29c855b1ea611dc84a805a80f3015c095867b1ea6050c03c80b100ad050e02b812b0cf63d4c0a1412b80ae04c402c812b0d1a004c6df90710c863ffc0a1c0b10d1104ae02c8057026216ac2c0864502563ffc058868a826304c40a18665034a160433141a580ae04c40a186570a72156c25484a30cbe3bbc33d414380b2015c33481430a7235042ad819d1e7e04ac00985812252194c251867a8287004c79f86468273088c22d85370ce501e62c0868a80b7004c328405980ae01e40c5855e80af016c334805900ae04e40b4863480b7016c31c412b8026195202ec0130125016e341857f00b619d402c805d0d0e108c338407d818a003a02dc57f03d201f402d86690b061a1c31f867f04d6196a03ec23f058a3ef202dc57f00fa015c02e805b047224340ad8b8502b22d441348b93034a0fb41f38b8b1c1a2e4202dc269047208d403e812b0afe2bfc02b805b02b62dbc7fd805b00ae2bfc0ac8b4d16ea) (ReplayFast.packedGroup 6 0x1e6c00983e305e20d541ab8581074e06ac16083f112b6121c78781ad004602ac08683d88357369488b8217088a11ac84e824682ef0d5c0928225037e07140d78290824b0fac09283e902ed04962c0812507d60a0a092c3eb07ae07e41ab835506060c0417883e300860b0c00980cb07f208941b783f72296438c1fa81ab0bba0af4011812501a50fde009856907ee06521fcc013019637dc16b41f987d60f5c1d38039073a004c16183071c1e0c5409990e31cc20b5a0d5c1bf03f206ac68043f798ba090404941339c3604ca1fac3e3010a032a1f8c6bb03910fae2c1816f07710fa61808aaa87a707441f0416f85f60eda005c00b02de2fd407e8b2a873b0f5c11183e287330cdc6544331873a0a0a191c3231dc20caa027c331009d01461988050868f0cc41cc432186620c82179c33105e500961a38024866b0cd401243338666009219bc33700490cee19d802486870d0c012433d867a009219fc33f00490ce619c802486830d040124345868a00921e5c3fd00490c7618e8024878b12ac0124035885600d21dfc42d00690dd6217803486e70dcc01a411d823a00d2170c375006904a609480348247048c01a4185879600d20c1c183030900b6017802c82cb0b840b243ad8b061812024c04914590c461888ebe875738d41bb43a58b02024a188c2fb004a0c1c25583e286170eb411442ff827a0f62166c01304d909ee70283d684c3039c130427180ae34ba0bfc17f0049099e116822b04e1028e13d822d04d6028c133423b85fe0c1411d8efb0621091e19181930655015e02b8fe6824f091c185405783aa085c0e3801300ae0f8c16680351c260d7c09342cd83aa0b34009805707c6085c0e390ab06290b36166856903aa0a840aa89c30026015406582ed801e01347ed42cd8b020a0a0cfc2ed033d07fe1b780a705060dec1d5853d0ae23b5c157818b0579029e2188c2f07890156099821707c6024c02a843f041a07fc8a58225088a144c26081f68127024c03880a700aa10fc10681ff87a607fa053c0a7012504860908034814f034c02280ca812704cc1f180a701260dbc45480cb032a19241444195810a0af2049c195014e04cc1f18283057a02140494195814e073c10b813307c6111418882db130208ac0ca8fd50069065609189e8814f032c10b813307c6111405382cd05120a6c11281f7038e3a4470b819500690b36053836f039b039c06940a78266085c1f18445014e08fc0e68035078a0f0c68d8314814f085c18f828506ee029c0738381047e073401a83c5074a3a44808841e85773cf401a409d85760abc1df812d054e043c7398d150ad602720f4ceef07ad02761668507013a04640f4404d809a45221f1c04d151902c602680b0819b01340664235809a08d204cc04d01310f76026895280bf013402f43d9809a1cd20e7c04d039d08a60268228814b01340524063809a018a051c04d0145078602681e080cb013403243d7809a2a5212ac04d04a90f56026848c87a3013426b43cd809a10521e2c04d0bcd0ebe0268d54875b013435143ab809a2d0a1d4c04d0b110e960268a08873f0134845439d809a40fa1ccc04d09610e5e0268680872b01343474393809a285a1c5c04d14c90e1602688ee870301344a2437b809a29421bbc04d10f90dc6026892886df01344cb435b809a26ba1a8c04d11b50cae026880886470134433431f809a27f218bc04d141d0c560268a0a862301344294305809a210a17fc04d10750bce02684b285b7013446342d9809a20c216bc04d10410b3e02688328587013454f42bd809a240215bc04d13650ac60268ac6853701345084289809a25a2142c04d14cd0a0e0268aa284ff013448c427b809a1fc213bc04d12c909c602688b284db0134451426b809a1f9a134c04d122d0996026879284c301343c34251809a1f52122c04d102508ee02687dc847301343d94231809a28f2117c04d0461088e2508024842f013454d41f1973e00d20e8c3c50069065608789e8809b01340ca81f11c8900562ed8014839b0f1414241719ff6074417a8170823f047c86341c9885200d20d2cf23006904f60b480c10279062661d8d8a82e30c2485f416587ba0c52026c04d20d5029e4c286ef009a0594053898282cb15540b240a7a0d6415418080a682cb07c44c2411385960a2c0b2410d85220432066c063032611946de88128163228c116896880f3404c065405da15e032a01fc41320ad00d64c4803502f500e62528024806b00d402e8170806b00fc0c98727214200d46da88f3022600e201fc0790ad21c9c52180b1007e1c9c01c8073019905c652180790ad21c9c058c8f30312021e1158d42807f2054393846300ba00e42c1803f04e606940b8830111fa00941d98087007202c452189ff01d62f6c2b28bec834b01744794171801e3d1c393405d80ba02c601c858314dd017602e803f14d2069440a827302e200944ff80b082e30c0439380df8232003a058c03f04e613e419883b314e613e401c8e1b1dde0a342778ca91956129426a8a7880bb069402e8a7304360b4415a82af0072152c146863101bd01760588a75034a29cc0f180391dde29ec0e4805d1c3605c453f41c994ea436401f41a58afe00e2058c583007300e40588a68807329c401c804d14e1067e78f8056831706bc6b640b1816229c20b8c1c909ba)))) (q (q (ReplayFast.packedGroup 6 0x4c065803f045e09ac17f82da824f05ac1b0842080ab064c093403f807e034c00980cb042e160402a8149209e071c301818b03b60f5a0a4c0130451015602a8148826b02ec1e98097079a0e1c09a90e28293004c04c83d8819f004c185403f81a600fc067411d823a05220ffc2e10045028e1ed813f014607220fec3370eda2eba0fdc1fb067a0cd458341fb87322c320c5c2c7031507e61bc837483ab004c02a80cb05da015e2c28057002607fa02bc58500ae33cc0ea850d03ed07d603090e283db064c16b41eb815a0de430c41e797b632940808d75160d075e6158c2908322fe20e7ce71042d070e13783e2833f153c834418593020e2c737824482fb0dbc78082c2823f004c08f414f803a008422f814e823f0f8c03c811e829f008c0eb8da5099d049e70d83e28237048c15340b382f601540478e1b01070f8c02ed01305ad00fe02a808f007e048c101805d1ade049a02ec18505c20dd201fc05502360e7c0a78083011e00fc1af805d0a56133c0e381c30166017602a808f007e0d7c0a7817d054e15dc1eb8581002601720bec19f00aa023c08d817d03ae398c1cf810f083a10c42be84c3038e053c041846f0385067e01f835f00aa023c2668577054900fe01f805502360e7c0478421021e0aa4155852b0aee132a01fc083029e340408d839f0b02106c218819f007e007c0e787f707ae0bdc19683b3079a339c669847d18c9073e02a81c702360e7c0a78083038500fe08d8055073e10840878083029e34042c08233007e418202ece3b07c60b0c02e82d683870f5c2c0801307c6032c14e826b00c609a467d82da807f163c113803e833f046c0be814f0b02381c164857c829f046c0be8055011e44dc4b0835f029e0e7c20d8431033e2ba414f8e98833f015408d814f073e023c4b0835f033e4184119419f8842043c6b7414f80aa023c2c08eef226e075c4b0811b01060dcc170830f024e014c0f34127851e008c2bc81f08237020c02a808f0b02004c08d91370a9a2584276812706020822093c0cb07c6071c08f819303da049c10d8db504d1049e7ff82da823f015416b411b80aa023c2c083d702360b6470d8a3707c5046e0bd80830b02046c1f183d705860dbc10d830100720c1c1e6850882370f5c02a808f023616040c984431caa09a44f6838a8237048c0e88375040635bc17090be81070154047801320a20b1c08d80830195046e0ae8ae8810701540478e1b05ae0f8c6fb83d680ab0154832811b0106047c1508ffa823f020c4e181550235020e02a811b0af2020c25a80130196049c08f8123006a070c0c28378823f0f8c222837b078636f415e411b8236071c0cf81f5023e073c0a780830026032c09383e303d6048c0fe41cf8236071c0cf81f5023e049c04180130196149c15381f90245053e02a81cf0af9047e02a812707c6020c009817102fa047c899857c823f055c4e1811f029d067e728811b038e020c00980cb024e0f8c0fc8123054e14b40cf41f987c6071c0f5c4451c260d9c0f0c35113f20c7a0e7c12707c6020c22284c10237046c154408380aa020c10b4055824e0f8c0e78217088a0154091858500ae0a9c296837506be40e20e7c0550246075415480570b0901562c28055062a049c1f180570506073c10b82710876065406541cf86ce3f141bd419fa1260dd2093c127033e1612093cf1f039e049c0f0904f1f2a071c0f484d1148e085a0f0c19f039e3c7c0098217019609cc77783d7089207841a889ed063d028e0518ca0824f07ac0f4819f08623c7c10b812706ce3ad46f28230824f3c7c10b819f04e60c5c269812683d73c7c18682f90af2077c85f41cf9e3e09cc09181cf0af20a9c2968f4b06e9073e09181c303e200d417581ce83c33a540edc4d30585049e139819f062e3bbc1eb907f038e049c0fb87f7042a00e428241cf9ade081a0e1c123077d01562c1805700aa046c79640558b06015c0fd8055038608340ae81571385070e03882730722046c1d8861702990656141819506dd01562c1805703f616046d48054835715a413b80a500260d6c3158036833b38ec10b4177976e0ca45d7833d22d22b42092c125184a30b419e8af2824b049419b833515ed04965788343184d04365be8c7f03d630fa079cbdb01ee3062051cca708322ff200dc0a30036160c0b740a381460ee2066c99f078a0df2051c5830037006c05183e9075e0f8a051c01b02dd00fe14881c28037006c184803e8037006c01fc10d0769006e00d80130b020494183838907c6445c10b8445209a073c3cd86bb039211ac01f8055014e018c05183c3019a032a051c2851fa6260201fc1cf0196099c29083c306f5006e092810d0036171401f80a305ea42040d78551180611640798287055e0784169836e814706bc2a8904d11323ccc8808f20807f06bc826819c80370434092803f00360c2406b87530356028c0d781768357256c6d28b7302463eaa051c03f0ea6049488b904d033a023c051419d892a143c84f40a3807e04942c081cf222e085c3a98013033a028a01fc10d002604940bb819d035e06b40d585270a6200fc16f9117042e0e940ed876501470eb41f184450476411405141ab824a05dc0d6810d209a00fc28582e3092105de826877302490436092835506060d240868c5d035a1dca086c30105f605dc09283030692) (q (ReplayFast.packedGroup 6 0xdc03c803f075500de02b805d002a0134059803704a100fe02b804d00aa01e402180091c6a017c01f838480f3010c26a8e1b042d015600a804307160ac402a831680cb005419885a900860f5c0198301065a01ec18e81f51719018e00a828280c30d7c021803309a238ec10b877d096e04ec0f0405d802a010c122832b059e01561e184350a7a15b420d8d1b09a20d7c0ce404d809a015402e82ce80ab0134021803301a601542c0828506620eb41e189f304a1015602680d3008600cc02e826d0312362c13f813b00aa0ea41ea405d802a015e0218307006501361ee804300660ad44ef8377030a03941d682388087064404180430026013405e811f06de05241f18fc313be01948098304809b05ec0268083016205240ea8063032101360a481d506de064402681cd0195013601986ab02920a0c02b804d023e034c0098d8b019501361f1804d00c20f1402b837b05863f0c009809703da032a02bc3e306de052401990e30026032c2ee83dd00ae0172030c3e300f2018416b819302f501861b78061057201341ce83e3078a073c16184870579018603c8093023e01341ce83e3078a01840a4829b059e05f415882510316073a049c17900f301341ce83e3078a05240ea88a900c64564158406383a60dba026c14900c607541b780a501260f8c00980791d7e085c06580330662039c76f84671c960f5c1f780bb01420fcc1618859009902960a4807906620f8c23385150ae20a0a031c01300c2052403c83310b520dbc1f183231dbe3afc23683d7042e05f476b8063090e06bc1d983cd07a2319c1c381990a1101e60a483e3006601e402b801300bb0174065409780c200cc0e891011bda05243a98fbb023901e61f1809700f2028476f83d68143039c0a48487222e22a41658ddd1981025e030814900660f3418a838306be049a03cc3e31d7e085a030c06100f1024e14282b5070101860a481d5012601840e98282812700cc0a4808306620bec0738981056e18a417440618292075404980130196020c05080610506034c4ef82388107004c0198149012e015c04180ca812f05ec0a4828301a6025c15a836e812f025c29e837a812f043c0b5406181ca034a026c14903aa02840f180b100c2013408883c3014a106c4f9835f051236ac04b8e3482230a142ee8380814b0f8c0a48767031e0f0c2198435072a0a240888f930566029421083690bd502c60a481d50142018407282891f860e02050c1491302099415b8e7d06e1024e0bd809300660bec07381491bde02842d483310826177c66e40938162092c08f803302920f8c10b816901260c440d5416987c63ff416b40b1823e092c0a483e3051202c40228f89059d039e073817b029206541f140e7808600cc05e807902f6092c0a480e70606066c0498487048201e40198149017a05ec125809306de00cc05e819702920a0c15a8fc308c205a4218812103fe0262073c07902f6092c05e81490066039c0cd84870125066e0a485848087065c05e817b02922604021828481cf065c03c817b02920f5c12a831d01ce26020cbc0bd023e034a0b4c53d0ae210c421a81a4821f043c6c740e581ca0b4a030c1d500c100de1ec81691e0204f401b419182920a0a0bec149059e05f41f1418ba012445a0bec193059902f605e807985ae0f8c009807882f3004c0a481c300c902f60a482830292075406990e306de004c2ee80ca814b0acc0a483e3014a1d9c0c78197009a02f40d1416b806642b40d2414987c600cc2c0801505f605241eb816b063a28dc1c5416b82921604019801505f60794194816b0bbe337a0b5cfb700650526019801505f605246cc8216829300542c083e300660bec1d78ebe826b104c1e9412783a2047635d8098812f025c10b40cf83a242ea062c5a9194d02860e883730d760dcc04cc1d1039100c60e88030812f134426c827a80c30984128404d843a05ac16a4043856a18247b0403f842e08fc6a781e8806705ec1ec8033018a0dac7ab403387260f6479c8032806307ac0fc4025863a00e401240158b020b0c009803f00c2078c026821701960c541cb8d331b1600c4050804307c63bbc1eb907f0072005475a40438142004c065803f1a660c5402682170b0211141d780430a9a033c04b800f16920f6204bc0bb03a20f4c04b834b05e20c0c04c818d03f2048401140cf86ce094c84e40a18026032c01f8d8b1a6600c4030804d042e160475f8397062a078c1f18eef07ae134c83f8eb5029200560e583650fee066c050801480c3013410b803f00260b5c030823507c50186065836305ad01361b7803f009a0f8c03084ed2272071c68180ce80c305e41eb404d8026032c01f8d330176049c026811d07b22d240ab8151034a003a026c58108a200fc00980cb1a66049c1b783150132013409a82f903a20c347458060824f049c1eb8e1b07c605e60218ede82930f3401c8502824f00fc1b784ed12c244e411b81c70936340c0d782bc819f44ac15e4061833e0af201fc581002600fc06980b3062a0b0c06582d721c60dbc0308e23027a071c8278315024e004c01f80d30166160416182d70452033c1b781351e01049e09390e30166034a093c5810586034c0a482c7002600fc2c0831506de0b5c065839706f6018410d83c303de0b444bd81c702f2082c0c880bd055a05f408781268293) (ReplayFast.packedGroup 6 0x32f200cc0210032009a044c079047900c60188089163a0ccc593408986820cdc66e4081886a009203bcced01fe2fba00acafb002901ce14c801480db030c00a40659f7e005202dcc6f0029014e694801480a3158c00a404f8ac20052025c54b002901062a48014806b103400a402f8ace0052016c5650029009e14781de80230a3c036400782c600d2001c015004e004c2bf80070022014c016815302e605440ab815503e2069407180350a5a0f948378002805b00540088027005e00b4001402f802a00bc013801100a615fc00380130246010420683d302520372001c0150afe000c1008bfe805f0054017857f000e004c0d2804103e21132017c015183200442bf80070026000c3608163191a05740b08bfd17b602a401782010526045c2e585c70b7e06842e880ed000a08ac0db8c7f02da04bc127402f802a009c008802d86b23efa008c015004e15fc003801300061b04583802d081a00bc12f8011008207c40258c19089a02540ac812300a22f6c0698591045a16ec28b824e8097005400880270afe001c016840d008207c4017825f160e000c0a98bdb008a2ec401485171aca013a022c0130bd1004600881571831004600a8045004e15fc017858304be00b42068b071952000c009809500a216442fd85bb009610047cb816109ea0cbc5ed8cab192e03b400880888097097c5d882e71b922f6a022c015004e00b42068040805f0054013857f000e00b4206801300061b040178163191a0804022817301c230645d890f500960ae430d40458246055c12d402f802a009c0178c970afe001c016840d160e000c0098ca7008207c42f480f517622f6c01483ed1676013a020c01300061b040708bb11eca1c42017c027069600b63698014804f009c652802d192e0ce4654402d8652005469480279bde325c69381fa800f000c02180c4800700b45838003000e377401f4007800e30640018027005a11cc0f3840f02e6055c0514027805e001e009802d160e04240818633000e3292001c02d160e000c013815317b604041a58ca4804f0054009802d160e30640818633008a2ec40ac80770156113407040078d5a2ec2001c015192e32a40018475195611c42bf858309e9000e00a802d06ba10340208c9719522c1c013846305fa0d1c30f861d0bf6166c0018321000e01943648b7d012a30643fb846f02a62cb40a085f280070054654802d06ba1034020802708c60d1c30e859b0c42172417e812d192e15fc583808107420e6c3648ca71942000c2d4910d022a2ff2020c013005a2c1c0b980e11832040c5d84027805a0d740098b07004e2f6c3568bb1020600be0a98c18804f0054096802d06ba10340098b0701d203f42398c19028a3e5c4368b7d06fe02340138dfd00c900b60178359005e00b402080f31ace2ec2020c013005e01045d88079002a0564009802f008200b460c840d1d9243e403981470b063bbc1be8455007232a2020c015015643ec2068d74805f00540168c19194a03fc0828bdb17623efc6e9402d802a00b42bf858302a6055c0aa8ca704fa06bc0db84f51952416c02d8aa0805b05cc0a98bdb005a05145d880fb1a4e3292016cb7d005a00bc61f402d802a2df40a98bdb008205546468157194e05445fe8173025a15fc04e8005036e32a461f8c7f012204346e5802d040a168c110859d195631cc27c813109ea123c7c8848a813b00540aa8c8d02ae329c0a98bdb0afe098c6938583194a34a41f384f520b623c2022c047020618cc6e98bb0804b00542c18013013a00945478aa1078a032c052804501b63b8441180a100d63dc428440a1804a2a3c55083c50196027405280451dc2208c6f6910106263eec17180a101a609e475f8a9c8143009400a873714a626645548599120501162368193104605c402280d2804b2a840528a53060e036c05080251dde2a5a052c00f0196046439b409d8f8605cc065809d0e6e2a5c00a8ea112063bbc2cc40a18e6e0f2c529409da1ea11c4194809d063a294a04ecc2700722a8204bc28d0029015627480548127160c00a4083832620a414e87e480fb36cc45a407b8b52010c5858c1d17be02540288d890d4d01e603e80ca80cb0234364406388ee3b348ae82f280c3018439d82230e8101861e2847a80bf15fc00a405d82460dd201fc1fb007e327202cc181131e2a2c33b823f00b22064127821b1cde146416a82af013a046a02cc23f131e2a2c127851d0a32016413a8a8880af263c5458f59055e015c5448fdf01a610ec40c813d0e59015e0638d331b36034a02ac01302e60df40708ba4809b2f8c65a83e71961010e48e8736807f0d0c64b4037827e05ca019c7e30012208a018ccd919da0cec5914015802600542b48585006204cc0214015808600cc1418307002900c6009836f00ae0054141803700aa00cc09a8057007e00dc026804300663bbc17c83d71c36005401982170062029c800405580660c04021404d80ae00cc021804d06020f32026c057006600dc021804d07ae113c17c830d019e032c161806300120af2026c057008600cc161806305460c0401c403f8086386c0198037008600fc0908942807f00dc02b80330086074417c81f8806f010c019805700ba00dc1d680cb009a018c02e803f062901360198043075a0bfc11c403f802a0cc471a8cff00c2019201bc05700aa))) (q (q (ReplayFast.packedGroup 6 0xc0c62e81ad00be055400c8005037e011c05d81b102ce042c03e8d330195001e049805f0006059c00780130196001c3788f47117d001e0658007002e00cc40f40179e023d1c399400791fe3c043f140059f5605042b94003812e000602f80010006459400240018006001c00b8005000200d41a98401035e38841738e02800f0004009801b006a003c065800107e6004c0034025930211e438e401b8006005e00280131dde041a003c1391ead000e00b8093000200d4003801300061ab41738055146e05cc00985ff0049000e0028001002e0d640498035000e004c001892b07ca3824009817300aa087c00d4003800a000400b804b012600d40038463002613d400182430ab2371c140815b02aa0b1405c80e11386052c1c681dc8007005c0008359038a000400b8035000a012c0498359069e01140038013000606a486d817300aa31c400dca370e5d000e002804b002e024c113800106b213d41a58355006a004c35d81c9000604b482990db1c1200ec73b863100360544044804301a63004648829518e9006e0008359002631c403d86c1039a1cda001c003002605cc02a8c71034e010c27d8cb4802f001c2318016800f00a4003800f00020fcc69b40078036386c0008035012613bc00380730652327c19e8335161e347c00140298036024c0008a4b14a6293c26c8029006a00e470d80728053004c38e80cb00020fcc00780791ead006e00280170126000401a8a8700262a3c065800f0e5a01e402b80590f71005e0028013020d0016049801b01ea02d4000805f016e013c297800508ae13cc00b8e0d0929005e00d80f5000202d405b804f0a5e001401f8489002e0ee40174017800a0004238803500a5001600d80f5003e005c00e800100be01fc027815f016a054c6e9803f036613d44da800500de1a4464a8b01175a322c60a83a3042200a4081812a807f000400d835921f100be0fd803f0141006e00d8eef005e40ac0d98e2e805f006c777800120560bba012c4551749006e012802f0026006c06580791d3d00be00d80130196003c79c88e6804b009436a80930e66004c36080090de1006e01786f10daa00bc0498001006a006c03080250ad20ae4649872f09ea0cb4054806e805f000401a80250036004c0178155009222f40018001006a0cb42b4815703fa024c27a8d2718da20942b58b0e8093000401a805a805f00bc68f801b000200d419680030092000401a833517c2307c07b83df02ed01260008bd9182e0f7c07b8bae805f004c0008035117a31c2012c05f004a004c0658001006a017c026802f0e361cfc36e8725077a0a72017c001006a017c0178001006a017c0248f3911c90126000803500be01340758f3917c2024c024404d80360004009808d006a292c02f8a350e8a3ce444e402f8026003c43f8f4711e1006e02f8069004a004c0658065009a006c74f80690002004c47c83c5117a2eda00dc05f00d20094032804d0026032c05d801b0daa23e406083c50ee22f8407c81371619006e02f8069004a019402680130196024c29f801b04ba1cb40178fff078a394c3598c930e620764165401b80be01a401280651bde006c07580f71d62260200dcbe117b2006c19a8002809b004c065809300be23fc3998a4f009a3a840758d4511ae1efc5eb843105760b2a034c001006a0196049847100a7003c00980cb00a601e445686f10daa002439940538026032c04f8000805f000401a83b30932000a003c02500ea13643b54001810e001c001834906ae02ac1e7802f0a4a024c02f809100a6004c1db84f5038a0dfc1c4838f044e1aec0f182e501c200040ac815b06da1b040328feb0d310196017852700ca014c02f80a704ad0006043802f0a4a0724048844b118200044f586c90b26165c2cf85d700d22dfc6ec8b62815702ac0074049947e127402440ab810e001c00180a5812605ba046c05f0049021e003805b000501364ca82b911fd001e0328091011a024c02f80a5009a02ac0588007131e12744ca400781220194052801300be024c046802f009a149405580b10196001c47c80871491001e049805f093a2a8400388fe81630c9412c40078026032c02f809301563a8477c8a4f0f7e03ac46b88fd149a2f5c003812301a502ae37886d50e663be439b40a98596060c0d9404d814a024c02f80650122014c54980a9009a058c27a8c9309f63252054c8fd02be115460a404d8126014c02f8a93149602a427a804c81530244029872f09f60962052c06500a6017c07882af014a00bc293806500a601b41528d0101520d340e040a980ca014c680809300be02a403784ef1b72089c0de40a99a023e4403740a7855e01b407882a51a0201ba052c0530652029419f833319390296029832919320cd465740a1a2d22c0a04ec9bb011d02560138031010217ba048c0530126017c0098065012a027427a815302e6055c05083b9076e054417d8071029a3ecc7cb81b30121028602980a1014745a40bf40a180a6017c0ab806502a6024c27a809d012a2a0c050834d022502860db8756813b017c032802f0a4e02740a882a6813b050c165409580a60194049822702a6055c017852702aa054415381bd03660084197816700da0b4c12b898081230cbc089408d805e148c2374027811a009c1a08333162102365898cbb0676331a013cb15066e) (ReplayFast.packedGroup 5 0x2ec0568457055634f40078f5501950036002800b069a000400c82f10606004c02f801b0126005c006801107c20eec294849709de26ec04e800f801e001400b801f00260c040018093002a2a2c06580830631005625c8455146e267a008c01b1256008c06e818703ee023a006c0050016006418182fb002e00745df8c5d11c202ba005c00f000a0bc41818017003e000c42f805f0036024c1ae8011055e058c2f8801507c24184790852f18fa121406880ad08ae069401581bf042a00840da8ad90016003427d81d7004e43d421a8024801b0c6c031800c804f01dc0eb402180860b4437d86cd0dee384437a4015802e003c002835d00be17c4178830305f6024c29483c903a2008c0a7818309e60052008c00505e20c0c0098093002e00447c38fb5177e36340c18227037d003e0528005a2d2000c00b885f000a004c02f801b01260084777805b005237bc0928027052e06d4045903302ca033435d805f0126005c15d800f0059009e6f7805f0126005c24c8027006200bc021903307a5009e6f780130006017c00b81630b52009c0e883d30402084c819805c805f017c00b8099008633c46768345164500b652483c5149d00a66f7805b0612024c00b82f500423bbc002801b024a063422e8023177e267c06680d52029008600b8093077205fa002c093002e00141dc80a2803f024c18182f1000a007c010805f09e900860b982fb01260edc0aa81530022055c02f800500062a0c0008112803f0bc4002832e800306e4000401b80a2000200cc1bb0001005e0168000801f02040184005800200b40208173000a024c02f800f0dfe005c1f08573078e01ac038905702ea06b48844017801e05cc002814501ae034400b80191e4a008a00cc017001e01040b980d101ae00dc0028eef0026000c01082f518ba0864607401782e6003c0a2805f0dfe001404984f30031003e0028eef0026055400780171f2e235200cc001008210f4249401782e60014001805f02aa054c0a8814d00d6019c00b80110026059c11e828b00f20b4c37840178082001400980030126017c010801f0352378416e8db920f1003e0b9807121b6004c01e8ffb1f2e01040718011124a4052002c001012e0012003c0bb047900160038173000a03640ab800f002d001602f800702aa055c00b8173000a0bd42b982fb06120c9c0088ec91bc6025200bc3d3006e0692007c05f0082024c003815502ae05cc00b83b922d20064047824d012605cc0ab83b922d2003c00280bb1bde00c40778e9f019500661248094802f001c0aa817305f6001418180bb18ba006411e400f800e05cc6968093000e05cc113808d05f6)) (q (ReplayFast.packedGroup 3 0x1b0436c8e1b05721d1c742809a8003000402f80050026001c00680090016078c31b871b0d82118c00186dd1dde386c11587450e963f6c83f8ead019202fc1e081f31b69002e360800b00021ae438d81891ef2034c86c86a48013004c00280090d81003600286f08017000c36e4007800a017c39b8013000a1b0400380098de2000c00486d4800f017c00280130d821d3c00380030db1001e39d80850ded0016009800101be032a000c01700060014009801f0002002c00383d28017017c065806d01a60afc23487c31f861eb2000c00b0002006400282f10606005c009801b001a3c641079061177e008c62e8d070a5e) (ReplayFast.packedGroup 0 0x126000c002800100be1d3c00680070026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25348 : (runProg 6 (evenMask 217) (s25348,get4 s25348 0) p25348).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h64 h76 h79 h82 h84 h96 h98 h107 h112 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s25348 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5251 u48 48) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1132 7),Z5730,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2256,(R Z7359 u28 28),Z2256,Z2256⟩,Z3647⟩,⟨⟨(R u7 Z306 7),(R (R Z5390 u48 48) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1390,Z5835,Z1390,Z1390⟩,⟨(R Z2634 u179 179),(R Z7693 u28 28),(R Z2634 u179 179),(R Z2634 u179 179)⟩,(R (R Z4665 u48 48) u112 112)⟩,⟨⟨Z555,(R (R Z5492 u48 48) u112 112),Z555,Z555⟩,⟨(R u98 Z1752 98),(R Z6839 u28 28),(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2897,(R (R (R Z4842 u48 48) u76 76) u112 112)⟩,⟨⟨(R u1 Z828 1),(R (R (R (R Z5618 u48 48) u96 96) u107 107) u112 112),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1928,(R Z7000 u28 28),Z1928,Z1928⟩,(R u128 (R u126 Z3292 126) 128),Z4971⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5296 u48 48) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1205 u20 20),(R (R Z5770 u48 48) u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7457,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3794⟩,⟨⟨Z387,Z5416,Z387,Z387⟩,⟨Z1487,(R (R Z5851 u48 48) u112 112),Z1487,Z1487⟩,⟨Z2669,(R Z7754 u28 28),Z2669,Z2669⟩,(R Z4748 u76 76)⟩,⟨⟨Z632,(R (R (R Z5514 u48 48) u96 96) u112 112),Z632,Z632⟩,⟨Z1788,Z6874,Z1788,Z1788⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z4871 u76 76) u107 107)⟩,⟨⟨(R Z938 u20 20),(R Z5641 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1995 7),(R Z7051 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3375,Z5010⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5337,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1276 121),Z5788,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2507,(R (R Z7527 u28 28) u82 82),Z2507,Z2507⟩,Z4231⟩,⟨⟨Z452,(R Z5437 u96 96),Z452,Z452⟩,⟨(R Z1574 u15 15),Z5868,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7780 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R (R (R Z4792 u48 48) u76 76) u112 112)⟩,⟨⟨Z680,(R (R (R Z5552 u48 48) u107 107) u112 112),Z680,Z680⟩,⟨Z1836,Z6895,Z1836,Z1836⟩,(R u57 Z3032 57),(R Z4895 u76 76)⟩,⟨⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R (R Z5673 u48 48) u107 107) u112 112),(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨(R u57 Z2091 57),Z7189,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3427,(R (R Z5040 u48 48) u112 112)⟩⟩,⟨⟨⟨Z267,Z5361,Z267,Z267⟩,⟨Z1352,(R Z5810 u107 107),Z1352,Z1352⟩,⟨Z2556,Z7604,Z2556,Z2556⟩,Z4409⟩,⟨⟨(R Z489 u76 76),Z5468,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6760,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2840,(R Z7830 u116 116),Z2840,Z2840⟩,(R (R Z4817 u76 76) u107 107)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5580,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1873,Z6931,Z1873,Z1873⟩,(R u128 Z3103 128),(R (R Z4945 u48 48) u112 112)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z5696,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z7255 u28 28) u116 116),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3501,(R Z5209 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5266,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1141 7),(R (R Z5735 u48 48) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2264 u48 48),Z7419,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3666⟩,⟨⟨(R u7 Z316 7),(R (R Z5399 u48 48) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1422 84),(R (R Z5839 u48 48) u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2655,(R Z7728 u116 116),Z2655,Z2655⟩,Z4683⟩,⟨⟨Z564,Z5496,Z564,Z564⟩,⟨(R u98 Z1756 98),(R Z6844 u28 28),(R u98 Z1756 98),(R u98 Z1756 98)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z4846 u76 76)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5625 u48 48) u96 96) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1951 98),Z7006,(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3319,Z4978⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5304,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1235,Z5776,Z1235,Z1235⟩,⟨(R (R Z2342 u110 110) u125 125),Z7474,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3824⟩,⟨⟨(R u1 Z398 1),(R Z5422 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5855,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2677,(R (R Z7761 u28 28) u116 116),Z2677,Z2677⟩,(R Z4769 u76 76)⟩,⟨⟨Z644,(R Z5519 u96 96),Z644,Z644⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6879 u116 116),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u121 Z2961 121),(R Z4880 u76 76)⟩,⟨⟨Z943,(R Z5646 u96 96),Z943,Z943⟩,⟨Z2042,(R Z7080 u116 116),Z2042,Z2042⟩,Z3382,Z5018⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5342 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1282,(R (R (R Z5796 u48 48) u107 107) u112 112),Z1282,Z1282⟩,⟨(R u57 Z2518 57),(R Z7578 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4265⟩,⟨⟨Z460,(R Z5442 u96 96),Z460,Z460⟩,⟨(R u79 Z1595 79),Z6713,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7788,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4797 u76 76)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5563,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u98 Z1845 98),(R Z6899 u116 116),(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u121 Z3046 121),(R Z4899 u76 76)⟩,⟨⟨Z1032,(R Z5678 u107 107),Z1032,Z1032⟩,⟨(R u121 Z2119 121),(R Z7200 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3443,Z5045⟩⟩,⟨⟨⟨Z271,(R Z5373 u107 107),Z271,Z271⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5817 u48 48) u112 112),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7627,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R (R (R Z4443 u48 48) u96 96) u112 112)⟩,⟨⟨Z493,(R Z5475 u107 107),Z493,Z493⟩,⟨(R u65 Z1701 65),(R Z6779 u82 82),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2850,Z7837,Z2850,Z2850⟩,(R Z4824 u76 76)⟩,⟨⟨Z770,Z5586,Z770,Z770⟩,⟨Z1888,(R Z6955 u82 82),Z1888,Z1888⟩,Z3211,Z4950⟩,⟨⟨Z1082,Z5700,Z1082,Z1082⟩,⟨Z2198,Z7262,Z2198,Z2198⟩,Z3517,Z5221⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5278 u48 48) u107 107) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1148 7),Z5752,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z7442 u116 116),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3696⟩,⟨⟨(R u7 Z337 7),Z5403,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5843 u48 48) u112 112),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R Z2660 u116 116),(R Z7738 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4734 u76 76)⟩,⟨⟨Z609,Z5501,Z609,Z609⟩,⟨(R u98 Z1760 98),Z6849,(R u98 Z1760 98),(R u98 Z1760 98)⟩,(R u128 Z2924 128),(R (R (R Z4861 u48 48) u76 76) u112 112)⟩,⟨⟨Z881,(R (R (R Z5633 u48 48) u96 96) u112 112),Z881,Z881⟩,⟨(R (R Z1974 u110 110) u118 118),Z7023,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3351,(R Z4988 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5310,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 Z1248 57),Z5780,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2401,Z7483,Z2401,Z2401⟩,Z3868⟩,⟨⟨(R u65 Z422 65),Z5428,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1554,Z5859,Z1554,Z1554⟩,⟨(R Z2690 u20 20),(R Z7765 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩,(R (R Z4775 u76 76) u107 107)⟩,⟨⟨Z654,Z5530,Z654,Z654⟩,⟨Z1818,Z6886,Z1818,Z1818⟩,Z3018,(R (R (R Z4885 u48 48) u76 76) u112 112)⟩,⟨⟨Z958,(R Z5651 u96 96),Z958,Z958⟩,⟨Z2068,(R Z7132 u28 28),Z2068,Z2068⟩,Z3388,(R Z5026 u107 107)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5349 u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5800 u48 48) u107 107) u112 112),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2538 121),(R Z7592 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4291⟩,⟨⟨Z473,Z5449,Z473,Z473⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6738 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2825,(R Z7796 u116 116),Z2825,Z2825⟩,(R Z4803 u76 76)⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5569 u48 48) u112 112),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1851,Z6911,Z1851,Z1851⟩,(R u121 Z3059 121),(R Z4903 u76 76)⟩,⟨⟨Z1054,(R (R Z5688 u48 48) u112 112),Z1054,Z1054⟩,⟨(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),Z7222,(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170)⟩,Z3469,Z5054⟩⟩,⟨⟨⟨Z293,Z5379,Z293,Z293⟩,⟨Z1370,(R (R Z5821 u48 48) u112 112),Z1370,Z1370⟩,⟨Z2613,Z7639,Z2613,Z2613⟩,(R (R (R Z4595 u48 48) u107 107) u112 112)⟩,⟨⟨(R Z519 u15 15),(R Z5480 u107 107),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u98 Z1740 98),Z6786,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R (R Z2874 u87 87) u103 103),(R Z7846 u116 116),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,(R (R (R (R Z4831 u48 48) u76 76) u96 96) u112 112)⟩,⟨⟨(R (R Z783 u15 15) u48 48),(R Z5597 u96 96),(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨Z1903,Z6975,Z1903,Z1903⟩,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R Z4959 u48 48) u112 112)⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5704,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z2215 u171 171),Z7287,(R Z2215 u171 171),(R Z2215 u171 171)⟩,Z3546,Z5233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5292 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1196,(R Z5760 u107 107),Z1196,Z1196⟩,⟨Z2310,(R Z7448 u28 28),Z2310,Z2310⟩,Z3754⟩,⟨⟨(R u7 Z341 7),Z5409,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5847 u48 48) u112 112),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2664 u116 116),(R Z7750 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z4742 u76 76) u107 107)⟩,⟨⟨(R u79 Z626 79),Z5508,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u98 Z1764 98),Z6864,(R u98 Z1764 98),(R u98 Z1764 98)⟩,(R u57 Z2941 57),(R Z4866 u76 76)⟩,⟨⟨(R Z885 u20 20),(R (R (R Z5637 u48 48) u96 96) u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1987 7),Z7035,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3357,(R (R Z4995 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5321,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1268 121),Z5784,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2423 u15 15) u48 48),(R (R Z7491 u28 28) u82 82),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,(R (R Z4095 u48 48) u112 112)⟩,⟨⟨Z436,(R Z5432 u96 96),Z436,Z436⟩,⟨Z1560,Z5863,Z1560,Z1560⟩,⟨Z2735,Z7776,Z2735,Z2735⟩,(R Z4783 u76 76)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5542 u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1826,Z6890,Z1826,Z1826⟩,(R u57 Z3022 57),(R Z4889 u76 76)⟩,⟨⟨(R u84 Z1004 84),(R (R Z5665 u48 48) u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R Z7136 u28 28),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,Z3420,(R (R Z5036 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5354 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1338 u82 82) u122 122),(R Z5805 u107 107),(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,⟨(R u121 Z2547 121),(R Z7596 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4341 u48 48) u112 112)⟩,⟨⟨Z485,(R (R Z5457 u48 48) u112 112),Z485,Z485⟩,⟨(R u1 Z1672 1),(R Z6750 u82 82),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2830,Z7824,Z2830,Z2830⟩,(R Z4810 u76 76)⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5575,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u98 Z1859 98),(R Z6922 u28 28),(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),Z4931⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z5692 u48 48) u112 112),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R Z7250 u28 28),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170)⟩,Z3489,Z5198⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5385 u107 107),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1375,Z5828,Z1375,Z1375⟩,⟨Z2621,Z7653,Z2621,Z2621⟩,(R (R Z4653 u48 48) u112 112)⟩,⟨⟨Z548,(R (R Z5488 u48 48) u112 112),Z548,Z548⟩,⟨(R u98 Z1746 98),Z6792,(R u98 Z1746 98),(R u98 Z1746 98)⟩,Z2878,(R (R Z4836 u76 76) u96 96)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5610 u48 48) u96 96) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6988,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u128 Z3247 128),Z4964⟩,⟨⟨(R (R Z1125 u82 82) u118 118),(R (R Z5710 u48 48) u112 112),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨Z2246,Z7302,Z2246,Z2246⟩,Z3613,(R (R (R Z5240 u48 48) u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5256,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1135 7),(R (R Z5732 u48 48) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2257,Z7392,Z2257,Z2257⟩,Z3649⟩,⟨⟨(R u7 Z307 7),Z5394,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1391,Z5836,Z1391,Z1391⟩,⟨(R Z2635 u179 179),(R Z7696 u28 28),(R Z2635 u179 179),(R Z2635 u179 179)⟩,(R (R Z4667 u48 48) u112 112)⟩,⟨⟨Z557,(R (R Z5493 u48 48) u112 112),Z557,Z557⟩,⟨(R u98 Z1753 98),(R Z6841 u28 28),(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z4843 u76 76)⟩,⟨⟨(R u65 Z849 65),(R (R Z5619 u96 96) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),Z7002,(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166)⟩,(R u128 (R u126 Z3301 126) 128),(R (R Z4972 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5297 u48 48) u112 112),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1207 u20 20),(R (R Z5771 u48 48) u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z7459 u116 116),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3800⟩,⟨⟨(R u1 Z389 1),Z5417,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1490,(R (R Z5852 u48 48) u112 112),Z1490,Z1490⟩,⟨Z2671,(R Z7755 u28 28),Z2671,Z2671⟩,(R Z4749 u76 76)⟩,⟨⟨Z635,(R Z5515 u96 96),Z635,Z635⟩,⟨Z1790,Z6875,Z1790,Z1790⟩,(R u121 Z2955 121),(R (R Z4874 u76 76) u107 107)⟩,⟨⟨(R Z940 u20 20),(R Z5642 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1996 7),(R Z7058 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3376,(R (R Z5014 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5338,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5789 u48 48) u107 107) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2509 57),(R Z7561 u82 82),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4243⟩,⟨⟨Z453,(R Z5438 u96 96),Z453,Z453⟩,⟨(R Z1578 u15 15),Z5869,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2758,Z7781,Z2758,Z2758⟩,(R Z4793 u76 76)⟩,⟨⟨Z683,(R Z5553 u107 107),Z683,Z683⟩,⟨Z1837,Z6896,Z1837,Z1837⟩,(R u57 Z3033 57),(R Z4896 u76 76)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z5674 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u57 Z2095 57),(R Z7192 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3428,(R (R Z5041 u48 48) u112 112)⟩⟩,⟨⟨⟨Z268,Z5362,Z268,Z268⟩,⟨Z1358,(R Z5812 u107 107),Z1358,Z1358⟩,⟨Z2560,Z7615,Z2560,Z2560⟩,Z4411⟩,⟨⟨(R Z490 u76 76),Z5471,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z6762 u116 116),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2842,Z7831,Z2842,Z2842⟩,(R (R (R Z4819 u48 48) u76 76) u112 112)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5582,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1876,(R Z6936 u28 28),Z1876,Z1876⟩,(R u128 Z3104 128),Z4946⟩,⟨⟨Z1076,Z5697,Z1076,Z1076⟩,⟨Z2194,(R Z7256 u28 28),Z2194,Z2194⟩,Z3503,(R (R Z5215 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5268 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1143 7),(R (R Z5736 u48 48) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2267 u48 48),Z7425,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3668⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z5400 u48 48) u112 112),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1424,(R (R Z5840 u48 48) u112 112),Z1424,Z1424⟩,⟨Z2656,(R Z7734 u28 28),Z2656,Z2656⟩,Z4691⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z5497,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,⟨(R u98 Z1757 98),(R Z6845 u28 28),(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R u128 Z2912 128),(R Z4847 u76 76)⟩,⟨⟨(R Z859 u82 82),(R Z5629 u96 96),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1954,Z7016,Z1954,Z1954⟩,Z3323,(R Z4981 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5305,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1239 57),Z5777,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7480,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3825⟩,⟨⟨(R u65 Z415 65),(R (R Z5424 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5856,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2678,(R Z7762 u28 28),Z2678,Z2678⟩,(R Z4770 u76 76)⟩,⟨⟨(R Z650 u69 69),(R Z5520 u96 96),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1815 u67 67) u107 107),Z6880,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u121 Z2962 121),(R Z4881 u76 76)⟩,⟨⟨(R u84 Z945 84),(R Z5648 u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z2052 u48 48),(R Z7097 u28 28),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3384,Z5019⟩⟩,⟨⟨⟨Z163,(R (R (R Z5345 u48 48) u96 96) u112 112),Z163,Z163⟩,⟨Z1288,(R (R (R Z5797 u48 48) u107 107) u112 112),Z1288,Z1288⟩,⟨(R u57 Z2524 57),(R Z7588 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4267⟩,⟨⟨Z461,(R Z5445 u107 107),Z461,Z461⟩,⟨(R (R Z1601 u87 87) u96 96),Z6727,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7791,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4799 u76 76)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5566 u48 48) u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u98 Z1846 98),Z6900,(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u121 Z3048 121),(R Z4900 u76 76)⟩,⟨⟨Z1041,(R Z5679 u107 107),Z1041,Z1041⟩,⟨(R u121 Z2126 121),Z7201,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3445,Z5046⟩⟩,⟨⟨⟨Z290,(R (R Z5375 u48 48) u112 112),Z290,Z290⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5818 u48 48) u112 112),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R Z7628 u116 116),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178)⟩,(R (R Z4527 u48 48) u112 112)⟩,⟨⟨Z503,(R Z5476 u107 107),Z503,Z503⟩,⟨(R u65 Z1703 65),Z6780,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2852,(R Z7838 u116 116),Z2852,Z2852⟩,(R Z4825 u76 76)⟩,⟨⟨Z772,(R (R (R Z5591 u48 48) u96 96) u112 112),Z772,Z772⟩,⟨Z1893,(R Z6961 u28 28),Z1893,Z1893⟩,Z3231,Z4952⟩,⟨⟨Z1088,Z5701,Z1088,Z1088⟩,⟨Z2202,(R Z7276 u116 116),Z2202,Z2202⟩,Z3519,(R Z5222 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5283 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1149 7),(R (R (R Z5754 u48 48) u107 107) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z7443,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z3725⟩,⟨⟨(R u7 Z338 7),Z5405,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1447,(R (R Z5844 u48 48) u112 112),Z1447,Z1447⟩,⟨(R Z2661 u116 116),(R (R Z7739 u28 28) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4736 u76 76)⟩,⟨⟨(R Z620 u15 15),Z5502,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u98 Z1761 98),Z6851,(R u98 Z1761 98),(R u98 Z1761 98)⟩,(R (R Z2927 u116 116) u118 118),(R Z4862 u76 76)⟩,⟨⟨Z882,(R (R (R Z5634 u48 48) u96 96) u112 112),Z882,Z882⟩,⟨(R u7 Z1981 7),Z7024,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3352,(R Z4989 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5312,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1250 57),Z5781,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2412,(R Z7484 u116 116),Z2412,Z2412⟩,(R (R (R Z4021 u48 48) u76 76) u112 112)⟩,⟨⟨(R u65 Z424 65),Z5429,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1555,Z5860,Z1555,Z1555⟩,⟨(R Z2691 u20 20),(R (R Z7766 u28 28) u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩,(R (R (R Z4777 u48 48) u76 76) u112 112)⟩,⟨⟨Z657,Z5531,Z657,Z657⟩,⟨Z1823,(R Z6887 u82 82),Z1823,Z1823⟩,(R u57 Z3019 57),(R (R (R Z4886 u48 48) u76 76) u112 112)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5652 u96 96),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z7133 u28 28),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,Z3412,(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5350 u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1317,(R (R (R Z5801 u48 48) u107 107) u112 112),Z1317,Z1317⟩,⟨(R u121 Z2541 121),(R Z7593 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4303⟩,⟨⟨Z476,Z5450,Z476,Z476⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6744,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2826,Z7818,Z2826,Z2826⟩,(R (R Z4804 u76 76) u107 107)⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5570 u48 48) u112 112),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1853,Z6913,Z1853,Z1853⟩,(R Z3069 u107 107),Z4921⟩,⟨⟨Z1056,(R (R Z5689 u48 48) u112 112),Z1056,Z1056⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7225 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3470,Z5055⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5380,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1372,(R (R Z5822 u48 48) u112 112),Z1372,Z1372⟩,⟨Z2617,(R Z7647 u28 28),Z2617,Z2617⟩,(R Z4619 u107 107)⟩,⟨⟨(R u79 Z531 79),(R (R Z5481 u48 48) u112 112),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u98 Z1741 98),Z6788,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R (R Z2875 u87 87) u103 103),(R Z7849 u116 116),(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩,(R (R Z4832 u76 76) u96 96)⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R (R Z5601 u48 48) u96 96) u112 112),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112)⟩,⟨Z1905,Z6978,Z1905,Z1905⟩,(R (R Z3237 u61 61) u191 191),Z4960⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5705,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2242,(R Z7288 u116 116),Z2242,Z2242⟩,Z3547,Z5234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5293 u48 48) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1197,(R (R Z5761 u48 48) u112 112),Z1197,Z1197⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7449 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3756⟩,⟨⟨(R u7 Z342 7),Z5410,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5848 u48 48) u112 112),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2665,(R Z7751 u28 28),Z2665,Z2665⟩,(R (R (R Z4744 u48 48) u76 76) u112 112)⟩,⟨⟨(R u79 Z628 79),(R Z5509 u96 96),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1765,Z6865,Z1765,Z1765⟩,(R u57 Z2945 57),(R Z4867 u76 76)⟩,⟨⟨(R Z887 u20 20),(R Z5638 u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1990 7),Z7038,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3359,Z4997⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5325,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u121 Z1270 121),Z5785,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z7508 u82 82),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z4205⟩,⟨⟨Z440,(R Z5433 u96 96),Z440,Z440⟩,⟨Z1562,Z5864,Z1562,Z1562⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7777,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4784 u76 76)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5544 u48 48) u112 112),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1827,(R Z6891 u28 28),Z1827,Z1827⟩,(R u57 Z3029 57),(R Z4891 u76 76)⟩,⟨⟨(R u84 Z1013 84),Z5667,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2083,(R Z7156 u116 116),Z2083,Z2083⟩,Z3422,(R (R Z5037 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5356 u48 48) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z5806 u107 107),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨(R u121 Z2548 121),Z7598,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4343 u48 48) u112 112)⟩,⟨⟨Z486,Z5462,Z486,Z486⟩,⟨(R u1 Z1677 1),Z6753,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2832,(R Z7825 u116 116),Z2832,Z2832⟩,(R Z4811 u76 76)⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5576,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1862,Z6923,Z1862,Z1862⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z4935⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5693,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2166,(R Z7252 u28 28),Z2166,Z2166⟩,Z3495,(R (R Z5201 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5387 u107 107),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1377,Z5829,Z1377,Z1377⟩,⟨Z2622,Z7659,Z2622,Z2622⟩,(R (R Z4655 u48 48) u112 112)⟩,⟨⟨Z550,(R (R Z5489 u48 48) u112 112),Z550,Z550⟩,⟨(R u98 Z1749 98),(R Z6802 u82 82),(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2884,(R (R Z4837 u76 76) u96 96)⟩,⟨⟨(R u1 Z823 1),(R Z5611 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1921 u69 69) u103 103),(R Z6992 u28 28),(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,Z3256,Z4965⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z5718 u48 48) u107 107) u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2250,(R Z7322 u28 28),Z2250,Z2250⟩,Z3642,(R Z5242 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5257,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1137 7),(R (R Z5733 u48 48) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2258,(R Z7407 u82 82),Z2258,Z2258⟩,Z3651⟩,⟨⟨(R u7 Z309 7),(R (R Z5397 u48 48) u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1392,Z5837,Z1392,Z1392⟩,⟨Z2651,Z7701,Z2651,Z2651⟩,(R (R Z4669 u48 48) u112 112)⟩,⟨⟨Z559,Z5494,Z559,Z559⟩,⟨(R u98 Z1754 98),(R Z6842 u28 28),(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z4844 u76 76)⟩,⟨⟨(R u65 Z851 65),(R (R Z5623 u96 96) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),Z7003,(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166)⟩,(R u128 (R (R Z3315 u96 96) u112 112) 128),Z4976⟩⟩,⟨⟨⟨Z35,Z5300,Z35,Z35⟩,⟨(R u84 Z1221 84),(R (R Z5772 u48 48) u112 112),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2336,Z7469,Z2336,Z2336⟩,Z3821⟩,⟨⟨(R u1 Z392 1),(R Z5418 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5853,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2672,(R Z7759 u28 28),Z2672,Z2672⟩,(R Z4750 u76 76)⟩,⟨⟨(R u79 Z637 79),(R Z5516 u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1794,(R Z6876 u116 116),Z1794,Z1794⟩,(R u121 Z2956 121),(R (R Z4875 u76 76) u107 107)⟩,⟨⟨(R Z941 u20 20),(R Z5644 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1997 7),(R Z7072 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3378,Z5015⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5339,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1279 121),(R Z5794 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2512 57),(R (R Z7562 u82 82) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4251⟩,⟨⟨Z456,(R Z5439 u96 96),Z456,Z456⟩,⟨(R u79 Z1591 79),Z5871,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2761,Z7783,Z2761,Z2761⟩,(R Z4794 u76 76)⟩,⟨⟨Z689,(R Z5557 u107 107),Z689,Z689⟩,⟨Z1838,Z6897,Z1838,Z1838⟩,(R u57 Z3034 57),(R Z4897 u76 76)⟩,⟨⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),(R Z5675 u107 107),(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨(R u121 Z2115 121),Z7193,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3430,Z5042⟩⟩,⟨⟨⟨Z269,(R (R Z5366 u48 48) u112 112),Z269,Z269⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z5814 u107 107),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨Z2564,Z7618,Z2564,Z2564⟩,Z4419⟩,⟨⟨Z491,Z5472,Z491,Z491⟩,⟨(R u65 Z1698 65),Z6763,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2843,Z7834,Z2843,Z2843⟩,(R Z4820 u76 76)⟩,⟨⟨(R u79 Z754 79),Z5584,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1877,Z6937,Z1877,Z1877⟩,(R u128 Z3116 128),Z4947⟩,⟨⟨Z1077,Z5698,Z1077,Z1077⟩,⟨Z2195,Z7258,Z2195,Z2195⟩,Z3505,Z5219⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5270 u48 48) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1145 7),(R (R Z5737 u48 48) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2282,Z7439,Z2282,Z2282⟩,Z3689⟩,⟨⟨(R u7 Z335 7),(R (R Z5401 u48 48) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1429 84),(R (R Z5841 u48 48) u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2657,(R Z7736 u28 28),Z2657,Z2657⟩,Z4727⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z5498,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨(R u98 Z1758 98),(R (R Z6846 u28 28) u116 116),(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u128 Z2913 128),(R (R (R Z4852 u48 48) u76 76) u112 112)⟩,⟨⟨Z869,(R Z5630 u96 96),Z869,Z869⟩,⟨(R u98 Z1957 98),Z7019,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3325,(R (R (R Z4984 u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5306,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1242 57),Z5778,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7481 u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3854⟩,⟨⟨(R u65 Z418 65),Z5425,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1499 u125 125),Z5857,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2680,(R Z7763 u28 28),Z2680,Z2680⟩,(R Z4772 u76 76)⟩,⟨⟨Z652,(R (R Z5525 u48 48) u112 112),Z652,Z652⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z6884,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,(R u121 Z2963 121),(R (R (R Z4883 u48 48) u76 76) u112 112)⟩,⟨⟨(R u84 Z947 84),(R Z5649 u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z2054 u48 48),(R Z7128 u28 28),(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3385,(R (R (R Z5022 u48 48) u107 107) u112 112)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5346 u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5798 u48 48) u107 107) u112 112),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2525 57),(R Z7590 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R (R Z4285 u48 48) u112 112)⟩,⟨⟨Z462,(R (R Z5447 u48 48) u112 112),Z462,Z462⟩,⟨Z1614,Z6731,Z1614,Z1614⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7792 u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z4800 u76 76) u96 96)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5567 u48 48) u112 112),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u98 Z1848 98),Z6905,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u121 Z3055 121),(R Z4901 u76 76)⟩,⟨⟨Z1044,(R (R Z5680 u48 48) u112 112),Z1044,Z1044⟩,⟨(R u121 Z2128 121),(R Z7211 u82 82),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3446,Z5048⟩⟩,⟨⟨⟨Z291,Z5376,Z291,Z291⟩,⟨(R (R Z1366 u28 28) u155 155),(R (R Z5819 u48 48) u112 112),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R Z7630 u116 116),(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178)⟩,(R (R Z4561 u48 48) u112 112)⟩,⟨⟨(R Z514 u15 15),(R Z5478 u107 107),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u65 Z1704 65),(R Z6783 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2862,Z7843,Z2862,Z2862⟩,(R (R Z4828 u76 76) u96 96)⟩,⟨⟨(R Z779 u15 15),(R Z5594 u96 96),(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1894,Z6968,Z1894,Z1894⟩,(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z4953 u96 96)⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5702,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2207,Z7283,Z2207,Z2207⟩,Z3524,(R Z5226 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5285 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1182,(R Z5756 u107 107),Z1182,Z1182⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z7444 u28 28),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3732⟩,⟨⟨(R u7 Z339 7),Z5406,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1461,(R (R Z5845 u48 48) u112 112),Z1461,Z1461⟩,⟨(R Z2662 u116 116),(R Z7740 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4738 u76 76) u96 96)⟩,⟨⟨(R Z621 u15 15),Z5504,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u98 Z1762 98),Z6852,(R u98 Z1762 98),(R u98 Z1762 98)⟩,(R u57 Z2939 57),(R Z4863 u76 76)⟩,⟨⟨Z883,(R (R (R Z5635 u48 48) u96 96) u112 112),Z883,Z883⟩,⟨(R u7 Z1984 7),Z7031,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3353,(R Z4990 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5317,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 Z1251 57),Z5782,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2413,Z7485,Z2413,Z2413⟩,(R (R (R Z4023 u48 48) u76 76) u112 112)⟩,⟨⟨(R u65 Z427 65),Z5430,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1557,Z5861,Z1557,Z1557⟩,⟨Z2719,(R Z7767 u28 28),Z2719,Z2719⟩,(R Z4778 u76 76)⟩,⟨⟨Z663,(R (R Z5535 u48 48) u112 112),Z663,Z663⟩,⟨Z1824,Z6888,Z1824,Z1824⟩,(R u57 Z3020 57),(R (R (R Z4887 u48 48) u76 76) u112 112)⟩,⟨⟨(R u84 Z1001 84),(R (R Z5656 u48 48) u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z7134 u28 28),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,Z3413,(R (R Z5029 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z5351 u96 96),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R Z5802 u107 107),(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨(R u121 Z2542 121),(R Z7594 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4311⟩,⟨⟨Z483,Z5451,Z483,Z483⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6746 u116 116),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2827,Z7820,Z2827,Z2827⟩,(R (R (R Z4806 u48 48) u76 76) u112 112)⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5571 u48 48) u112 112),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u98 Z1855 98),Z6916,(R u98 Z1855 98),(R u98 Z1855 98)⟩,Z3071,Z4927⟩,⟨⟨Z1058,(R (R Z5690 u48 48) u112 112),Z1058,Z1058⟩,⟨(R (R (R Z2160 u34 34) u58 58) u170 170),Z7244,(R (R (R Z2160 u34 34) u58 58) u170 170),(R (R (R Z2160 u34 34) u58 58) u170 170)⟩,Z3471,Z5056⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R (R Z5383 u48 48) u107 107) u112 112),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1373,Z5825,Z1373,Z1373⟩,⟨Z2619,(R Z7649 u28 28),Z2619,Z2619⟩,(R (R Z4623 u48 48) u112 112)⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z5482,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u98 Z1743 98),Z6789,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R (R Z2876 u87 87) u103 103),Z7850,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,(R (R Z4834 u76 76) u96 96)⟩,⟨⟨Z811,(R Z5606 u96 96),Z811,Z811⟩,⟨Z1914,Z6979,Z1914,Z1914⟩,(R u128 Z3245 128),Z4962⟩,⟨⟨Z1105,Z5706,Z1105,Z1105⟩,⟨Z2244,Z7289,Z2244,Z2244⟩,Z3550,(R Z5235 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5294 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1202,(R (R Z5768 u48 48) u112 112),Z1202,Z1202⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7450 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3757⟩,⟨⟨(R u7 Z343 7),Z5411,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5849 u48 48) u112 112),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2667,(R (R Z7752 u28 28) u116 116),Z2667,Z2667⟩,(R Z4745 u76 76)⟩,⟨⟨(R u79 Z629 79),(R Z5511 u96 96),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1773,Z6866,Z1773,Z1773⟩,(R u57 Z2946 57),(R (R (R (R Z4869 u48 48) u76 76) u107 107) u112 112)⟩,⟨⟨Z917,(R Z5639 u96 96),Z917,Z917⟩,⟨(R u7 Z1992 7),(R Z7043 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3372,Z5000⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5328,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u121 Z1271 121),Z5786,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u79 Z2443 79),(R Z7518 u82 82),(R u79 Z2443 79),(R u79 Z2443 79)⟩,(R (R Z4225 u48 48) u112 112)⟩,⟨⟨Z446,(R (R Z5434 u96 96) u107 107),Z446,Z446⟩,⟨Z1564,Z5866,Z1564,Z1564⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7778,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4787 u76 76)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5549,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1828,Z6892,Z1828,Z1828⟩,(R u57 Z3030 57),(R Z4892 u76 76)⟩,⟨⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),Z5669,(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨(R u57 Z2086 57),(R Z7168 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3424,(R (R Z5038 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5358,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),(R Z5808 u107 107),(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨(R u121 Z2550 121),Z7600,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4387 u107 107)⟩,⟨⟨(R Z487 u76 76),(R Z5464 u107 107),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z6754 u28 28),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2836,Z7827,Z2836,Z2836⟩,(R Z4812 u76 76)⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5578,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R Z1869 u116 116),Z6926,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z4937⟩,⟨⟨(R (R Z1073 u69 69) u87 87),Z5694,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u98 Z2171 98),(R Z7253 u28 28),(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3498,Z5206⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5388 u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1388,Z5831,Z1388,Z1388⟩,⟨Z2623,Z7682,Z2623,Z2623⟩,(R (R Z4659 u48 48) u112 112)⟩,⟨⟨Z551,(R (R Z5490 u48 48) u112 112),Z551,Z551⟩,⟨(R u98 Z1750 98),(R Z6808 u28 28),(R u98 Z1750 98),(R u98 Z1750 98)⟩,Z2885,(R Z4839 u76 76)⟩,⟨⟨(R u1 Z825 1),(R Z5615 u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z6996 u28 28),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R Z3263 u125 125),(R Z4966 u96 96)⟩,⟨⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R Z5723 u107 107),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨Z2251,(R Z7357 u28 28),Z2251,Z2251⟩,Z3644,(R Z5245 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5261 u48 48) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1139 7),(R (R Z5734 u48 48) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2262,(R Z7413 u28 28),Z2262,Z2262⟩,Z3663⟩,⟨⟨(R u7 Z310 7),(R (R Z5398 u48 48) u112 112),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1393,(R (R Z5838 u48 48) u112 112),Z1393,Z1393⟩,⟨Z2652,Z7727,Z2652,Z2652⟩,(R (R Z4671 u48 48) u112 112)⟩,⟨⟨Z561,Z5495,Z561,Z561⟩,⟨(R u98 Z1755 98),(R Z6843 u28 28),(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z4845 u76 76)⟩,⟨⟨(R u65 Z854 65),(R (R Z5624 u96 96) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),Z7005,(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166)⟩,Z3318,Z4977⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5301,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R Z5773 u48 48) u112 112),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2339,(R Z7472 u116 116),Z2339,Z2339⟩,Z3823⟩,⟨⟨(R u1 Z396 1),Z5419,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5854,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2674,(R Z7760 u28 28),Z2674,Z2674⟩,(R Z4768 u76 76)⟩,⟨⟨(R u79 Z641 79),(R Z5518 u96 96),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z6878,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,(R u121 Z2957 121),(R (R (R Z4876 u48 48) u76 76) u112 112)⟩,⟨⟨(R Z942 u20 20),(R Z5645 u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2030,Z7078,Z2030,Z2030⟩,Z3380,Z5016⟩⟩,⟨⟨⟨Z141,(R Z5340 u96 96),Z141,Z141⟩,⟨(R u121 Z1280 121),(R Z5795 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2515 57),(R Z7568 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4255⟩,⟨⟨Z459,(R Z5441 u96 96),Z459,Z459⟩,⟨Z1592,Z5872,Z1592,Z1592⟩,⟨Z2764,Z7787,Z2764,Z2764⟩,(R Z4796 u76 76)⟩,⟨⟨(R Z700 u110 110),(R Z5558 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1839 u34 34) u164 164),Z6898,(R (R Z1839 u34 34) u164 164),(R (R Z1839 u34 34) u164 164)⟩,(R u121 Z3045 121),(R Z4898 u76 76)⟩,⟨⟨Z1023,(R Z5677 u107 107),Z1023,Z1023⟩,⟨(R u121 Z2117 121),Z7198,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3441,Z5044⟩⟩,⟨⟨⟨Z270,Z5371,Z270,Z270⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5816 u107 107),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),Z7624,(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178)⟩,(R (R Z4435 u96 96) u107 107)⟩,⟨⟨(R Z492 u76 76),(R (R (R Z5474 u48 48) u107 107) u112 112),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u65 Z1700 65),(R Z6769 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2848,(R Z7835 u116 116),Z2848,Z2848⟩,(R Z4823 u76 76)⟩,⟨⟨Z758,Z5585,Z758,Z758⟩,⟨Z1879,Z6942,Z1879,Z1879⟩,(R (R Z3121 u116 116) u122 122),Z4949⟩,⟨⟨Z1079,Z5699,Z1079,Z1079⟩,⟨Z2196,Z7261,Z2196,Z2196⟩,Z3506,Z5220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5275,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1146 7),Z5750,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z7440,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3691⟩,⟨⟨(R u7 Z336 7),(R (R Z5402 u48 48) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1435 84),(R (R Z5842 u48 48) u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2658,(R Z7737 u28 28),Z2658,Z2658⟩,Z4729⟩,⟨⟨Z599,Z5500,Z599,Z599⟩,⟨(R u98 Z1759 98),(R Z6847 u28 28),(R u98 Z1759 98),(R u98 Z1759 98)⟩,Z2914,(R (R Z4859 u76 76) u107 107)⟩,⟨⟨Z873,(R (R (R Z5632 u48 48) u96 96) u112 112),Z873,Z873⟩,⟨(R u98 Z1963 98),Z7021,(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3326,(R Z4985 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5308,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1245 57),Z5779,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7482,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3866⟩,⟨⟨(R u65 Z421 65),Z5426,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1553,Z5858,Z1553,Z1553⟩,⟨Z2683,(R (R Z7764 u28 28) u116 116),Z2683,Z2683⟩,(R Z4774 u76 76)⟩,⟨⟨Z653,Z5528,Z653,Z653⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z6885,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z4884 u48 48) u76 76) u112 112)⟩,⟨⟨(R u84 Z952 84),(R Z5650 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2055 u48 48),(R Z7130 u28 28),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3386,(R Z5024 u107 107)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5347 u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5799 u48 48) u107 107) u112 112),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2535 121),(R Z7591 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4287 u48 48) u112 112)⟩,⟨⟨Z472,Z5448,Z472,Z472⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z6733,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7793,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4801 u76 76)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5568 u48 48) u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1849,Z6908,Z1849,Z1849⟩,(R u121 Z3057 121),(R Z4902 u76 76)⟩,⟨⟨Z1046,(R (R Z5687 u48 48) u112 112),Z1046,Z1046⟩,⟨Z2136,(R Z7217 u28 28),Z2136,Z2136⟩,Z3447,Z5049⟩⟩,⟨⟨⟨Z292,Z5377,Z292,Z292⟩,⟨Z1368,(R (R Z5820 u48 48) u112 112),Z1368,Z1368⟩,⟨(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),Z7631,(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122)⟩,(R (R Z4563 u48 48) u112 112)⟩,⟨⟨(R Z515 u15 15),(R Z5479 u107 107),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u98 Z1739 98),Z6784,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R Z2872 u103 103),(R Z7844 u116 116),(R Z2872 u103 103),(R Z2872 u103 103)⟩,(R (R (R Z4829 u76 76) u96 96) u107 107)⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z5596 u96 96),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨Z1902,Z6973,Z1902,Z1902⟩,(R (R (R Z3233 u61 61) u64 64) u191 191),Z4956⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5703,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R Z2210 u171 171),Z7284,(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3545,(R (R Z5228 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5290,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1191,(R Z5759 u107 107),Z1191,Z1191⟩,⟨Z2295,(R Z7446 u28 28),Z2295,Z2295⟩,Z3752⟩,⟨⟨(R u7 Z340 7),Z5407,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5846 u48 48) u112 112),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2663 u116 116),(R Z7749 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4739 u76 76)⟩,⟨⟨(R Z625 u15 15),Z5506,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u98 Z1763 98),Z6853,(R u98 Z1763 98),(R u98 Z1763 98)⟩,(R u57 Z2940 57),(R Z4865 u76 76)⟩,⟨⟨Z884,(R (R (R Z5636 u48 48) u96 96) u112 112),Z884,Z884⟩,⟨(R u7 Z1986 7),(R Z7032 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3355,Z4992⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z5320 u48 48) u112 112),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u121 Z1265 121),Z5783,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2415,(R Z7488 u116 116),Z2415,Z2415⟩,(R Z4045 u76 76)⟩,⟨⟨(R u65 Z428 65),(R Z5431 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1558,Z5862,Z1558,Z1558⟩,⟨Z2731,(R (R Z7768 u28 28) u116 116),Z2731,Z2731⟩,(R Z4782 u76 76)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5540,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1825,Z6889,Z1825,Z1825⟩,(R u57 Z3021 57),(R (R (R Z4888 u48 48) u76 76) u112 112)⟩,⟨⟨(R u84 Z1002 84),(R Z5663 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R Z7135 u28 28) u116 116),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,Z3415,Z5033⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5353,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5804 u107 107),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u121 Z2544 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4315⟩,⟨⟨Z484,Z5453,Z484,Z484⟩,⟨Z1659,Z6749,Z1659,Z1659⟩,⟨Z2829,Z7823,Z2829,Z2829⟩,(R Z4807 u76 76)⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5574,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u98 Z1857 98),Z6920,(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z3079,(R (R Z4930 u48 48) u112 112)⟩,⟨⟨Z1067,(R (R Z5691 u48 48) u112 112),Z1067,Z1067⟩,⟨(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R Z7248 u28 28),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170)⟩,Z3472,Z5196⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5384 u107 107),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1374,Z5826,Z1374,Z1374⟩,⟨Z2620,(R Z7651 u28 28),Z2620,Z2620⟩,(R (R Z4649 u48 48) u112 112)⟩,⟨⟨Z547,Z5486,Z547,Z547⟩,⟨(R u98 Z1744 98),(R Z6791 u116 116),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R (R Z2877 u87 87) u103 103),(R Z7852 u116 116),(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,(R (R Z4835 u76 76) u96 96)⟩,⟨⟨(R u1 Z814 1),(R (R Z5608 u96 96) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6982 u28 28),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u128 Z3246 128),Z4963⟩,⟨⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z5707,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨Z2245,(R Z7297 u28 28),Z2245,Z2245⟩,Z3611,(R Z5237 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5295 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1203 u20 20),(R (R Z5769 u48 48) u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z7451 u28 28) u116 116),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3793⟩,⟨⟨(R u7 Z344 7),Z5415,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1484,(R (R Z5850 u48 48) u112 112),Z1484,Z1484⟩,⟨Z2668,(R Z7753 u28 28),Z2668,Z2668⟩,(R Z4746 u76 76)⟩,⟨⟨Z631,(R (R Z5512 u96 96) u107 107),Z631,Z631⟩,⟨Z1787,(R Z6867 u116 116),Z1787,Z1787⟩,(R u57 Z2947 57),(R (R Z4870 u76 76) u107 107)⟩,⟨⟨Z935,(R Z5640 u96 96),Z935,Z935⟩,⟨(R u7 Z1993 7),Z7049,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3373,Z5001⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5333 u48 48) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1274 121),Z5787,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R Z7526 u28 28) u82 82),(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112)⟩,(R (R Z4227 u48 48) u112 112)⟩,⟨⟨Z450,(R (R (R Z5436 u48 48) u96 96) u112 112),Z450,Z450⟩,⟨Z1566,Z5867,Z1566,Z1566⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7779,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4789 u76 76)⟩,⟨⟨Z679,Z5550,Z679,Z679⟩,⟨Z1835,Z6894,Z1835,Z1835⟩,(R u57 Z3031 57),(R Z4893 u76 76)⟩,⟨⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),Z5670,(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨(R u57 Z2089 57),(R Z7188 u82 82),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3425,(R (R Z5039 u48 48) u112 112)⟩⟩,⟨⟨⟨Z247,Z5360,Z247,Z247⟩,⟨Z1341,(R Z5809 u107 107),Z1341,Z1341⟩,⟨(R u121 Z2551 121),(R Z7603 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4399⟩,⟨⟨(R Z488 u76 76),(R (R Z5466 u48 48) u112 112),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z6755,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2839,(R Z7828 u116 116),Z2839,Z2839⟩,(R (R Z4813 u76 76) u96 96)⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5579,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1871,Z6929,Z1871,Z1871⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z4940⟩,⟨⟨(R Z1074 u69 69),Z5695,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u98 Z2177 98),(R Z7254 u28 28),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3500,Z5208⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5389 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1389,Z5832,Z1389,Z1389⟩,⟨Z2632,(R Z7692 u28 28),Z2632,Z2632⟩,(R (R Z4663 u48 48) u112 112)⟩,⟨⟨Z553,(R (R Z5491 u48 48) u112 112),Z553,Z553⟩,⟨(R u98 Z1751 98),Z6835,(R u98 Z1751 98),(R u98 Z1751 98)⟩,Z2888,(R (R Z4840 u76 76) u107 107)⟩,⟨⟨(R u1 Z827 1),(R Z5616 u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1924,(R Z6997 u28 28),Z1924,Z1924⟩,(R u128 (R u126 Z3291 126) 128),(R Z4970 u107 107)⟩,⟨⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R Z5725 u48 48) u112 112),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨Z2252,(R Z7358 u28 28),Z2252,Z2252⟩,Z3645,(R Z5246 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25348 ok25348)
