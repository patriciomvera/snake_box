import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s36925 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008905281906409524) (lf 8781541996272953114686) (lf 90117)) (node (lf 35736342749213) (lf 981879283881033772) (lf 35736342749213) (lf 35736342749213)) (node (lf 1417373) (lf 1026943867457142880) (lf 1417373) (lf 1417373)) (node (lf 6913024067) (lf 7231889370199221420052) (lf 6913024067) (lf 6913024067))) (node (node (lf 106507) (lf 116557292929096) (lf 106507) (lf 106507)) (node (lf 12282290339) (lf 8855473082258443518004) (lf 12282290339) (lf 12282290339)) (node (lf 125908377182403) (lf 7231817306008113594376) (lf 125908377182403) (lf 125908377182403)) (node (lf 7449960551) (lf 7969741122048971030554) (lf 7449960551) (lf 7449960551))) (node (node (lf 1543675923) (lf 1117018059967332363) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 1080966172667084858) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 8781505937789120135176) (lf 7449731147) (lf 7449731147)) (node (lf 3195149) (lf 8781415881189735350308) (lf 3195149) (lf 3195149))) (node (node (lf 972878684649324680) (lf 8265096193911231774748) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 99517816152213) (lf 1080980466318344264) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288981) (lf 828753600296828940) (lf 6510288981) (lf 6510288981)) (node (lf 3228009) (lf 7453340383171314171946) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1335431) (lf 100064618414134) (lf 1071964470836527172) (lf 1335431)) (node (lf 15100813469) (lf 8412535051706494795828) (lf 15100813469) (lf 15100813469)) (node (lf 105015911309487) (lf 9150666050922397696102) (lf 105015911309487) (lf 105015911309487)) (node (lf 125909316706469) (lf 8191246162823429537812) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000834017453136398098442) (lf 136348770959432) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879620745) (lf 8486367065097252634678) (lf 11879620745) (lf 11879620745)) (node (lf 6912860231) (lf 720650714149552136) (lf 6912860231) (lf 6912860231)) (node (lf 7584153648) (lf 7231979445490303877146) (lf 7584153648) (lf 7584153648))) (node (node (lf 46732801122323) (lf 7527046286976412385308) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452263) (lf 8855473085556978401338) (lf 16040452263) (lf 16040452263)) (node (lf 16175079631) (lf 972852293282758664) (lf 16175079631) (lf 16175079631)) (node (lf 3277079) (lf 891802893152731172) (lf 3277079) (lf 3277079))) (node (node (lf 120407194820755) (lf 1026906484061798428) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642841239) (lf 1117018059967332424) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 8781442889593360089100) (lf 1794139) (lf 1794139)) (node (lf 837755296490422283) (lf 101166881767472) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 4630618117) (lf 864793387331960843) (lf 4630618117) (lf 4630618117)) (node (lf 12013887651) (lf 981883680853655604) (lf 12013887651) (lf 12013887651)) (node (lf 106115691389105) (lf 8190984947447971807240) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726941351) (lf 7305658333195195957270) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81605370723245044590002182) (lf 1080980468130512980) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827831861283) (lf 8265096208204882935862) (lf 58827831861283) (lf 58827831861283)) (node (lf 57729259970569) (lf 8191102041038283653128) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781943) (lf 7305649331493499338784) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670533) (lf 9150395794262824747036) (lf 117108525670533) (lf 117108525670533)) (node (lf 132504104607917) (lf 8412670166292385923136) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698586323) (lf 7969660049559096819724) (lf 14698586323) (lf 14698586323)) (node (lf 3211559) (lf 7231979452087373643814) (lf 3211559) (lf 3211559))) (node (node (lf 17594132365324) (lf 8043600165833586163756) (lf 17594132365324) (lf 17594132365324)) (node (lf 136902151184567) (lf 9150611993433217990732) (lf 136902151184567) (lf 136902151184567)) (node (lf 999919527894007962) (lf 891789699013197836) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1080949681804935196) (lf 972881985465417790) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 188423) (lf 1116994970222804999) (lf 188423) (lf 188423)) (node (lf 11611185285) (lf 954862084163272756) (lf 11611185285) (lf 11611185285)) (node (lf 14161600707) (lf 6272568599774962565128) (lf 14161600707) (lf 14161600707)) (node (lf 62129454227529) (lf 972859989864153110) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1187857) (lf 1026943869403299936) (lf 1187857) (lf 1187857)) (node (lf 26391299309604) (lf 1035927976967716918) (lf 26391299309604) (lf 26391299309604)) (node (lf 981897982156300426) (lf 792708308187611144) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 770110) (lf 7231979448788838760480) (lf 770110) (lf 770110))) (node (node (lf 12416376969) (lf 7822284264148849655836) (lf 12416376969) (lf 12416376969)) (node (lf 12148170899) (lf 1026926275271098432) (lf 12148170899) (lf 12148170899)) (node (lf 119311307415701) (lf 7969687071156861091852) (lf 119311307415701) (lf 119311307415701)) (node (lf 3350935) (lf 999890383721447462) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 1035922479140896812) (lf 6375596059) (lf 6375596059)) (node (lf 32438948806682) (lf 8855473099850629562452) (lf 32438948806682) (lf 32438948806682)) (node (lf 122610177917086) (lf 7453178241490100633620) (lf 122610177917086) (lf 122610177917086)) (node (lf 94567328989228) (lf 1071967774337515594) (lf 94567328989228) (lf 94567328989228))))) (node (node (node (node (lf 155659) (lf 1035926877187244043) (lf 972881980096708670) (lf 155659)) (node (lf 53330676293649) (lf 9150593961442522431532) (lf 53330676293649) (lf 53330676293649)) (node (lf 4362592315) (lf 8855473106447699329120) (lf 4362592315) (lf 4362592315)) (node (lf 15369789603) (lf 8781442893991406600212) (lf 15369789603) (lf 15369789603))) (node (node (lf 1155211) (lf 123154362794056) (lf 1155211) (lf 1155211)) (node (lf 15503646887) (lf 837769591081353270) (lf 15503646887) (lf 15503646887)) (node (lf 125908377182341) (lf 8191047997842755108872) (lf 125908377182341) (lf 125908377182341)) (node (lf 132507192058031) (lf 7010528444612839030810) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10403094675) (lf 1080990363735162982) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 8412670162993851039802) (lf 7449468971) (lf 7449468971)) (node (lf 1695947) (lf 8191237149027105013768) (lf 1695947) (lf 1695947)) (node (lf 3162383) (lf 8781442902787499622436) (lf 3162383) (lf 3162383))) (node (node (lf 50029725442067) (lf 9150539909450900865052) (lf 50029725442067) (lf 50029725442067)) (node (lf 828761849185206420) (lf 1035947767908483144) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8120967257) (lf 747674510937079820) (lf 8120967257) (lf 8120967257)) (node (lf 3342703) (lf 8781505956480817807402) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597579) (lf 954863185889493046) (lf 8191327255104513048646) (lf 1597579)) (node (lf 8265006124671624773776) (lf 8264979113515059462196) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 864796144299327646) (lf 5682227753418909384712) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 125909249589412) (lf 5903651740395191353366) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 6346382602072256233604) (lf 1035940071326973963) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101166882275492) (lf 954863182198407222) (lf 101166882275492) (lf 101166882275492)) (node (lf 1035941177349128326) (lf 7010501413119470108680) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 811059) (lf 855768598575562778) (lf 811059) (lf 811059))) (node (node (lf 10182836931262867980292) (lf 8486276978811053899804) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 62126769446957) (lf 918839882200711232) (lf 62126769446957) (lf 62126769446957)) (node (lf 16175079569) (lf 5534689831825006821388) (lf 16175079569) (lf 16175079569)) (node (lf 3244315) (lf 7453250308979743342630) (lf 3244315) (lf 3244315))) (node (node (lf 8043492070650799079562) (lf 8855473069064303984668) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 135801968320663) (lf 131948912394312) (lf 135801968320663) (lf 135801968320663)) (node (lf 51683154083914) (lf 972878683977744396) (lf 51683154083914) (lf 51683154083914)) (node (lf 918820094950866972) (lf 855780693203468336) (lf 918820094950866972) (lf 918820094950866972)))) (node (node (node (lf 10000343173) (lf 954865384912748602) (lf 10000343173) (lf 10000343173)) (node (lf 29140078338083) (lf 98963160629300) (lf 29140078338083) (lf 29140078338083)) (node (lf 12953460897) (lf 5682263782215928414216) (lf 12953460897) (lf 12953460897)) (node (lf 1108016365720846502) (lf 999900282413105174) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433745) (lf 1008926169741606923) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 9150539923744552026166) (lf 102815948431523) (lf 102815948431523)) (node (lf 50032947060803) (lf 828755799051681800) (lf 50032947060803) (lf 50032947060803)) (node (lf 991336) (lf 7305658338692754096160) (lf 991336) (lf 991336))) (node (node (lf 10256632915856606773254) (lf 7822239228152575868956) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8855301943827497320592) (lf 9150539929242110165056) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698569875) (lf 5682272791614206427148) (lf 14698569875) (lf 14698569875)) (node (lf 3326247) (lf 8781505954281794551846) (lf 3326247) (lf 3326247))) (node (node (lf 10537361557) (lf 837764093523214380) (lf 10537361557) (lf 10537361557)) (node (lf 1515701) (lf 9150666036628746534988) (lf 1515701) (lf 1515701)) (node (lf 794719) (lf 999876090070286348) (lf 794719) (lf 794719)) (node (lf 810742500255236140) (lf 891820490707484740) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 1237127) (lf 105562444988480) (lf 1237127) (lf 1237127)) (node (lf 15369281669) (lf 981883681927544884) (lf 15369281669) (lf 15369281669)) (node (lf 1613893) (lf 7231799291609604079624) (lf 1613893) (lf 1613893)) (node (lf 61030076801099) (lf 828750302701420570) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 2214731785) (lf 1035951066443415563) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292645) (lf 864793387868880954) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 891813890416492552) (lf 42336231399437) (lf 42336231399437)) (node (lf 3227907) (lf 7305793446681575456800) (lf 3227907) (lf 3227907))) (node (node (lf 12416458901) (lf 9150449837458353291292) (lf 12416458901) (lf 12416458901)) (node (lf 12550824099) (lf 9150620994035402981440) (lf 12550824099) (lf 12550824099)) (node (lf 117112082825364) (lf 7010483400919983849484) (lf 117112082825364) (lf 117112082825364)) (node (lf 3211591) (lf 7305703380186586021930) (lf 3211591) (lf 3211591))) (node (node (lf 10805829787) (lf 8265060173910305767468) (lf 10805829787) (lf 10805829787)) (node (lf 12550758555) (lf 9150666041026793046100) (lf 12550758555) (lf 12550758555)) (node (lf 53332622901280) (lf 828750302298767380) (lf 53332622901280) (lf 53332622901280)) (node (lf 1116987274916986924) (lf 122058139566174) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 548899) (lf 1116991672695062580) (lf 1071961172301643838) (lf 548899)) (node (lf 10625756967207516225552) (lf 9150611975841031946284) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4362592287) (lf 9150666047623862812768) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 101165002719252) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 125353654517832) (lf 1155085) (lf 1155085)) (node (lf 8486322024707295297670) (lf 8412553067204515938358) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276495052932) (lf 6493974564656153624584) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131957436039342) (lf 8781442897289941483546) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 12013723795) (lf 131950724382826) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 8855419042361449857082) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 7969885227341442498568) (lf 13893198023) (lf 13893198023)) (node (lf 3293455) (lf 999900283352629284) (lf 3293455) (lf 3293455))) (node (node (lf 85232590831888008332066826) (lf 8855419025868775440412) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34088551858214) (lf 1026943867054456904) (lf 34088551858214) (lf 34088551858214)) (node (lf 66526426865737) (lf 7305676342096147333132) (lf 66526426865737) (lf 66526426865737)) (node (lf 100064886702087) (lf 7969885246033140170794) (lf 100064886702087) (lf 100064886702087)))) (node (node (node (lf 7158066364012550996100) (lf 1026920779927552054) (lf 8781650087062056714310) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 8043645206227906461748) (lf 2886000675) (lf 2886000675)) (node (lf 1581121) (lf 6272523563778688778248) (lf 1581121) (lf 1581121)) (node (lf 61029942616103) (lf 7305604289999667413014) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7527046286980775231620) (lf 981901276059746388) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101166882259080) (lf 1035927976699035702) (lf 101166882259080) (lf 101166882259080)) (node (lf 48933166964805) (lf 6272640657369000624136) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023635) (lf 891797395594592282) (lf 2023635) (lf 2023635))) (node (node (lf 14295408787) (lf 810733699665920028) (lf 14295408787) (lf 14295408787)) (node (lf 11216124826914795126800) (lf 1026926274868215872) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1080987069697327248) (lf 6124985642184786214924) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3178785) (lf 855785095410728998) (lf 3178785) (lf 3178785))) (node (node (lf 1286173) (lf 810742495758942252) (lf 1286173) (lf 1286173)) (node (lf 9076626847213796245654) (lf 8486457149184428113996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 7305766414088694906892) (lf 122610245066955) (lf 122610245066955)) (node (lf 1026906483658555403) (lf 891809490222497840) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 11074117765) (lf 1026922978950807610) (lf 11074117765) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 8265060178308352278580) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4765294659) (lf 7305577260705321746440) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 8191210135125922136086) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695883) (lf 1035947767908483083) (lf 1695883) (lf 1695883)) (node (lf 837765199746654346) (lf 9150566945342316298294) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 99740291179273090748661770) (lf 7969759126551875895304) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712122584) (lf 765699904562872352) (lf 16712122584) (lf 16712122584))) (node (node (lf 100615985488019) (lf 819740901202378780) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557187619) (lf 981890278997311552) (lf 3557187619) (lf 3557187619)) (node (lf 46734814781461) (lf 8781325796003048243212) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260715) (lf 7969885243834116915238) (lf 3260715) (lf 3260715))) (node (node (lf 720662262378037388) (lf 7822284272944942678060) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16711688377) (lf 8486511196778003169364) (lf 16711688377) (lf 16711688377)) (node (lf 778271) (lf 7305586274501646270484) (lf 778271) (lf 778271)) (node (lf 864785695783780396) (lf 1071964475802632260) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 1188959098322862084) (lf 1008911876090232843) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1368103) (lf 8486511179185817124916) (lf 1368103) (lf 1368103)) (node (lf 55530505183301) (lf 8191029983444245594120) (lf 55530505183301) (lf 55530505183301)) (node (lf 60480320978986) (lf 7453205266386399789082) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 10805715085) (lf 1117015862219309152) (lf 10805715085) (lf 10805715085)) (node (lf 11611234445) (lf 8412580091001303466042) (lf 11611234445) (lf 11611234445)) (node (lf 5167939596) (lf 101164197412872) (lf 5167939596) (lf 5167939596)) (node (lf 3318163) (lf 972865487422292000) (lf 3318163) (lf 3318163))) (node (node (lf 14564139157) (lf 1035913683047874588) (lf 14564139157) (lf 14564139157)) (node (lf 29140480991253) (lf 1026932871938015304) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973270551) (lf 7969714092754625363980) (lf 5973270551) (lf 5973270551)) (node (lf 3162443) (lf 891813892698193962) (lf 3162443) (lf 3162443))) (node (node (lf 10671579287) (lf 9150503889449974857772) (lf 10671579287) (lf 10671579287)) (node (lf 1532085) (lf 9150593986731289870426) (lf 1532085) (lf 1532085)) (node (lf 123710025179297) (lf 7453205263087864905748) (lf 123710025179297) (lf 123710025179297)) (node (lf 864790088797028363) (lf 7453367415764194721854) (lf 864790088797028363) (lf 864790088797028363))))) (node (node (node (node (lf 1204357) (lf 837769595577647158) (lf 8781541999571487998020) (lf 1204357)) (node (lf 15100813471) (lf 9150666019036560490540) (lf 15100813471) (lf 15100813471)) (node (lf 106115691405487) (lf 1080989262411546724) (lf 106115691405487) (lf 106115691405487)) (node (lf 57181383442500) (lf 7305793440084505690132) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 42334217805837) (lf 9060565064) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416589991) (lf 7822284278442500816950) (lf 12416589991) (lf 12416589991)) (node (lf 4899528771) (lf 7305631303900850290696) (lf 4899528771) (lf 4899528771)) (node (lf 62129856913457) (lf 909828290133966874) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7748434236364146507923) (lf 1117024658312331376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 1008908578226700346) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 7969903241739952013320) (lf 16040714439) (lf 16040714439)) (node (lf 3227925) (lf 7305766427282834440228) (lf 3227925) (lf 3227925))) (node (node (lf 120407194837147) (lf 1008892085552283676) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015777091751) (lf 1117015860944044104) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272277) (lf 828759097855049740) (lf 15101272277) (lf 15101272277)) (node (lf 810733698323546123) (lf 1071950177185366058) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 2483101701) (lf 1080963975187660854) (lf 999917871512141912) (lf 2483101701)) (node (lf 15235063971) (lf 864790091615698996) (lf 15235063971) (lf 15235063971)) (node (lf 35738289045536) (lf 7231754255613330292744) (lf 35738289045536) (lf 35738289045536)) (node (lf 131407143526599) (lf 720658410730946582) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253963) (lf 1026937272601968724) (lf 253963) (lf 253963)) (node (lf 32438613270563) (lf 7822338321638029361206) (lf 32438613270563) (lf 32438613270563)) (node (lf 48933166964745) (lf 7231871349203642138632) (lf 48933166964745) (lf 48933166964745)) (node (lf 1728691) (lf 972862188887408666) (lf 1728691) (lf 1728691))) (node (node (lf 14295474325) (lf 8264952078723155656732) (lf 14295474325) (lf 14295474325)) (node (lf 16174686383) (lf 1116998268757803072) (lf 16174686383) (lf 16174686383)) (node (lf 696403) (lf 7010429357724455305228) (lf 696403) (lf 696403)) (node (lf 3195173) (lf 972878685722574886) (lf 3195173) (lf 3195173))) (node (node (lf 18143888187405) (lf 810742498040643628) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416639157) (lf 1008918473831350348) (lf 12416639157) (lf 12416639157)) (node (lf 122060489244874) (lf 7305793435686459179020) (lf 122060489244874) (lf 122060489244874)) (node (lf 1035913685531148316) (lf 1071953475720249392) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 13221798021) (lf 102261695397899) (lf 13221798021) (lf 13221798021)) (node (lf 15369281699) (lf 9150503893848021368884) (lf 15369281699) (lf 15369281699)) (node (lf 13624713411) (lf 5682272789415183171592) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642343) (lf 7969885235038023893014) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1433759) (lf 1117012563415990362) (lf 1433759) (lf 1433759)) (node (lf 26941055131685) (lf 8486529194683838267446) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410282221763) (lf 7010555456314998652936) (lf 120410282221763) (lf 120410282221763)) (node (lf 16711876792) (lf 891813892027105312) (lf 16711876792) (lf 16711876792))) (node (node (lf 14563860629) (lf 8043618171436002656284) (lf 14563860629) (lf 14563860629)) (node (lf 3959840803) (lf 8486511185782886891584) (lf 3959840803) (lf 3959840803)) (node (lf 46734747664404) (lf 7010456379322219577356) (lf 46734747664404) (lf 46734747664404)) (node (lf 3244337) (lf 909818391173873702) (lf 3244337) (lf 3244337))) (node (node (lf 4228128799) (lf 954857684640268332) (lf 4228128799) (lf 4228128799)) (node (lf 34638576050203) (lf 8486529211176512684116) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926708908190) (lf 828747003763834900) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 1008900880973791243) (lf 108864000032838) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 1188989885118226438) (lf 105562445267008) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 10847144912192639614982) (lf 8486529193584326639668) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926090784102505085681668) (lf 6125012661583527231496) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129856929895) (lf 7305649328194964455450) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879587985) (lf 125353654567012) (lf 11879587985) (lf 11879587985)) (node (lf 792728653582860428) (lf 981886979388538938) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713499443340) (lf 7453340364479616499720) (lf 112713499443340) (lf 112713499443340)) (node (lf 3260681) (lf 828755800930730020) (lf 3260681) (lf 3260681))) (node (node (lf 14564139145) (lf 8412634117704157593628) (lf 14564139145) (lf 14564139145)) (node (lf 3557064724) (lf 1008922871206674504) (lf 3557064724) (lf 3557064724)) (node (lf 51682952757318) (lf 7231862344203410636812) (lf 51682952757318) (lf 51682952757318)) (node (lf 3293515) (lf 101166479114282) (lf 3293515) (lf 3293515))) (node (node (lf 14966579351) (lf 954857686116761644) (lf 14966579351) (lf 14966579351)) (node (lf 1581229) (lf 9150621008329054142554) (lf 1581229) (lf 1581229)) (node (lf 1859683) (lf 828753600833699860) (lf 1859683) (lf 1859683)) (node (lf 918833289358835764) (lf 8781532989073698357310) (lf 918833289358835764) (lf 918833289358835764)))))) (node (node (node (node (node (lf 155653) (lf 1026919677798285323) (lf 8191264200311683235902) (lf 155653)) (node (lf 35736342732817) (lf 9150566939844758159404) (lf 35736342732817) (lf 35736342732817)) (node (lf 864793395117523100) (lf 8855464099248444571744) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 6913024035) (lf 828759098391920660) (lf 6913024035) (lf 6913024035))) (node (node (lf 221195) (lf 116557561364552) (lf 221195) (lf 221195)) (node (lf 15503515811) (lf 9150620987438333214772) (lf 15503515811) (lf 15503515811)) (node (lf 125908377247941) (lf 7305604282303086018568) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076833839) (lf 8191102050933888303130) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1812111379) (lf 1117018061242564708) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 1116994970222919738) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 7305793433487435923464) (lf 6375989319) (lf 6375989319)) (node (lf 3244301) (lf 7010555471708161441828) (lf 3244301) (lf 3244301))) (node (node (lf 972878685320429704) (lf 8412670146501176623132) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12416622757) (lf 1117009263874179144) (lf 12416622757) (lf 12416622757)) (node (lf 5973385289) (lf 7010510422517748121612) (lf 5973385289) (lf 5973385289)) (node (lf 3342697) (lf 7969849217236121141290) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1597575) (lf 100060390408203) (lf 7969903275824812474438) (lf 1597575)) (node (lf 12953329809) (lf 9150404814656219037748) (lf 12953329809) (lf 12953329809)) (node (lf 105015911309471) (lf 1117024657037197418) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369781444) (lf 891794097059708948) (lf 15369781444) (lf 15369781444))) (node (node (lf 81000834017453136196747268) (lf 954875280517398604) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12416491657) (lf 864791191127326774) (lf 12416491657) (lf 12416491657)) (node (lf 98531217785703672605851654) (lf 8781370829800298774536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194289) (lf 7305766421785276301338) (lf 16175194289) (lf 16175194289))) (node (node (lf 46731190509573) (lf 7822194192156302082076) (lf 46731190509573) (lf 46731190509573)) (node (lf 16040583343) (lf 9150620990736868098106) (lf 16040583343) (lf 16040583343)) (node (lf 16175079629) (lf 8781623031379431981064) (lf 16175079629) (lf 16175079629)) (node (lf 3293463) (lf 972867686445547556) (lf 3293463) (lf 3293463))) (node (node (lf 120409073901723) (lf 8855464061865049227292) (lf 120409073901723) (lf 120409073901723)) (node (lf 100617327796375) (lf 126450951569480) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909905947) (lf 855785093665898508) (lf 52232909905947) (lf 52232909905947)) (node (lf 837755301926486044) (lf 1071957878195994672) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 4630683653) (lf 864793392365174842) (lf 4630683653) (lf 4630683653)) (node (lf 15235113123) (lf 1008905279020531764) (lf 15235113123) (lf 15235113123)) (node (lf 106115691389089) (lf 630578721601978376) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143297191) (lf 747680008495218710) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187979) (lf 1117009263874179083) (lf 1187979) (lf 1187979)) (node (lf 90067113590792198824411146) (lf 8486457137089800208438) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57730333745161) (lf 747672311913824264) (lf 57730333745161) (lf 57730333745161)) (node (lf 136356019617974) (lf 8191093047033168429088) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 117110136283269) (lf 6863008536317934354460) (lf 117110136283269) (lf 117110136283269)) (node (lf 16174817457) (lf 8486457142587358347328) (lf 16174817457) (lf 16174817457)) (node (lf 14295916739) (lf 8191020978444014092300) (lf 14295916739) (lf 14295916739)) (node (lf 3227943) (lf 7305766428382346068006) (lf 3227943) (lf 3227943))) (node (node (lf 88521223397525) (lf 8486322023603420708908) (lf 88521223397525) (lf 88521223397525)) (node (lf 1515703) (lf 8855473095452583051340) (lf 1515703) (lf 1515703)) (node (lf 1826911) (lf 8781541968785162420236) (lf 1826911) (lf 1826911)) (node (lf 1116978478555529244) (lf 999903583229689918) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 319495) (lf 1116994970222805003) (lf 319495) (lf 319495)) (node (lf 15369347237) (lf 9150539922645040398388) (lf 15369347237) (lf 15369347237)) (node (lf 15235342531) (lf 6493929528659879837704) (lf 15235342531) (lf 15235342531)) (node (lf 66527500738633) (lf 999881587628425238) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1140957193) (lf 1026943867054456843) (lf 1140957193) (lf 1140957193)) (node (lf 26391299309580) (lf 9150620988537844842550) (lf 26391299309580) (lf 26391299309580)) (node (lf 981896882577490058) (lf 8781442887394336833544) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7382745150) (lf 7305766425083811184672) (lf 7382745150) (lf 7382745150))) (node (node (lf 14563860617) (lf 8043645193033766928412) (lf 14563860617) (lf 14563860617)) (node (lf 12550856883) (lf 9150611986836148224064) (lf 12550856883) (lf 12550856883)) (node (lf 118761551708356) (lf 6272613637970259607564) (lf 118761551708356) (lf 118761551708356)) (node (lf 3195205) (lf 8781650069469870669862) (lf 3195205) (lf 3195205))) (node (node (lf 4228112407) (lf 1080958476085690412) (lf 4228112407) (lf 4228112407)) (node (lf 12819325099) (lf 9150621005030519259220) (lf 12819325099) (lf 12819325099)) (node (lf 1843297) (lf 7969687075554907602964) (lf 1843297) (lf 1843297)) (node (lf 1116987273641295879) (lf 999917876880851032) (lf 1116987273641295879) (lf 1116987273641295879))))) (node (node (node (node (lf 286731) (lf 1035926879670681652) (lf 8781623061066245931070) (lf 286731)) (node (lf 10625612834976808796176) (lf 8486529189186280128556) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 35738356211759) (lf 9150621011627589025888) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007363) (lf 855785094202769428) (lf 15504007363) (lf 15504007363))) (node (node (lf 1269899) (lf 123154631229512) (lf 1269899) (lf 1269899)) (node (lf 100617059360931) (lf 7822257256844736544822) (lf 100617059360931) (lf 100617059360931)) (node (lf 1026937276964839618) (lf 693629116385280008) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131957436235982) (lf 7305676349792728727578) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12013707411) (lf 1117019160485757030) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 8486457139288823463994) (lf 4228243495) (lf 4228243495)) (node (lf 1695943) (lf 882780300735184904) (lf 1695943) (lf 1695943)) (node (lf 3211535) (lf 855785095276511268) (lf 3211535) (lf 3211535))) (node (node (lf 50031738724379) (lf 8265123215508996046876) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499191) (lf 119853881704520) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 6494019602851450667020) (lf 8120901705) (lf 8120901705)) (node (lf 3252619) (lf 7305793452179133595690) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 981884783653765174) (lf 972886378143219782) (lf 1335443)) (node (lf 1335331) (lf 9150422829054728552500) (lf 1335331) (lf 1335331)) (node (lf 864796144299262110) (lf 5903588682303826657288) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369535652) (lf 6272586621870053474326) (lf 15369535652) (lf 15369535652))) (node (node (lf 7526974222789667537028) (lf 112159515033676) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96768164659336) (lf 981884780365283382) (lf 96768164659336) (lf 96768164659336)) (node (lf 126457193447558) (lf 7231862342004387381256) (lf 126457193447558) (lf 126457193447558)) (node (lf 679987) (lf 7305793443383040573466) (lf 679987) (lf 679987))) (node (node (lf 10182981046450943836164) (lf 774704904928591900) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 62125695672337) (lf 954868679756546112) (lf 62125695672337) (lf 62125695672337)) (node (lf 131956429406412) (lf 5682263784414951669772) (lf 131956429406412) (lf 131956429406412)) (node (lf 3277083) (lf 8781415882289246978086) (lf 3277083) (lf 3277083))) (node (node (lf 8043618172539944263818) (lf 9150620974244193681436) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 7010591510958326464662) (lf 136347495776328) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51683154083866) (lf 999900281742016524) (lf 51683154083866) (lf 51683154083866)) (node (lf 954848891969896476) (lf 7305793455477668479024) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 11074084997) (lf 981886982677020730) (lf 11074084997) (lf 11074084997)) (node (lf 55528894275619) (lf 1080962874132201524) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115288670369) (lf 5903624711100845686792) (lf 106115288670369) (lf 106115288670369)) (node (lf 1071983720075411622) (lf 101165136936982) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695889) (lf 1008926172627337306) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 8265123229802647207990) (lf 102816082649251) (lf 102816082649251)) (node (lf 58829979623499) (lf 7010528434717234380808) (lf 58829979623499) (lf 58829979623499)) (node (lf 991320) (lf 747685506053357600) (lf 991320) (lf 991320))) (node (node (lf 10671546515) (lf 8043600157037493141532) (lf 10671546515) (lf 10671546515)) (node (lf 1466419) (lf 8265123235300205346880) (lf 1466419) (lf 1466419)) (node (lf 981901281160872082) (lf 828744804203675660) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3162411) (lf 7305793449980110340134) (lf 3162411) (lf 3162411))) (node (node (lf 10537361549) (lf 7822257251347178405932) (lf 10537361549) (lf 10537361549)) (node (lf 16711622837) (lf 8265123246295321624660) (lf 16711622837) (lf 16711622837)) (node (lf 6376087631) (lf 8781650055176219508748) (lf 6376087631) (lf 6376087631)) (node (lf 819749699241558060) (lf 909834889216999492) (lf 819749699241558060) (lf 819749699241558060)))) (node (node (node (lf 1368199) (lf 954868679756480523) (lf 1368199) (lf 1368199)) (node (lf 125905692565637) (lf 8855419039062914973748) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336097181763) (lf 7305586267904576503816) (lf 42336097181763) (lf 42336097181763)) (node (lf 61030076604459) (lf 7010483408616565243930) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288473609) (lf 1035951068926492768) (lf 3288473609) (lf 3288473609)) (node (lf 11879686315) (lf 7822284280641524072506) (lf 11879686315) (lf 11879686315)) (node (lf 5167988804) (lf 909828288926007304) (lf 5167988804) (lf 5167988804)) (node (lf 3252619) (lf 882793494874718240) (lf 3252619) (lf 3252619))) (node (node (lf 14563942549) (lf 954848888547246108) (lf 14563942549) (lf 14563942549)) (node (lf 12550824083) (lf 1080969471202246720) (lf 12550824083) (lf 12550824083)) (node (lf 118761551593620) (lf 7231844329804901122060) (lf 118761551593620) (lf 118761551593620)) (node (lf 3227975) (lf 7969786166841337839658) (lf 3227975) (lf 3227975))) (node (node (lf 10805829783) (lf 8412634126500250615852) (lf 10805829783) (lf 10805829783)) (node (lf 105015911211163) (lf 8412724223781565628506) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510329888) (lf 7010483405318030360596) (lf 6510329888) (lf 6510329888)) (node (lf 819754097556504628) (lf 1071978769453793374) (lf 819754097556504628) (lf 819754097556504628))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116991671687872523) (lf 7453376426261984362564) (lf 77978150488493595035746308)) (node (lf 10625756967207516209168) (lf 8855473077860397006892) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 4228341815) (lf 1035953265735155812) (lf 4228341815) (lf 4228341815)) (node (lf 57731139264581) (lf 7231979442191768993812) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 24740957921293) (lf 126452897726536) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879637157) (lf 8486340043499488362550) (lf 11879637157) (lf 11879637157)) (node (lf 8412670172895966150788) (lf 828750301493461000) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1080995317645164718) (lf 855785094605422618) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14161207443) (lf 136347495776267) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 9150566947541339553850) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 8191246156226359771144) (lf 14966972619) (lf 14966972619)) (node (lf 3326223) (lf 101166076461092) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897477251082) (lf 9150566931048665137180) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34088551858198) (lf 1035951066443415624) (lf 34088551858198) (lf 34088551858198)) (node (lf 66526963769417) (lf 7453250294686092181516) (lf 66526963769417) (lf 66526963769417)) (node (lf 126452897726475) (lf 891806191687614506) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 1089541) (lf 1035927978913873974) (lf 1071965570348154950) (lf 1089541)) (node (lf 11208532131) (lf 8265006135112823734324) (lf 11208532131) (lf 11208532131)) (node (lf 35738356162593) (lf 6493884492663606050824) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731273252903) (lf 8191048005539336503318) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 253969) (lf 981901276328181844) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 100062672257078) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 6494001586253917896712) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023603) (lf 8781541976481743814682) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670547) (lf 7527082315773431414812) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124835161333678096) (lf 1035933474257174592) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 131956429406352) (lf 6272559594774731063308) (lf 131956429406352) (lf 131956429406352)) (node (lf 3211553) (lf 882806693175001126) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236565) (lf 7822230229749414133804) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076653869361651826838) (lf 954875278302806092) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066907) (lf 7453340366678639755276) (lf 122610245066907) (lf 122610245066907)) (node (lf 1026906486276390940) (lf 8781541988576371720240) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 13221601413) (lf 1035930177937129530) (lf 13221601413) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 8412634130898297126964) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033730115) (lf 7969660047360073564168) (lf 5033730115) (lf 5033730115)) (node (lf 62129454243941) (lf 855766399552307222) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1302663) (lf 1035947770391609434) (lf 1302663) (lf 1302663)) (node (lf 837764100167843978) (lf 8412724203990356328502) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99740291233317385855918090) (lf 8191120055436793167880) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16712122552) (lf 7305703374689027883040) (lf 16712122552) (lf 16712122552))) (node (node (lf 819742003734659206) (lf 9150404801462079504412) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3557187603) (lf 8855419045659984740416) (lf 3557187603) (lf 3557187603)) (node (lf 48933972254741) (lf 6125012663782550487052) (lf 48933972254741) (lf 48933972254741)) (node (lf 3309867) (lf 8191246172719034187814) (lf 3309867) (lf 3309867))) (node (node (lf 1302559) (lf 864785693569187884) (lf 1302559) (lf 1302559)) (node (lf 16711688377) (lf 1008922871877861460) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195727) (lf 675621314945531924) (lf 123710025195727) (lf 123710025195727)) (node (lf 94567328710700) (lf 909835988728627270) (lf 94567328710700) (lf 94567328710700)))) (node (node (node (lf 9740205138888510980100) (lf 1035933476472012864) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 30239724199971) (lf 1008905279691817012) (lf 30239724199971) (lf 30239724199971)) (node (lf 55531042054213) (lf 675614717875765256) (lf 55531042054213) (lf 55531042054213)) (node (lf 60480320782378) (lf 7969714100451206758426) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 11879456909) (lf 1035953267681312868) (lf 11879456909) (lf 11879456909)) (node (lf 97318390243469) (lf 8486367067296275890234) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980293) (lf 1071957875511640072) (lf 13758980293) (lf 13758980293)) (node (lf 3178761) (lf 828753601907441700) (lf 3178761) (lf 3178761))) (node (node (lf 12416458889) (lf 85769021095964) (lf 12416458889) (lf 12416458889)) (node (lf 3557179428) (lf 1035940071326974024) (lf 3557179428) (lf 3557179428)) (node (lf 6376022039) (lf 8191075021639542636556) (lf 6376022039) (lf 6376022039)) (node (lf 3195211) (lf 909828291207708714) (lf 3195211) (lf 3195211))) (node (node (lf 12819095707) (lf 8265096202707324796972) (lf 12819095707) (lf 12819095707)) (node (lf 1532077) (lf 8486529214475047567450) (lf 1532077) (lf 1532077)) (node (lf 15101321377) (lf 7969714097152671875092) (lf 15101321377) (lf 15101321377)) (node (lf 864790093830291508) (lf 7969876249829001691198) (lf 864790093830291508) (lf 864790093830291508))))) (node (node (node (node (lf 1335429) (lf 864791188308672523) (lf 909834883848290372) (lf 1335429)) (node (lf 123708011454623) (lf 819754093060210740) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691405471) (lf 1117018059967381604) (lf 106115691405471) (lf 106115691405471)) (node (lf 57181383442468) (lf 882786897804951572) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 80999653353768227677749252) (lf 9329000520) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879637129) (lf 8043645207327418089526) (lf 11879637129) (lf 11879637129)) (node (lf 5302198343) (lf 7453205256490795139080) (lf 5302198343) (lf 5302198343)) (node (lf 7584202856) (lf 972878684917268506) (lf 7584202856) (lf 7584202856))) (node (node (lf 1220629) (lf 6641602571436743295004) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 9150593969139103825978) (lf 12819226795) (lf 12819226795)) (node (lf 16040845519) (lf 8191264170624869285896) (lf 16040845519) (lf 16040845519)) (node (lf 3162391) (lf 8781505953182282924068) (lf 3162391) (lf 3162391))) (node (node (lf 120407060603027) (lf 8855446047466539712540) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091735) (lf 1035953265466703944) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885013) (lf 7010555458514021908492) (lf 16711885013) (lf 16711885013)) (node (lf 810733704162213916) (lf 891813893100847152) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 4630585349) (lf 1080963975456096310) (lf 1071975465952804952) (lf 4630585349)) (node (lf 11476983971) (lf 9150449850652492824628) (lf 11476983971) (lf 11476983971)) (node (lf 4362469408) (lf 7305541231908302716936) (lf 4362469408) (lf 4362469408)) (node (lf 131407143526567) (lf 828752501456273430) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385055) (lf 1035944469373550603) (lf 385055) (lf 385055)) (node (lf 58826892337187) (lf 918834386655871030) (lf 58826892337187) (lf 58826892337187)) (node (lf 57729259986953) (lf 7305658325498614562824) (lf 57729259986953) (lf 57729259986953)) (node (lf 135255098540210) (lf 8781650062872800903194) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12147925125) (lf 8412526031313100505116) (lf 12147925125) (lf 12147925125)) (node (lf 132504104607919) (lf 9150503900445091135552) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107603027) (lf 7231790286609372577804) (lf 6107603027) (lf 6107603027)) (node (lf 3227941) (lf 999900283486847014) (lf 3227941) (lf 3227941))) (node (node (lf 17594132414484) (lf 9150395803058917769260) (lf 17594132414484) (lf 17594132414484)) (node (lf 136901614297269) (lf 9150593979034708475980) (lf 136901614297269) (lf 136901614297269)) (node (lf 122060489244826) (lf 7453376395475658784780) (lf 122060489244826) (lf 122060489244826)) (node (lf 85769020735499) (lf 882809992917844030) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 7231862348606289805445) (lf 102263910383674) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125905692565667) (lf 8265096207105371308084) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161584323) (lf 5903633718300100444168) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243913) (lf 8191246163922941165590) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1695903) (lf 1117012562409111563) (lf 1695903) (lf 1695903)) (node (lf 26941055131661) (lf 1026920777712959542) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410416439491) (lf 7231916385199915925512) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449862207) (lf 972878685319921696) (lf 7449862207) (lf 7449862207))) (node (node (lf 10805764233) (lf 8264979100320919928860) (lf 10805764233) (lf 10805764233)) (node (lf 3959840787) (lf 1008911876761583680) (lf 3959840787) (lf 3959840787)) (node (lf 48384216432660) (lf 7231817308207136849932) (lf 48384216432660) (lf 48384216432660)) (node (lf 3260721) (lf 8781559997477323096102) (lf 3260721) (lf 3260721))) (node (node (lf 6375612447) (lf 981879282807144492) (lf 6375612447) (lf 6375612447)) (node (lf 34088820293674) (lf 1026937270387376212) (lf 34088820293674) (lf 34088820293674)) (node (lf 123160269373598) (lf 7010456383720266088468) (lf 123160269373598) (lf 123160269373598)) (node (lf 1035922481355735084) (lf 1071965575314260038) (lf 1035922481355735084) (lf 1035922481355735084)))) (node (node (node (lf 1122437) (lf 1116998268757737483) (lf 1122437) (lf 1122437)) (node (lf 10847144912193109417990) (lf 1026919678201331764) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 97926681115943860034904068) (lf 6272586614173472079880) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7584211051) (lf 828753601236353050) (lf 7584211051) (lf 7584211051))) (node (node (lf 1319057) (lf 1080989264223535204) (lf 1319057) (lf 1319057)) (node (lf 1433647) (lf 1008908577555415098) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 7969849198544423469064) (lf 1695823) (lf 1695823)) (node (lf 3293449) (lf 7010528450110397169700) (lf 3293449) (lf 3293449))) (node (node (lf 828750302433935496) (lf 8486421093999130017820) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 101716973740197) (lf 1026937269984591944) (lf 101716973740197) (lf 101716973740197)) (node (lf 51682952757270) (lf 7305649320498383061004) (lf 51682952757270) (lf 51682952757270)) (node (lf 3342667) (lf 1071957877793341482) (lf 3342667) (lf 3342667))) (node (node (lf 14966841503) (lf 8855392013067104190508) (lf 14966841503) (lf 14966841503)) (node (lf 1581213) (lf 1117012562409242714) (lf 1581213) (lf 1581213)) (node (lf 6913040483) (lf 7305658332095684329492) (lf 6913040483) (lf 6913040483)) (node (lf 954862086377865268) (lf 7969885257028256448574) (lf 954862086377865268) (lf 954862086377865268)))))) (node (node (node (node (node (lf 286725) (lf 1026919680415924276) (lf 909831585313407038) (lf 286725)) (node (lf 53328528777233) (lf 8486511174787770613804) (lf 53328528777233) (lf 53328528777233)) (node (lf 1564735) (lf 9150612004428334268512) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 7305703368091958116372) (lf 15504023779) (lf 15504023779))) (node (node (lf 352267) (lf 119852807815179) (lf 352267) (lf 352267)) (node (lf 12282355879) (lf 1116991671688314932) (lf 12282355879) (lf 12282355879)) (node (lf 117111747289221) (lf 7453178234893030866952) (lf 117111747289221) (lf 117111747289221)) (node (lf 110620845065368920025317422) (lf 747682207518474266) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1812127763) (lf 126453166194790) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 9150503897146556252218) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 7453367386077380771848) (lf 7449731143) (lf 7449731143)) (node (lf 3260685) (lf 7305703376888051138596) (lf 3260685) (lf 3260685))) (node (node (lf 972878685320413320) (lf 8486457122796149047324) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12416622741) (lf 1008926169741606984) (lf 12416622741) (lf 12416622741)) (node (lf 8120901717) (lf 7305658327697637818380) (lf 8120901717) (lf 8120901717)) (node (lf 3285391) (lf 8191210146121038413866) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 100064886849590) (lf 909835983359918150) (lf 1204363)) (node (lf 15100813457) (lf 837768491569725492) (lf 15100813457) (lf 15100813457)) (node (lf 7084410014100092207262) (lf 5460866824533992112136) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15369781412) (lf 972858890352525332) (lf 15369781412) (lf 15369781412))) (node (node (lf 112711552835717) (lf 981896878281670732) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416589961) (lf 9150449851752004452406) (lf 12416589961) (lf 12416589961)) (node (lf 127007486173379) (lf 6272631650169745866760) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175186096) (lf 7453340374375221149722) (lf 16175186096) (lf 16175186096))) (node (node (lf 46732801187861) (lf 8264916049926136627228) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 1116994970223198266) (lf 1450033) (lf 1450033)) (node (lf 15101173905) (lf 999873891047030792) (lf 15101173905) (lf 15101173905)) (node (lf 3162395) (lf 828755801064947750) (lf 3162395) (lf 3162395))) (node (node (lf 120409073868947) (lf 9150611967044938924060) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642742935) (lf 1080990361923141704) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 891813890684928012) (lf 52232909840411) (lf 52232909840411)) (node (lf 864776894657298443) (lf 7305766433879904206896) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 4630814725) (lf 102263910105146) (lf 4630814725) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 1026919677798449204) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953526449) (lf 8781280757807751200776) (lf 12953526449) (lf 12953526449)) (node (lf 135805189808295) (lf 8781442895090918227990) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187975) (lf 1117009265149542484) (lf 1187975) (lf 1187975)) (node (lf 90068884478223274941366282) (lf 954863183674900534) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 8781397851398063046664) (lf 1663051) (lf 1663051)) (node (lf 2039929) (lf 738678306798600224) (lf 2039929) (lf 2039929))) (node (node (lf 7822230220957683957892) (lf 7084369465202851627036) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174686353) (lf 954868681233039424) (lf 16174686353) (lf 16174686353)) (node (lf 14295916691) (lf 666609717644263436) (lf 14295916691) (lf 14295916691)) (node (lf 3260711) (lf 8191210143922015158310) (lf 3260711) (lf 3260711))) (node (node (lf 88521223397517) (lf 819749697295401004) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622839) (lf 9150621000632472748108) (lf 16711622839) (lf 16711622839)) (node (lf 6510338139) (lf 909804097522712588) (lf 6510338139) (lf 6510338139)) (node (lf 1116978477548142603) (lf 104465953521726) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 581639) (lf 1116994971498381370) (lf 581639) (lf 581639)) (node (lf 12148056197) (lf 8265123228703135580212) (lf 12148056197) (lf 12148056197)) (node (lf 14161633475) (lf 828744803935240200) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642313) (lf 6125039693076896153626) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2214731789) (lf 1026943869671735392) (lf 2214731789) (lf 2214731789)) (node (lf 24741830492172) (lf 1116992771199942710) (lf 24741830492172) (lf 24741830492172)) (node (lf 981897982089117834) (lf 855785093397463048) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3187075) (lf 8191210140623480274976) (lf 3187075) (lf 3187075))) (node (node (lf 14564139159) (lf 8265006121918684200988) (lf 14564139159) (lf 14564139159)) (node (lf 12282388643) (lf 1035933474525855808) (lf 12282388643) (lf 12282388643)) (node (lf 118761551708308) (lf 6493974566855176880140) (lf 118761551708308) (lf 118761551708308)) (node (lf 3227973) (lf 828759099868315690) (lf 3227973) (lf 3227973))) (node (node (lf 6375596055) (lf 1116987273641525292) (lf 6375596055) (lf 6375596055)) (node (lf 12819325083) (lf 1080980466318524500) (lf 12819325083) (lf 12819325083)) (node (lf 53332690018337) (lf 8781343814799604269076) (lf 53332690018337) (lf 53332690018337)) (node (lf 1116987274648551468) (lf 118759604682840) (lf 1116987274648551468) (lf 1116987274648551468))))) (node (node (node (node (lf 548875) (lf 98965375500340) (lf 999903577860980798) (lf 548875)) (node (lf 10625756950164884652048) (lf 1026915280154820652) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4362592311) (lf 1080987063388291168) (lf 4362592311) (lf 4362592311)) (node (lf 15504007331) (lf 891813891221798932) (lf 15504007331) (lf 15504007331))) (node (node (lf 1400971) (lf 125351037042695) (lf 1400971) (lf 1400971)) (node (lf 127005875298467) (lf 8043618185729653817398) (lf 127005875298467) (lf 127005875298467)) (node (lf 954875284410613892) (lf 6125039683181291503624) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131957436235950) (lf 828759098794573850) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14161191059) (lf 1117019159478976523) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 8855392020763685584954) (lf 7449468967) (lf 7449468967)) (node (lf 1827023) (lf 8781532959386884407304) (lf 1827023) (lf 1827023)) (node (lf 3244303) (lf 909828290805055524) (lf 3244303) (lf 3244303))) (node (node (lf 50031738740763) (lf 8412697168098940895260) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307680279) (lf 1080983764853276744) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287332425) (lf 828755799320117260) (lf 53332287332425) (lf 53332287332425)) (node (lf 3187075) (lf 882798992432857130) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 1008906378532012043) (lf 8781623065464292442182) (lf 1597587)) (node (lf 2617548835) (lf 864790089333997620) (lf 2617548835) (lf 2617548835)) (node (lf 864796144030826654) (lf 6051162634893771505672) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892455) (lf 828747003898052630) (lf 1892455) (lf 1892455))) (node (node (lf 7527046280383705464964) (lf 1117004865827602443) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101166211170440) (lf 1008906378532159542) (lf 101166211170440) (lf 101166211170440)) (node (lf 126457663250566) (lf 7969732104954111623176) (lf 126457663250566) (lf 126457663250566)) (node (lf 6577340466) (lf 7453376403172240179226) (lf 6577340466) (lf 6577340466))) (node (node (lf 10537312403) (lf 9150359765465805717532) (lf 10537312403) (lf 10537312403)) (node (lf 62126769446929) (lf 981890277923422272) (lf 62126769446929) (lf 62126769446929)) (node (lf 123159128408208) (lf 5903624713299868942348) (lf 123159128408208) (lf 123159128408208)) (node (lf 3293467) (lf 828759099599880230) (lf 3293467) (lf 3293467))) (node (node (lf 8043618171440365453450) (lf 1116978477548781596) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9076653869361651925158) (lf 1117024657037197384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 50033282596890) (lf 101164465848332) (lf 50033282596890) (lf 50033282596890)) (node (lf 954848892238331932) (lf 882802290967740464) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 13221568645) (lf 1008908580441292858) (lf 13221568645) (lf 13221568645)) (node (lf 55528894341157) (lf 1116991671688036404) (lf 55528894341157) (lf 55528894341157)) (node (lf 869299194036617376) (lf 828743704423596040) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1108012517094375590) (lf 1071957876451164182) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1302667) (lf 1026940570868416602) (lf 1302667) (lf 1302667)) (node (lf 6862972516324592599178) (lf 8412697182392592056374) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829979607107) (lf 7305676339897124077576) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121024600) (lf 828755800662294560) (lf 8121024600) (lf 8121024600))) (node (node (lf 12282159251) (lf 8264961085922410414108) (lf 12282159251) (lf 12282159251)) (node (lf 3691421747) (lf 8412697187890150195264) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 7305586270103599759372) (lf 1744981) (lf 1744981)) (node (lf 3195179) (lf 882796793409601574) (lf 3195179) (lf 3195179))) (node (node (lf 10805813389) (lf 9150422824656682041388) (lf 10805813389) (lf 10805813389)) (node (lf 16711622837) (lf 9150566961834990714964) (lf 16711622837) (lf 16711622837)) (node (lf 778331) (lf 1071933684510949388) (lf 778331) (lf 778331)) (node (lf 819749699509993516) (lf 999906881764573252) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 1630343) (lf 954868683447631936) (lf 1630343) (lf 1630343)) (node (lf 125906229436549) (lf 9150566944242804670516) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412128323) (lf 7453160220494521352200) (lf 46734412128323) (lf 46734412128323)) (node (lf 58830516477995) (lf 7231844337501482516506) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288604689) (lf 1117015861950873696) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292621) (lf 8043645209526441345082) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167988748) (lf 972878683709308936) (lf 5167988748) (lf 5167988748)) (node (lf 3260675) (lf 7969885240535582031904) (lf 3260675) (lf 3260675))) (node (node (lf 12416360585) (lf 1008892084880998428) (lf 12416360585) (lf 12416360585)) (node (lf 6863008549520194945170) (lf 1116998268758081600) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6376071239) (lf 7305631306099873546252) (lf 6376071239) (lf 6376071239)) (node (lf 3293511) (lf 8781442906086034505770) (lf 3293511) (lf 3293511))) (node (node (lf 12819112095) (lf 8486421102795223040044) (lf 12819112095) (lf 12819112095)) (node (lf 855786745484361882) (lf 8486511200076538052698) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510280736) (lf 7231844334202947633172) (lf 6510280736) (lf 6510280736)) (node (lf 837768490630152203) (lf 130854232637544) (lf 837768490630152203) (lf 837768490630152203))))) (node (node (node (node (lf 1106053) (lf 1116991672963498036) (lf 7969885260326791331908) (lf 1106053)) (node (lf 10805829789) (lf 9150620983040286703660) (lf 10805829789) (lf 10805829789)) (node (lf 96111964126363120197550110) (lf 8855473108646722584676) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57731139264549) (lf 7305766418486741418004) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 24740957888517) (lf 126450682888203) (lf 24740957888517) (lf 24740957888517)) (node (lf 12416508069) (lf 9150422830154240180278) (lf 12416508069) (lf 12416508069)) (node (lf 1026937276964839556) (lf 7010483398720960593928) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407076245678) (lf 882806692369694746) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12013756563) (lf 136348770959466) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 8412724206189379584058) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 891787499989942280) (lf 16040714443) (lf 16040714443)) (node (lf 3178773) (lf 1071957877390688292) (lf 3178773) (lf 3178773))) (node (node (lf 85232590957989897410068490) (lf 8412724189696705167388) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 101717107957927) (lf 123152416637000) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900407449987481672) (lf 7969759128750899150860) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 136348770959367) (lf 8781541985277836836906) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 872488965) (lf 1035927979182309430) (lf 972888577166475338) (lf 872488965)) (node (lf 11476967587) (lf 8412580087702768582708) (lf 11476967587) (lf 11476967587)) (node (lf 4362584112) (lf 828739306377019400) (lf 4362584112) (lf 4362584112)) (node (lf 61029808136231) (lf 7010483406417541988374) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385041) (lf 1008922873824018516) (lf 385041) (lf 385041)) (node (lf 32438747504683) (lf 1080963973643829302) (lf 32438747504683) (lf 32438747504683)) (node (lf 40136939708425) (lf 828753600028393480) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859795) (lf 8781559990880253329434) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283283) (lf 7822230220953321111580) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702701) (lf 105560230395968) (lf 11879702701) (lf 11879702701)) (node (lf 131956429389968) (lf 6493920523659648335884) (lf 131956429389968) (lf 131956429389968)) (node (lf 3244321) (lf 891813892429758502) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236557) (lf 8264952087519248678956) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653868811560468630) (lf 9150539935839179931724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 8191210129628363997196) (lf 122610245001371) (lf 122610245001371)) (node (lf 1035913685262712860) (lf 8781560002974881234992) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 11074183301) (lf 1035930175722176523) (lf 11074183301) (lf 11074183301)) (node (lf 11611185315) (lf 8486421107193269551156) (lf 11611185315) (lf 11611185315)) (node (lf 5033746499) (lf 8191020976244990836744) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 7305793441184017317910) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433735) (lf 119856096428122) (lf 1433735) (lf 1433735)) (node (lf 837765199679471754) (lf 8855446061760190873654) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 99740291233317385788735498) (lf 8781415865796572561416) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905708208312) (lf 792721502327144480) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10805764245) (lf 7084387479601361141788) (lf 10805764245) (lf 10805764245)) (node (lf 3959873587) (lf 9150566950839874437184) (lf 3959873587) (lf 3959873587)) (node (lf 48384216547396) (lf 6272586616372495335436) (lf 48384216547396) (lf 48384216547396)) (node (lf 3178801) (lf 891803992664358950) (lf 3178801) (lf 3178801))) (node (node (lf 2214846491) (lf 9150449846254446313516) (lf 2214846491) (lf 2214846491)) (node (lf 2039993) (lf 8855446078252865290324) (lf 2039993) (lf 2039993)) (node (lf 123710025195679) (lf 6125012668180596998164) (lf 123710025195679) (lf 123710025195679)) (node (lf 954857688331354156) (lf 972886383511928902) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 9740205138888510980100) (lf 1035933476740448320) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 8855446060660679245876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55531042086981) (lf 8781325793804024987656) (lf 55531042086981) (lf 55531042086981)) (node (lf 58830449360938) (lf 720660609754202138) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1187981) (lf 1035953265466703883) (lf 1187981) (lf 1187981)) (node (lf 11879686285) (lf 9150449853951027707962) (lf 11879686285) (lf 11879686285)) (node (lf 13758980237) (lf 7231979435594699227144) (lf 13758980237) (lf 13758980237)) (node (lf 3211529) (lf 7010510435711887654948) (lf 3211529) (lf 3211529))) (node (node (lf 14563942537) (lf 1080949679992668188) (lf 14563942537) (lf 14563942537)) (node (lf 3557179412) (lf 1117004865827602504) (lf 3557179412) (lf 3557179412)) (node (lf 5570617367) (lf 720652913172807692) (lf 5570617367) (lf 5570617367)) (node (lf 3244363) (lf 972878685991010346) (lf 3244363) (lf 3244363))) (node (node (lf 14966579355) (lf 8412670155297269645356) (lf 14966579355) (lf 14966579355)) (node (lf 1532061) (lf 1026940568922259546) (lf 1532061) (lf 1532061)) (node (lf 15101272225) (lf 8781370836397368541204) (lf 15101272225) (lf 15101272225)) (node (lf 98965106786356) (lf 8191237178713918963774) (lf 98965106786356) (lf 98965106786356))))) (node (node (node (node (lf 1597573) (lf 864791193341919286) (lf 972885278631592004) (lf 1597573)) (node (lf 10805813393) (lf 8043600170231632674868) (lf 10805813393) (lf 10805813393)) (node (lf 106115691372719) (lf 9150666049822886068324) (lf 106115691372719) (lf 106115691372719)) (node (lf 55531914428452) (lf 7453376399873705295892) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 81000833945388945089052676) (lf 131950724382792) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416508041) (lf 8265006136212335362102) (lf 12416508041) (lf 12416508041)) (node (lf 6912811079) (lf 7969714090555602108424) (lf 6912811079) (lf 6912811079)) (node (lf 62129789796400) (lf 999900282681540634) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 29139004465171) (lf 7084324429206577840156) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452267) (lf 8855464078357723643962) (lf 16040452267) (lf 16040452267)) (node (lf 15101190349) (lf 909801898499457032) (lf 15101190349) (lf 15101190349)) (node (lf 3211543) (lf 7969876235535350530084) (lf 3211543) (lf 3211543))) (node (node (lf 120409073885339) (lf 9150593952646429409308) (lf 120409073885339) (lf 120409073885339)) (node (lf 101717107859607) (lf 125351439925320) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950553) (lf 7305703363693911605260) (lf 16711950553) (lf 16711950553)) (node (lf 819740897712504843) (lf 909828291610361904) (lf 819740897712504843) (lf 819740897712504843)))) (node (node (node (lf 1409392645) (lf 1116992772206690358) (lf 1071978764487688286) (lf 1409392645)) (node (lf 12013854883) (lf 918833285130944564) (lf 12013854883) (lf 12013854883)) (node (lf 12953575609) (lf 7453115184498247565320) (lf 12953575609) (lf 12953575609)) (node (lf 127008828350631) (lf 738672809240461334) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647199) (lf 1035944471856726100) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 9150503894947532996662) (lf 58827831877675) (lf 58827831877675)) (node (lf 57730333745221) (lf 7453232278088559411208) (lf 57730333745221) (lf 57730333745221)) (node (lf 16712130791) (lf 1071941381092343834) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408773) (lf 8486313007608072929308) (lf 14295408773) (lf 14295408773)) (node (lf 12953460909) (lf 8043735284817523802176) (lf 12953460909) (lf 12953460909)) (node (lf 745555) (lf 7305577262904345001996) (lf 745555) (lf 745555)) (node (lf 3309861) (lf 101166210678822) (lf 3309861) (lf 3309861))) (node (node (lf 17594132414476) (lf 819749695013699628) (lf 17594132414476) (lf 17594132414476)) (node (lf 12953526455) (lf 8486529206778466173004) (lf 12953526455) (lf 12953526455)) (node (lf 122060489179290) (lf 7969885229540465754124) (lf 122060489179290) (lf 122060489179290)) (node (lf 85771235967004) (lf 891817192172601406) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 1105927) (lf 1080966172666970123) (lf 1105927) (lf 1105927)) (node (lf 125906229436579) (lf 8412670159695316156468) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235326147) (lf 6051207670890045292552) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755017) (lf 891795196571336726) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695919) (lf 1117012563684425818) (lf 1695919) (lf 1695919)) (node (lf 24741897609229) (lf 8855464076158700388406) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 7305703361494888349704) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 901214) (lf 999900283084193824) (lf 901214) (lf 901214))) (node (node (lf 12416458903) (lf 9150422815860589019164) (lf 12416458903) (lf 12416458903)) (node (lf 12282405043) (lf 9150593972437638709312) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530437) (lf 7305604284502109274124) (lf 119311307530437) (lf 119311307530437)) (node (lf 3309873) (lf 8191327237512327004198) (lf 3309873) (lf 3309873))) (node (node (lf 2080595991) (lf 1008900880974020652) (lf 2080595991) (lf 2080595991)) (node (lf 34088820293658) (lf 9150611997831264501844) (lf 34088820293658) (lf 34088820293658)) (node (lf 1008928926708908190) (lf 7231817312605183361044) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 1035922479140667403) (lf 972888582535184458) (lf 1035922479140667403) (lf 1035922479140667403)))) (node (node (node (lf 1187977) (lf 1116998270033264704) (lf 1187977) (lf 1187977)) (node (lf 88859811120685952352403462) (lf 8855464075059188760628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289283) (lf 828747002958528520) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856929839) (lf 7010510430214329516058) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1450129) (lf 1117018059967332359) (lf 1450129) (lf 1450129)) (node (lf 3288719403) (lf 1026922976333332538) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 8191210127429340741640) (lf 5302214727) (lf 5302214727)) (node (lf 3326217) (lf 7305676355290286866468) (lf 3326217) (lf 3326217))) (node (node (lf 972865490509791368) (lf 918820093004709916) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12148170917) (lf 1035944469373550664) (lf 12148170917) (lf 12148170917)) (node (lf 51682550005782) (lf 7453223273088327909388) (lf 51682550005782) (lf 51682550005782)) (node (lf 3277145) (lf 7231979454286396899370) (lf 3277145) (lf 3277145))) (node (node (lf 8191210140627843104918) (lf 9150539918246993887276) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1482925) (lf 9150666044325327929434) (lf 1482925) (lf 1482925)) (node (lf 7181475939) (lf 6494019607249497178132) (lf 7181475939) (lf 7181475939)) (node (lf 981883684142137396) (lf 8191246185913173721150) (lf 981883684142137396) (lf 981883684142137396)))))) (node (node (node (node (node (lf 548869) (lf 1035926879402246196) (lf 8191327250706466537534) (lf 548869)) (node (lf 53330676293661) (lf 1008900881645305900) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356244535) (lf 1035951066711900256) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789635) (lf 7453277320681902964756) (lf 15369789635) (lf 15369789635))) (node (node (lf 614411) (lf 119856096297032) (lf 614411) (lf 614411)) (node (lf 15503581351) (lf 9150666023434607001652) (lf 15503581351) (lf 15503581351)) (node (lf 125907840311429) (lf 7969687068957837836296) (lf 125907840311429) (lf 125907840311429)) (node (lf 132507192058063) (lf 828755800259641370) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10134659219) (lf 1080990363466727526) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 8265096210403906191418) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 7969876220142187741192) (lf 7449862223) (lf 7449862223)) (node (lf 3293453) (lf 7969786163542802956324) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 954848890023739420) (lf 1269787) (lf 1269787)) (node (lf 12148056213) (lf 1026940568519524424) (lf 12148056213) (lf 12148056213)) (node (lf 6510288969) (lf 8191102043237306908684) (lf 6510288969) (lf 6510288969)) (node (lf 3309935) (lf 855777394668585002) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335435) (lf 918834388870463542) (lf 8781560015069509140550) (lf 1335435)) (node (lf 15101075617) (lf 8043618184630142189620) (lf 15101075617) (lf 15101075617)) (node (lf 864796144299327662) (lf 5534653800828964536328) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 125909249589412) (lf 999880488116797460) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 112711552966797) (lf 1035940073541779532) (lf 112711552966797) (lf 112711552966797)) (node (lf 828759099600830600) (lf 918834384642572342) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 113263053914246) (lf 6493992579054663139336) (lf 113263053914246) (lf 113263053914246)) (node (lf 811091) (lf 8191210137324945391642) (lf 811091) (lf 811091))) (node (node (lf 46732801122309) (lf 8412490002516081475612) (lf 46732801122309) (lf 46732801122309)) (node (lf 35737416605713) (lf 9150666026733141884986) (lf 35737416605713) (lf 35737416605713)) (node (lf 16174915729) (lf 1071931485487693832) (lf 16174915729) (lf 16174915729)) (node (lf 3195163) (lf 7305676356389798494246) (lf 3195163) (lf 3195163))) (node (node (lf 6862900449933387776138) (lf 1035913683316555804) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 135802505322647) (lf 1117019159478976584) (lf 135802505322647) (lf 135802505322647)) (node (lf 50033349713947) (lf 909828289194442764) (lf 50033349713947) (lf 50033349713947)) (node (lf 85771235688476) (lf 8191210149419573297200) (lf 85771235688476) (lf 85771235688476)))) (node (node (node (lf 9463472261) (lf 918836587893719098) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 1035926877187407924) (lf 1351717) (lf 1351717)) (node (lf 12953526433) (lf 5534689829625983565832) (lf 12953526433) (lf 12953526433)) (node (lf 1108016365720846534) (lf 909828289865531414) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1302673) (lf 1008926172358901850) (lf 1302673) (lf 1302673)) (node (lf 90068884532267569981440010) (lf 8855392018564662329398) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829174317131) (lf 6494019600652427411464) (lf 58829174317131) (lf 58829174317131)) (node (lf 8121024600) (lf 828753601639006240) (lf 8121024600) (lf 8121024600))) (node (node (lf 1237015) (lf 819740898920677404) (lf 1237015) (lf 1237015)) (node (lf 132504104607889) (lf 8855392024062220468288) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698569923) (lf 8781316788803793485836) (lf 14698569923) (lf 14698569923)) (node (lf 3309863) (lf 855775195645329446) (lf 3309863) (lf 3309863))) (node (node (lf 10805813403) (lf 9150404810258172526636) (lf 10805813403) (lf 10805813403)) (node (lf 16711622839) (lf 1117004865827848268) (lf 16711622839) (lf 16711622839)) (node (lf 6510338139) (lf 972854492306014220) (lf 6510338139) (lf 6510338139)) (node (lf 1116978478823964700) (lf 1071961177267748926) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 1122439) (lf 105562176553024) (lf 1122439) (lf 1122439)) (node (lf 15369412773) (lf 8412697181293080428596) (lf 15369412773) (lf 15369412773)) (node (lf 15235375299) (lf 7010438362724686807048) (lf 15235375299) (lf 15235375299)) (node (lf 13282196226605860028488) (lf 6272613645666841002010) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 3288473613) (lf 1035951068658057312) (lf 3288473613) (lf 3288473613)) (node (lf 26391299260428) (lf 9150666024534118629430) (lf 26391299260428) (lf 26391299260428)) (node (lf 1679437) (lf 882806691161735176) (lf 1679437) (lf 1679437)) (node (lf 3195139) (lf 855771897110446112) (lf 3195139) (lf 3195139))) (node (node (lf 10805747849) (lf 8412580074508629049372) (lf 10805747849) (lf 10805747849)) (node (lf 12282388627) (lf 8855473088855513284672) (lf 12282388627) (lf 12282388627)) (node (lf 972894631594852500) (lf 828750301761896460) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3162439) (lf 7010555475006696325162) (lf 3162439) (lf 3162439))) (node (node (lf 6375858207) (lf 7822338316140471222316) (lf 6375858207) (lf 6375858207)) (node (lf 12550824091) (lf 1117009263874359380) (lf 12550824091) (lf 12550824091)) (node (lf 6510329944) (lf 6272613642368306118676) (lf 6510329944) (lf 6510329944)) (node (lf 1116987273641295883) (lf 1071975470918910040) (lf 1116987273641295883) (lf 1116987273641295883))))) (node (node (node (node (lf 286739) (lf 1080962875944468532) (lf 8781650082664010203198) (lf 286739)) (node (lf 87046201075363972919820304) (lf 8855464070661142249516) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362592303) (lf 1117015860944126048) (lf 4362592303) (lf 4362592303)) (node (lf 1035953273856082082) (lf 909828289731313684) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1663115) (lf 125351037042699) (lf 1663115) (lf 1663115)) (node (lf 127005875364007) (lf 8264979114614571089974) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026932878448541828) (lf 6272613635771236352008) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1080995317645164718) (lf 7010555466210603302938) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10403111059) (lf 1117019160754192486) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 9150539925943575281722) (lf 7449600047) (lf 7449600047)) (node (lf 1958095) (lf 7453376393276635529224) (lf 1958095) (lf 1958095)) (node (lf 3260687) (lf 972878685588357156) (lf 3260687) (lf 3260687))) (node (node (lf 85231410240267290920763402) (lf 981870487788011548) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638307581975) (lf 1117012562409111624) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 7010528436916257636364) (lf 66526963769429) (lf 66526963769429)) (node (lf 3219847) (lf 7453376411968333201450) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597603) (lf 1008906381418037302) (lf 999907975907491910) (lf 1597603)) (node (lf 2885984291) (lf 7822284277342989189172) (lf 2885984291) (lf 2885984291)) (node (lf 860289795624386718) (lf 6124949611188743929864) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 61029942616135) (lf 7010456384819777716246) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7527046286980976582794) (lf 1117004867103031372) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101166882275464) (lf 1026920777310076982) (lf 101166882275464) (lf 101166882275464)) (node (lf 1035941177349128326) (lf 738665112659066888) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023651) (lf 8191246166121964421146) (lf 2023651) (lf 2023651))) (node (node (lf 12147925139) (lf 7084360458003596869660) (lf 12147925139) (lf 12147925139)) (node (lf 11215908654132681342992) (lf 1008911876090298432) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 131955221430416) (lf 6051198665889813790732) (lf 131955221430416) (lf 131955221430416)) (node (lf 3326235) (lf 8781442903887011250214) (lf 3326235) (lf 3326235))) (node (node (lf 8043618172539877081226) (lf 9150666010240467468316) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9076653869361651925142) (lf 8412670172889455689804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 423388398255423514) (lf 7231979437793722482700) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 981870490002604060) (lf 7969885249331675054128) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 10000375941) (lf 1026922976333217803) (lf 10000375941) (lf 10000375941)) (node (lf 55528894275589) (lf 7822338320538517733428) (lf 55528894275589) (lf 55528894275589)) (node (lf 1597507) (lf 7231790284410349322248) (lf 1597507) (lf 1597507)) (node (lf 1108016365720617126) (lf 7305766419586253045782) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1433739) (lf 1026940571136852058) (lf 1433739) (lf 1433739)) (node (lf 783720904639398026) (lf 8855419040162426601526) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 99739700883462732043010058) (lf 7453250292487068925960) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905775325369) (lf 7305676353091263610912) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12282224791) (lf 8412535038512355262492) (lf 12282224791) (lf 12282224791)) (node (lf 3959857203) (lf 8486484164185122619456) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369429) (lf 675616916899020812) (lf 48933972369429) (lf 48933972369429)) (node (lf 3244331) (lf 7453376409769309945894) (lf 3244331) (lf 3244331))) (node (node (lf 10537312397) (lf 864785691287486508) (lf 10537312397) (lf 10537312397)) (node (lf 1581241) (lf 8412724220483030745172) (lf 1581241) (lf 1581241)) (node (lf 778319) (lf 5682272796012252938260) (lf 778319) (lf 778319)) (node (lf 837764098019508268) (lf 107764488405060) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 1122313) (lf 981890281211904064) (lf 1122313) (lf 1122313)) (node (lf 8412526040113556504708) (lf 8412724202890844700724) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 7969669054559328321544) (lf 46734412161093) (lf 46734412161093)) (node (lf 60480320979018) (lf 7305631313796454940698) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 9731940489) (lf 1117015860944044043) (lf 9731940489) (lf 9731940489)) (node (lf 11611234469) (lf 8265006138411358617658) (lf 11611234469) (lf 11611234469)) (node (lf 42336164282380) (lf 999900281473581064) (lf 42336164282380) (lf 42336164282380)) (node (lf 3293443) (lf 891800694129475616) (lf 3293443) (lf 3293443))) (node (node (lf 14563844233) (lf 1026906483658915868) (lf 14563844233) (lf 14563844233)) (node (lf 1482805) (lf 9150666030031676768320) (lf 1482805) (lf 1482805)) (node (lf 6376071191) (lf 7453205258689818394636) (lf 6376071191) (lf 6376071191)) (node (lf 3342663) (lf 855785095679164458) (lf 3342663) (lf 3342663))) (node (node (lf 14966595743) (lf 918828889097732140) (lf 14966595743) (lf 14966595743)) (node (lf 1581243) (lf 8855446081551400173658) (lf 1581243) (lf 1581243)) (node (lf 15101321433) (lf 7305631310497920057364) (lf 15101321433) (lf 15101321433)) (node (lf 837768496066019380) (lf 7305793463174249873470) (lf 837768496066019380) (lf 837768496066019380))))) (node (node (node (node (lf 1138821) (lf 837769590141796363) (lf 891820485338775620) (lf 1138821)) (node (lf 12953329823) (lf 1116987273641803820) (lf 12953329823) (lf 12953329823)) (node (lf 106115691405495) (lf 9150621013826612281444) (lf 106115691405495) (lf 106115691405495)) (node (lf 57731139018789) (lf 8191210134026410508308) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 42333143932933) (lf 126453166161992) (lf 42333143932933) (lf 42333143932933)) (node (lf 11208532105) (lf 864791188845625398) (lf 11208532105) (lf 11208532105)) (node (lf 1630279) (lf 7231844327605877866504) (lf 1630279) (lf 1630279)) (node (lf 1974385) (lf 891813891624452122) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 1117024657037197323) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 8486511182484352008250) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 8781541966586139164680) (lf 14966972615) (lf 14966972615)) (node (lf 3195157) (lf 7231979450987862016036) (lf 3195157) (lf 3195157))) (node (node (lf 87421711769747) (lf 8486511165991677591580) (lf 87421711769747) (lf 87421711769747)) (node (lf 101717107957911) (lf 1080987063388209224) (lf 101717107957911) (lf 101717107957911)) (node (lf 136904298930389) (lf 8781415867995595816972) (lf 136904298930389) (lf 136904298930389)) (node (lf 774704900767711243) (lf 8191327239711350259754) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1409359877) (lf 100064887128118) (lf 1071967769371410506) (lf 1409359877)) (node (lf 12013838499) (lf 8486367063997741006900) (lf 12013838499) (lf 12013838499)) (node (lf 4362584096) (lf 7010393326728413020168) (lf 4362584096) (lf 4362584096)) (node (lf 495453140528414790) (lf 7305631311597431685142) (lf 495453140528414790) (lf 495453140528414790))) (node (node (lf 647185) (lf 1008922874092453972) (lf 647185) (lf 647185)) (node (lf 58827026571307) (lf 1116992771199664182) (lf 58827026571307) (lf 58827026571307)) (node (lf 57730333745223) (lf 7010510420318724866056) (lf 57730333745223) (lf 57730333745223)) (node (lf 1859763) (lf 8191327230915257237530) (lf 1859763) (lf 1859763))) (node (node (lf 10537312389) (lf 8043591149838238384156) (lf 10537312389) (lf 10537312389)) (node (lf 12953460911) (lf 1080969471201968192) (lf 12953460911) (lf 12953460911)) (node (lf 1728595) (lf 828743704692031500) (lf 1728595) (lf 1728595)) (node (lf 3277089) (lf 909828290939273254) (lf 3277089) (lf 3277089))) (node (node (lf 15944730714125) (lf 8412526040109193527340) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416639157) (lf 9150566957436944203852) (lf 12416639157) (lf 12416639157)) (node (lf 120410684874907) (lf 855760901994168332) (lf 120410684874907) (lf 120410684874907)) (node (lf 1035913683047514123) (lf 972874283515314224) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 13221666949) (lf 1035930178205564986) (lf 13221666949) (lf 13221666949)) (node (lf 12148056227) (lf 918833287144243252) (lf 12148056227) (lf 12148056227)) (node (lf 13356277955) (lf 666607518621007880) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498697) (lf 882787997316579350) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1695879) (lf 1080983766665396314) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 9150593966940080570422) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 828759097586614280) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905708208312) (lf 855785095008075808) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10134659209) (lf 837755297430192156) (lf 10134659209) (lf 10134659209)) (node (lf 3691405347) (lf 8412724209487914467392) (lf 3691405347) (lf 3691405347)) (node (lf 48384216547348) (lf 828747003226963980) (lf 48384216547348) (lf 48384216547348)) (node (lf 3211569) (lf 8781541983078813581350) (lf 3211569) (lf 3211569))) (node (node (lf 2214846487) (lf 918828887084433452) (lf 2214846487) (lf 2214846487)) (node (lf 1531963) (lf 9150593983432754987092) (lf 1531963) (lf 1531963)) (node (lf 123160269373646) (lf 6272586620770541846548) (lf 123160269373646) (lf 123160269373646)) (node (lf 981879286095626284) (lf 999907981276201030) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 1188989884648439812) (lf 105560230330379) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 10847144907794593103878) (lf 9150593965840568942644) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 46734412128261) (lf 5903651732698609958920) (lf 46734412128261) (lf 46734412128261)) (node (lf 1957999) (lf 828752501724708890) (lf 1957999) (lf 1957999))) (node (node (lf 1187977) (lf 1035953267949748324) (lf 1187977) (lf 1187977)) (node (lf 11611185293) (lf 954865381221662778) (lf 11611185293) (lf 11611185293)) (node (lf 13758931085) (lf 7305766411889671651336) (lf 13758931085) (lf 13758931085)) (node (lf 3227913) (lf 7305658340891777351716) (lf 3227913) (lf 3227913))) (node (node (lf 14564139169) (lf 1116978477548503068) (lf 14564139169) (lf 14564139169)) (node (lf 29140413874196) (lf 981901273039798344) (lf 29140413874196) (lf 29140413874196)) (node (lf 6375923735) (lf 7010501415318493364236) (lf 6375923735) (lf 6375923735)) (node (lf 3260747) (lf 999900283755282474) (lf 3260747) (lf 3260747))) (node (node (lf 12819095703) (lf 8486457131592242069548) (lf 12819095703) (lf 12819095703)) (node (lf 1581237) (lf 9150612001129799385178) (lf 1581237) (lf 1581237)) (node (lf 123709958062240) (lf 7231862348601457147924) (lf 123709958062240) (lf 123709958062240)) (node (lf 98965375221812) (lf 882809987549134910) (lf 98965375221812) (lf 98965375221812))))) (node (node (node (node (lf 1204359) (lf 100060390408199) (lf 999906876395864132) (lf 1204359)) (node (lf 12953329821) (lf 8264961099116549947444) (lf 12953329821) (lf 12953329821)) (node (lf 106115691372703) (lf 1117019159479009382) (lf 106115691372703) (lf 106115691372703)) (node (lf 57181383196708) (lf 7969885233938512265236) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 81000834017446539126980612) (lf 136348502523976) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589989) (lf 8412580088802280210486) (lf 12416589989) (lf 12416589989)) (node (lf 6912794691) (lf 8191075019440519381000) (lf 6912794691) (lf 6912794691)) (node (lf 7584202800) (lf 1071957876719599642) (lf 7584202800) (lf 7584202800))) (node (node (lf 46731190509587) (lf 774704902646890524) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819226791) (lf 9150611983537613340730) (lf 12819226791) (lf 12819226791)) (node (lf 16174932173) (lf 8191327221019652587528) (lf 16174932173) (lf 16174932173)) (node (lf 3227927) (lf 7969885242734605287460) (lf 3227927) (lf 3227927))) (node (node (lf 102815008776339) (lf 8486529180390187106332) (lf 102815008776339) (lf 102815008776339)) (node (lf 135802102669463) (lf 1080989262411497544) (lf 135802102669463) (lf 135802102669463)) (node (lf 136354476007636) (lf 7969786150348663422988) (lf 136354476007636) (lf 136354476007636)) (node (lf 819740903416971292) (lf 972878686393663536) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 2483134469) (lf 1116992772475125814) (lf 2483134469) (lf 2483134469)) (node (lf 15235080355) (lf 954862082686779444) (lf 15235080355) (lf 15235080355)) (node (lf 12953575585) (lf 7969624018563054534664) (lf 12953575585) (lf 12953575585)) (node (lf 135805726941383) (lf 828753600967917590) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647215) (lf 116557561544788) (lf 647215) (lf 647215)) (node (lf 58827831894059) (lf 8043735279319965663286) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933166948361) (lf 7969741112153366380552) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712130743) (lf 7010501426313609642016) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295670933) (lf 810733701947621404) (lf 14295670933) (lf 14295670933)) (node (lf 16174686381) (lf 8265096213702441074752) (lf 16174686381) (lf 16174686381)) (node (lf 680003) (lf 7453151215494289850380) (lf 680003) (lf 680003)) (node (lf 3162407) (lf 1071957877524906022) (lf 3162407) (lf 3162407))) (node (node (lf 15944663597068) (lf 7822239236948668891180) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953526455) (lf 1026932872340865100) (lf 12953526455) (lf 12953526455)) (node (lf 120410617757850) (lf 8191246158425383026700) (lf 120410617757850) (lf 120410617757850)) (node (lf 1080949681536499740) (lf 909831590682116158) (lf 1080949681536499740) (lf 1080949681536499740)))) (node (node (node (lf 73735) (lf 1080966174479351866) (lf 73735) (lf 73735)) (node (lf 12148121765) (lf 8486457135990288580660) (lf 12148121765) (lf 12148121765)) (node (lf 13624729795) (lf 6124994647185017716744) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642341) (lf 8191327228716233981974) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7600842271574581133446) (lf 1026943867054456839) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055082509) (lf 9150611981338590085174) (lf 26941055082509) (lf 26941055082509)) (node (lf 927853687049044106) (lf 7969786148149640167432) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 901182) (lf 101165808025632) (lf 901182) (lf 901182))) (node (node (lf 14563942551) (lf 864776895194464284) (lf 14563942551) (lf 14563942551)) (node (lf 12148170915) (lf 8486529200181396406336) (lf 12148170915) (lf 12148170915)) (node (lf 117112149942421) (lf 7453178237092054122508) (lf 117112149942421) (lf 117112149942421)) (node (lf 3309887) (lf 972868785957175334) (lf 3309887) (lf 3309887))) (node (node (lf 4228112411) (lf 1026915279751938092) (lf 4228112411) (lf 4228112411)) (node (lf 34088820228122) (lf 1035944469642133588) (lf 34088820228122) (lf 34088820228122)) (node (lf 123160269275294) (lf 7305604288900155785236) (lf 123160269275294) (lf 123160269275294)) (node (lf 1035922481624170540) (lf 111063023288394) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 1138699) (lf 116553870278663) (lf 1138699) (lf 1138699)) (node (lf 11745419427) (lf 9150611980239078457396) (lf 11745419427) (lf 11745419427)) (node (lf 125907840311491) (lf 7010456377123196321800) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584211047) (lf 7305658335394219212826) (lf 7584211047) (lf 7584211047))) (node (node (lf 1204243) (lf 1117018060974129252) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 1035930175722291258) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 855758702970912776) (lf 6375989323) (lf 6375989323)) (node (lf 3178765) (lf 7969759141945038684196) (lf 3178765) (lf 3178765))) (node (node (lf 972878685320429716) (lf 9150503880653881835548) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12148170901) (lf 116555346772040) (lf 12148170901) (lf 12148170901)) (node (lf 1777753) (lf 7969732107153134878732) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 7305766430581369323562) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 8486484153190006341676) (lf 1318945) (lf 1318945)) (node (lf 1482909) (lf 8486529217773582450784) (lf 1482909) (lf 1482909)) (node (lf 7181492323) (lf 828755799856988180) (lf 7181492323) (lf 7181492323)) (node (lf 1008905281637974068) (lf 891817186803892286) (lf 1008905281637974068) (lf 1008905281637974068)))))))
set_option maxRecDepth 524288 in
private def p36925 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa46035829085ab023416a42cd811a0b32167c08d059d0b4604682d0a0b7023482d42d3811a0b4a0a9c06902a502ae04480aa8153022405440af811202ba826c08b209906a604581a8834f022c0d341ad811606b2255c06d095512b603684aca2571af4368507b88be41ea823c06b208d449619191048e971d2c1624071a25601c287ac083020606cc0c74df181d643d26b7cd6f036a06cc69f4d6f9ade06dc6f84757860203b4219832e8e5702140ef83d90e56063a3a6c7570e9942e60ef8063071e4492257c06d095d1cae39582c68ea317c40f785de8e571d44395475f81f614ba3a3c77f0ebd1cb639687469c8f3cdc1c78e468ef71d843bd47258f1a1c92842d0b9057a421288bc013222e1d1a8bfc101029145f604581f512a945ee0168019092145e60848030a2ef053408c505d811a4172387c31d0d29169e2d386ac84ef018c13b40c18e1e0302899c063226545d607e850b01bd45ce29e905e92ab03f48614943928610344aa51718672037a8b7c433041545b61c78b6aa2d71d9c37951698a1e1a428b3c05f00e145963798078a28711548a1516381fa037a8b0c3430d21439687280c0a2bf0c1485c515d81fa45628adc7690ee71e3c3b95159811a0c4406f44e1811e1382272c08f09c9455e035831301bd4556219895ea2a714342f051518a1a17bc2ee514f871e433a8a6c035013d452e37b874ea2930e94157514781d613f489f514581d6140c319913e8e271c4c06051438cd613528a0c407041544fe25d86eb80be1baa1c6c38d0d591c2638480c0a17b42f413b50e9871e43a289dc05f227544f637b875880f3017c03c513b807201c289cc0e905fe433a89bc05f21b901d602f8074a26b10cc19950e98616433e02f90e90efe1d1c13a800f000a433a874c05f0df61c8c87450e5a1ca09ea899c10503ba02141ec838f031e449438f8728a1ab004c06090d50dcd1d4e3bf8752a26307dc1d6512f81ba14ca3b2c78b0ec91dbe3b0876e8e5b1dfc396470b8e160302896c03700be03a40d980730e2e04a2895d0fb041544a602f80e3013601cc893c6f70e054496082814885870f6416151238a7a44862e285aaa23f0c54215511d810a0b0a88dc4090869446602f80e903ae082c0a4871f0e691d463c28750a1e7022407982f321e5445e3bf86ee8e231c440605083869e0dd23a5c74b21060cba88ac28522270f0c1d65111881a10d2887c5c90dc101d6260803b00e9443632a86c8a2170d5420983dc8e2f1c5c3c786f4a2130d3c1ee51078b9a280a882c50f01bd440e19282ae8e7f03bc39f5101869e0dca87fc78d0e9543f6118863504f91d0e3c58742a1f71cd437bc78b0ded43e60d9820aa1eb018c87a4b6781b610ba5b2cb650cfe2d9a87bc74d0eae0cc287ac03700e11c063c78700a16b42d419850f380a202a2875c78f0e9943968728742a1c3018c875476b83aa06d4060809d0e121e3437f473f8112011c05446f1925224f4126899e8dcb1cfc3a386e50de21bcc3b690e08e1b1c3406046eb81821c2438686e50dd61bcc3b590e1a1c201d2878c0c109461c34877c78b0ed543b63a3877f0ed943ae1188276a1d301c40018148a1cf1c043abc78f0ead438e047850901bd2dae87180c08e3f1e2c38f4b6796d61a045b350e58f161c32871c70f20fe05223aec6f10eb9438600384a28e371e3438d50df80c200e407490dd80e242ce06090b30de5436e3c2872aa10b421419750cba1961cfa86cc1dd0291435e3c6873e8e4f1e3c39347678f1a1d9a86ac78f0e15434e39587850eed4346398820c8357022c0d547218e421e143a250cf829201c4866c71b21971e3437950c98e66431e3c78716a18b0f0c1d850bb811a42ea861c50d01bd41e60479078a1831bc43a350bf8bfa19ba85ec74701821bc438850bb86360b420d7c08b035d42e61188274835f043c0d750b7865e42d6060875521671e3438450b1818e42be064842e8853022c0d7442788520364213423f8a1e1a5211ec23d047e1aea856c07d030542ae1928434a153162436550a781f608a2852c5390aad428e24e8578a1431afc1e086d4a13f0f1c36b509d846e00c284dc53d0b550d1e103843686770d1c19d80dea133090c18e82cea12f0c6c166459786320b3a29ac5970da114ae29580cb0a6942562068390a127160c848c5390aa9423e00c802d09194236046823506360b3a845c23505de0b32832c45f20c94226047851108be1392843c331210b1cfc841c78d0ea9420628b81f90bb1129e03684a6a0ff1e14390507d81a2035c0184237846e08e435d507b80da144425350798a26139283bc51b01bd41d60f785d8a0e71af436b4381805a116c22e814507021aea838c5c70bd541be06280d3045141b62f9906b8a1a14ca834c44901f20d22833c3170d254196047851109b94186133862a8bb7023c22c90608953142c03684570951175e2ed80db0bad418e0f785f30a1a1772830c4f30a121372136c50b094d0976136825d0061417e26585a8a0bb0c74168505b84760b3282cc4cb0ce5415e35c86b103e207cc1d75055899616b2829c643208d41461e3904f8b3a1b52826c1170351412e2a185450061412619486a0a01f0d5420383da9e8b403c7fe86351e89411e11d8319052141162e2853d0b51410e2c4858b165d41062c4858b155940fe5ae85871671) (ReplayFast.packedGroup 6 0x4a0e33f8bac9c1317f430e4e07865210d26fece071c1219ac6fe528185b2447293fc5a5099d49f63218290a4f7436c382809ca4f30774082818ea4ef0c5421251c581c600d48df85f30a5a06c48e251938086464a93ac08d0636037a38bc4bf0aa61c5c03952738202041469547178e2e04aa938c6e70de949be16d8231223949b602c8030a4d708bc16e911ca4d3182c933c6c10d751d3617e832f0e9a4472932c5050c5e128a873d0e70661498e0f8810f02a512562888494a4c307cc1f5831b0849425e1f59096a4bf0264278525d81e602b292dc2bd0cf63e2292cc59d0db1495e29c85810aad49562fd86aca4a717ec30d52518b3a17da927c3d10db148ae35f86d291eb04240d348e98cf61b7a1e6c3cd0afe23d43ee88e8a42b11a42aa490d8d6a188a47ad22b0b3a243245dc4690ab522562a08562901303d429847dd8b92179a24ac45f095d0f3624a83cd023622543ee86b10ac622ec29c85830aad1f7691586d11219125624a92150fb9125644a8469092a202484988ba9013120c47a924f101248ac48683cb0db1493e0408085249b093417248a98d52187224ac8a908d2021c04084ee8917122c00e8494a497198435048d181ea02b242ac45909191ede36886af0c490f3644a88d1117614e42c185550aae11a423988f524562434040808510aa48543db87dd024a0b944048247079a0e2435b8628a45748ac90b88bb0d9615fc468c8d10ac949262e385e8a48f15042b252458d5218622d7c5cd0b5d490e2a0856887bf10241ef52418cee1b7291fc267071148f61a186a4a477163c36552398b861b7291bc34d081a0e4a91ac6b50c4a188c02c845b091948ce1ae8388a463120c314522b8236020c04081bf0f6e21569158854a45f16142ab522d8cf619ca915c083010a0f841a783ff101148a62348562a44f182401848d18106021c29b854111a1489630486070061488e2a085b8a42b020c04283f307fa4852910c3cf089923462d688d0a43f15fc365521d8272159290dc32905c5486609281bea42f1614365485587ea215290ac8551012484e1a783e0a42308d4167520f810e0214903520d81060204905c20703794826286852901bd481e2fe8674a40b14ec2d6520380c61db487790c124031c340058276a3ff021c28087089ca3014c0554e339c6607747284e339c6638bc0f28ea69c67078c0ef81e71c6546fe07d91be9ca307840ef8e50a3fb1c043b451fb88aa12ec8b551f983de03ec86151f78e361bfa8fac1b9013510561808433082947ce01d80eb098201ca8f8c30108661c443a38414a3df00ec25a916b894645ac03951ed808e02aa8f5c6a323d3143c34751e783e2043c0d351e58196032434851e3813646d410651e18d7608dc018860704dd01c621981d900e1477e1e18152a3bb078c1c78148a3b704240f481c3034d06ae0d381ab022e16e287bc2d9045e43da8ecc5a10bb118fe28685de8c7318e431f86baa3af118c23086baa3ab0e3c85c872104e9474e1c7810122be1c840a44e479c8e3efa8e8d14d0919473e2e2820ca39b1abc36951cb80e64726893809ca38f0fd421551c589ce02728d1c0e32345470e06e852ca38316840ca51bf8be608a220dc41b01bd46f618a81fb12a946ee0fd9076a373041c0a9512583ee01a489251b7841a02748dac7010e6546ce28b84aea3630bfc31886990d0941de1919076a35f145c25651ad8e321c0a8d5d0fb041946a622b91a78a2e129a8d2c50b2335468e01a9166a34341fc376519f8a1614b28cec34f07b5466e22b84a6a333115c2465197805e123a8cac35507b9421e17f86310d32421c13b50d18e1243428c9c5530255464611b826ea31f0c8c8c6c51901bd43de17e90f70589462e02880f105ee46260e680a8a30f1c6c86c51858136460e38191818dee459a8bfc0f509ee02b28bac4570921452e8a591668e97021416c822f0e95453622e845b0d7543368b390cd21b1451e191842ca28b0d341b9425184a21cec3a7514381f614b21d9c53b08de15521d5c3ab0d660eca89cc27b21db43b4251508580c642123a5c2fd0e9542f603190bca1cb018c872476b81ca1daa1c0c057070144d60439146a25b0bfc8a246e580ca1b9286fc1d721bd1cae183872a858702141615129860244d287ec087228540fe03290fc8f1f040c896478d810244a23c5d043207d1e260eb917e8f0f01b48ba478583ae44e23c1c081229901de02f807680e7017c039418f8106063a13ac06304e9027e040809e8147020405142c5810a0b120c8c08303210656041819489470194251409b8102026a268c08709a1064e041819284f3018c13c427d80c609f213dc06304f505260308148899f021c26744d3810e134a04ec0810139028604080a0858f021416344d5810e1352374c78b0dd11e063c587808e771e2c39d47198f161c62384c78d0e111dc63c687708ec31d843c4477f8ec21e0a3bec77f0f0d1cf63bf873c8ec71e143be47378f0a1cda373c78f0dcd1ce63c787628ddf1e3c39c40138dde004a376c6ed00251ba637480128dcf1b9c009407181d2017c038515f80c6457a86cc10500c2436287ac1d521e9426604690988b2f02342cb5097811a425a845c08d211509b6036826ca0db03ec83644dd811e1372058c089016102b604480aca0a701ac82944df811e137a271c08f09c5)) (q (ReplayFast.packedGroup 6 0x4c5e01a9183013946b60dc91ac9cdf4c5c73781b71ad94c5e0dc81b31ab94c563558578a62716d42ee53118a821762987c22d25e94c3681e859ea2b7456c267530b88aa133a47fc53b0aa9204606a80d3087a10b23f2c7e51022093447f4c4998ee312c61281b5189131de9858c2b036e31da985c1b9036630a2984c24d0c3d46b604e91ad02554c1e1e2922aa2d70044002916aa60b07fc2f443c18d7e0f0436951ef88a247ba981c06d00d2019c68f8c710ae2344a97fc6910c9d40f61ea92ff1ec640f2980c67f0db940f6034806d1fc63f5c2b88e489ec7035c06985de9ea740f47b08f530c5e3d8a81ed03d205e18c4818503d8c6618d481e52ff87aa034c06b85df25fe15fc36986bd260212742f388e6a60315fc2f38888a5ff01b47eb52fd881a1b8297dc32505554be6302864ca5ef14e4851441583b2105297ac2ff21791b963728276a5e70b541f982cea5e308b4977c30d04ed4bb600e8023005200bc8258566a5d741f425752e98a3212ba973c66b10b54b9606580c90d294b8e08181b7032116ce2d98428a5c31344342877d0ef14b7e1fa80a8a5bb16940ca52db88ce1aea832c5b520c909f6182827ca5b308ec16752d78226054a96ac1c911e94b4628a846709bd399e0c58e66a59f062c2d552c58d7e427a960c473256b17f430c51db8a8217cc2fa85bb23b6491a959c1ed24e94a9674686a70cdd154635385510c3949163028622a343195c827c5fb0c312156312862300b221527f0d24506e93a362e385a89cef103421b4d498b32491a426c05301611f8665a8f33096a3cd2336cf251e6e19ac79f45a387f202521c6c0950112023419e825f05f1048e2cd86d4812b025409183cf10324a9c42f80d1019e023c046808b10b61a4433d8e4d1ef63f8474f86df0dba19b41c685c30b4614dc2e0884a8247033c1a183cf012a048c43280cd108a10bc22687bd044e21323dec5930d950d667bc8dad05b63e82091c095079e047c09186d285731a0442d412381a2033c35e82b90bae215c264885b0d2a1a047f5411f8b3a493a04ac3cf02460d6404a811f0b3a1b543f080d1019e033435e87df0d2a10bc34084131f8d047e1e783fb019e0334046811f0f7a0af421784131edd047e1e780d1019a022c08f85a1031617842e68e9c823f0f3c73b8d49057a023c045811f11a939de952808f0116047a6a4c0cf019a02342178f6e812b0d641fd8123012a0f3c06880cf019a02343f487c71a92148c48c842f0d224b1448a4d49915e02646a48e2b857a24526a4c089011a36321acc09506b21fa4091882fa59a24523e6c5ff0d591e7e16f8d8c8f23023c04585bc8cfb1af4369435982460f3c06880cf019a0d642ec842f0992104c7e144c98b9a172446543dd88aa43521adc3cf0da50d661e786d305730344066808f01161ac42ef85c082470f3c047808b024620bc15c882b1b9e20a41ac85c30b790d66044808b0b0214e42f481ff0aae046c0e8879f03664aca15cd2c10316448c4174123812a20fc1e7812307f61e7c0c58e770f99048e1e7808f011620ac08fc5bf0d62413a04ac3cf254e023c04592b521520fec1ee879f105e3a344148095105616f42df85c30a6e1ac435a85850af21b7436384970c5e19dc3238834812b20a43c8808900fe0234045818b0a7648142d58095104e02642648d551a9206fc0de82b90246047c8d08788812b13fc0c58791011201fc046808b0a4620ec41b82bd099a355471583e1012602540f286a906b60d6433886e70cfa1c2a746cdcf1056062c73bc08d01163a1c15e88369bb7089c0bf43dda56a4a9c1e783fb259e4b441aa80890116376c0c583e11aae38b416d82dd07ba3a3473b838f052639ea6edd2b521524b3c1fd92d11b9e232c1138dcf079e16646ed92d38b16221a968c3f70f360d5488083751cca1b2c123811b0f6615fc2b286b50c494b3e95a92c9259b0d54965c413253d4b2645f86cb0b22226a963d2170f594b16209925aa58711d42aa52c187f61e7a95fc18b22454af62e186e0a57719dc36f52b988261b7a95bc2670c4937666f48dd9036a34da95ac6cb0b161f4a6a9cdd51ad20f646a952b184c60be2781c34d06e9399612691009aa702240458d531ad1379e16e82d91b3535de6bb82db1e05375e2fe861a9bab02346eb8dd5036a06dc6f34dd59bae02240468d330366358a6e7c08f011615042df4d539aa60e3c6e78e29037235226a9c089011639946ea81b91aa5399e15e83e09baf0224046808b1aaa399c0dc8dd6a54b104c41551fb89fa47ea6f5c355256135a6044808b1ab335649528deb036e35a26accd591cd54ace044808b1cd2355c0dc8dd8a563062c1ee52af806a01cc8938782a55b170c955c4090dc14aa62038436a54f009406681529db70c9434f4ddb8112022c74d8da9036a3b6a6accddb03723562952c1b3036a34e26b8c1b71ae14a8e02980aca5431a0436f529f857a0f6a94ec24104861aea94dc8d1080202aa94cc5f10bbd3b8607e85309d433b840da8ea0a52f021c27f8708a52b0c2c0f3870ca527039c0768c2aa52303cc17680aca51f07cc1f581a681f303e4946c1ed01bd4a2e07c81ef01bd49de28c84ac85d30c44174823505993e967768ffb1f5e3e940f692769f4b112c2218fa4a51336b401e8e10a50f198c32f8ba4a50b196432e8655173d) (q (ReplayFast.packedGroup 6 0x3ebc2618fb09897241c1248c4b19be34842e1856f00da314c70f4d219a42035c062852d00d601a402e8eb90976193c7db8f5f1cc213cc27b80eb05fe079481a8e251b8d3ae669080d7018a14b4036806b00d201747d78e591ea21f2c07581e505fe13cc27b90231b7a389694b80351a471bcc8b34d218b0e162c683c3d511d9337e9908907920e0922668c4b7097a340a629c1690bed312e0368067189633446288c53096e315a668cc4b19a212ec25c8e2499a301b470f84c31c45312e124806d120e4c7c2e180d7018a01a414f81690bee14cc29686a3189612ec25c85771cc1312e036806b00d21f2c2798cd109863c7c7768e591ea240b4625902299a301b4035806920663c847aa8e5d1dde4094625c507061a4ca2483c06d00d2019c4838d110ade31aa483c06900ce15b42bb8c6e8f971f2c80a84c3202d1f2e25f93368c9f12d425d84b92039092699a8c4b0c9e4c0c12487cb19a212e425d806d120e4c7c06a80d3018a01ac0348445053e3c8c7788f5f1cc200e407481d722ce1bcc37c90d70e6e083466f83490d4640ec31a92f099bf0fcc17a92d51b8e06d475c4cdd846242f2668cc4b0c9e4c0c12487cb0972241c25d806d00d601a498f8ef11ebe39847db80e903ae1e1417f914f0716204480449078be605a47f148a7849a0de23e5c64f260609243e580d300da01ac03485f3114e3f5472c8f511dda03a40eb902b19a23ebc17f8785229e0e2c7fd843d228e1a94325902d0c621a644834cd180da111414f8f1f007201b40358f5101aa03148b386f30dea435c3778cd106921a8c816863125e1334611682d705d6094c7c88657190f0c1487048a7a6060924036931f0492130c32793030f9617cc0368eef0786229c4088ffe914f01a40368e5d03ae03a403590e91ea91f2e0369029098640ba177c1e3229d09263279303262201a403385f30306193c6259303262217cc99a80d701a60314036806b00ce008c00f801505de14bc1248c87096e12f465d8c991a06322c246848f18761f2c351864b1a2e18c445381390f6a02640da87db190632b61f981a68f97019c03685f3193201ac65d806918d6034c00f8cdd193a0f3c1318cad190607240d383e907ca33341e18cf705b60e3c3e54cad81ca019c036806918d6075c0358cbb01aa034c0da820d0e6a1ccc38f8727217249e467b83d708553276035932e990f092403680671a2a01a40338cde987f0b7c85a43859a2a12c4685424980da019c6888d0700ce031406b852f191630fc0118015091e34841c285f300ce3274072806918de075c069824905ae0fcc96a8c87036a478c01f8263195909260358067197e01b468886330be63274072808100d231bc0eb8cd119ba1a8c3258d23053e1f6c403830d0a0a32b412490bc99a301ac0338cbf00da3444072808100d231bc0eb80d500420bfc98c82db059e334298cc69700ba126c85a4c8b818a005494d42efa60601b403382ef191634666888d079a0e12cc6904c8b85de01b40338c8b1a0612f468a4c8b80ce12c425b8d0a85df193c6259303262217cc069801f002a008427b8385079e322c98c8145090609bc17783f325aa346298cc0d5004210040e483f5059a346603380d501a601ac03483c3084a4cec98e8c6f197e327461f8c8719a24ce467d4c8b9896193c981931109ce13cc27b83cf0a4617cc06a80d3018a4cc498c92d519ba0d2417580d501a601ac033805d0786109499d8c8b197e327468c8c3f195a321c9938cfaa67701b4035806900ce31ac65d8c991876320c6668cf7267306d48994c8b80d6019c02e84b71986328468e8c43195e322c67f932786164c9a66ec06d00ce337298cc0d5018a0fcc1a49318a66301ac03392faa64f021c27e9330a63b01a403384b719bf15c46394cdd99c2337425b8cdea63301b4034806719ba337c2b88c62a62301b40338d1f1a2612dc69253038c9e312c03393030bde05c467753038c9e4c0c25a84c100da17bc81753038c9e312c2f7930302e205ac76e530380da4c0c0b88fd6a60712ec9818561203d4c0e80f80e90046005424684e709ee05c498d8e9d262e36aa327cc4b0c9e4c0c988903d00ce4c640b88ce799e212cc6735311a07a01b40b8931ca607193c98184bb264d4c0e06b80d30bbe4c0a327d335207a23b403680670c9e4c4445a8591261a344480a9337898240aa988d33718964c44327806d02e23f3a99bcc4b262201b4033817119d14c4632780d701a601b47b190292622158a327d335207a23b499b88b50b22167c3275337a66a312c81e88ed1c4201b42b0848311c2198c8158f63a66a40f42c588ec9c43035c062852c9897312c033806d18a2388406b80d31c46130c70f8e278bde177a625cc4b097612e47128e270bde3d8a98bc1b5262d312e0338069188e313499b8c4b02ee15c4629533780ce315403481ff02fa17bc0338f6318a9242e31988f312154cd62c385e69a1b349c2598d0ca66718143125331807e1daa479c65d0cc623ca997c06705554cb6041876aa6571dcc3a05329810e437a993c4b91ec640e2327c0d701a601b42ef90288c97193c357864aa64b00d486e53239c1a12ec708532180da4c7e98f84c309723f6298fcfd509763f9298ec59f0ac23f3e7e784c1096a3f627e7cfc909763f3a98dc0d3003e00540e492d507e2051298cc5610b3d) (ReplayFast.packedGroup 6 0xbac0bb87cb091a123c2b286b508970a7c31242eb8896322c19281ff00da035406980c500d601a400f81771ada08a48df852320d20bac1f983c3034e10946838e3309863d5472e8f9323a63ffa6b6c401036201b42258c8b064a07fc06a80d300d601a401081c707ea0f0c16684251a0e130c7aa8e5d1f263ac48998ffe9a0f01b403580691cb236f47d28f5101c638c2645c06d191605dc29fc4f70f9511ae408824900da14fc76c8dbb1da611ac17a806d018a00540568e1d1ddd11ae03680691c6e04040358ec9006e017401180151ada02040718e231a0e1c0c04e84e7053e3b0489d822d0dea1b9c863846b02563ba42a6848c9a0f01b46b680e31a0d388e0368d6d01c601a471b806b1d9200dc0d88e6f1c463b8c718c1e321d1388e00f80d3034e0f5c036928f1d9e388c16e829f1d81388e035806d1d9208c418280e3229644726ddc24900da01a429f8e37020201ac764881101a6007c6f882ff0de643fc38d91dd1dc636ec0d88e231ada39bc94781a71d9e0f5c9374e238492204429f806d1b7606c40348e37020201ac7648df10de61c6c8ee86fb0eba0bfc07580c5002a02a416b8437065d387626084f71dd136ee03680691c6e04040358ec91be21bd4863870101d600dc095854d1b763ba42608eee9b7701b40118015091a139c27b809d1ad936e606a80d307ca10926a6c249023601a4033817a995b034c062801f002a072c65680a88a7f14fc0eb806900da076c72d88110492019c08d8d4d1b0b17bc0be4d4d80d201b4074803701ae031429684e71cba130472a916709ee1bd46a687011875341e01b91808a7f341c06b80c51c4614b42738811049203a401b806d0a7e13046ae8dc08a7f341c06b80c51c4614b42738811049203a401b806d00d614fc6c28d5da30630ea29fcd0701ae0314711852d09ce204412480e9006e01b48b386f30dea1c943808c3b1aba36e4279853e9abb01b46dd83d707d243d46ae4dbb81aa01ac0338021059a422c17582aa8a7f03a401b806d00d201748b386f30dea435c3808c3b1a9a37046dd8d910202130c1828c9921c24a5c29f90a29a0f035c0628e230a6614b4408824901d200dc03680d500d601a402e8015004213dc27a8e1d22ce1bcc37a90d7218e38c417b92df059a3f3c3e5829f0afe341c72a8f4b1f56404c7c5810105fe4a5c87092f70255341e01b806d00d601a402e84c11eaa39748128f930202341a718c0e900da0354062805d002a008464e833f0d464b7c1668e311c8239e48ff90130982409273cd019098240ca720c30d060a3e52718c06d00d601a47208f4f1e4e3bdc7ab80870612140486f4e239022092407480371c46460439a4e238bc6204412480e901a601b40358069003e08340d881b91c4636147378d4d034e0f941f48db123a63642711c1b1018a005405584f709ea387606281b1002a02a40d980e9006e034c036806b00d2017400f82f105ee0fcc0d38ead1cf23a2c7558e7f1c62114c89d810119321bd2683c453193130ee0dc8c3a9933021411886e698d700f461dc0e50139238601e81b7025520f638c8728907306e48db481191c2178c033806d00d231ac67482490236035c01180151a0e32640eb8e1d0b3216744088523091a322c6818c3b008606e4072820d0e66137c3808d0f09d20272408c06d00ce34540358cbb00d231ac41e86650786204441c483d80da019c0358cbb00d231ac1e1883d10230e3c4088cf69c3b341c033806902f9344e01e8d1181ca46b2683c06700da01a463585f30bea344c2b78d1091c3341c4704e198d6a15a2683c0d701a601b403389078bbe172468948e18492019c0368ce90236241c4708d150cc6341a483c0d7018a14b4036806700d231ac4838d1107aa167c628c483189f24342b449078ade3d8a124ce19049201b4033890719ce33a2483ce19120e01b40338c4f02e23142627c2491c32313c4834c57896631ca627cc5700ce12cc0b88c4e98af019c0b88c568f0b0e3c3c24e1ba356459a70cce190982386c75c8e1d00da388a75cc2491d713bb616f809e9c3301b41248e1b1f92241c0b88e189d7301b47e74e1b849201b47e78907049212d425d81711c35374e0348e569163008c00a848d01ae03142cc852c849322c448381710491231e034806703b6079462d424980ce231c12480690aee311c25d8dd29c3b05c44834e058812496a6fdc2bd201d374633f88cd881a1b7a463c8b1120e0924463817100da17d401180151bde23342cc848c9b8f034c00f842911b30fd40d448cd80ce01b462880691ba203a40f285e30b86034c27384f309ee148c70e8d3d010e13fc01a8c4b1bbe23340d581b1236d2336033806d18a203a40348dd100d637ec06a80c500ba0f5c1f783f307ca0d2470a8e05071e47c2463c8b1120e09242e180d7018a14b42798dc70aba16e446685cd118d233648382490b8622c406b80c50a5a13cc6e3855d0b72166c241857f0b8e233446c8e258cc61b326e3c3d50b3d22c623489070afe09240368023002a371c24684f31c4a383498d806d1fa6170c74b85bd0b4a156c4584e258492389403380690aee3192712c24900d212ec70fc5771c95371e033890700da15849918c4c9a43081c2f64c4b81d24c5a483c069120e312c25d84b91cc209242bb8c4b920e01b40348c4b19bf39642618e5c98a7)))) (q (q (ReplayFast.packedGroup 6 0x353261cc09100ce01741398c9119364a4c17f84fd08aa30a40f28c9f0bde4c32614c05d04e600f404880810202019c00f8b6b09360e3c3808c99192a027464781b1251e31da139c03d0102075c0728273187521ce0bb80d701a601ac033805d0a7e22c461e8c2b185e139c04384fd08aa075c3c98c3301da0bfc24d85770ee6310426787c38bde47623c9c45509fa22c4273806700d614fc61781771856035403680210f7e111462186970d46148c3198c450c96239c18692e110e6081c33587b518620fd416a449990221e4c21e42738e02126c05f849904e51ea62da81a88f2713cc458443d98ca2044177817704920bac06b80c500d6019c02e879311e610f464981d70f5214b427384f50f8632e466d8c3905fe03b40dc8c6b0e02126a3e1c0d7018a14b427a84e703ae019c02e8451008612cc3e180bf016e126c3808c3b18851f0e06b80c50a5a13d40338c4301ae031429684e700d6019c02e827319851ea60bb8c930bc617bc3e1845100861ea40eb806709ce13d461480b70a0620e46204c2980d6019c02e8c29196609cc6194c2983ae019c07688390aee31023e1c06719551ea606b802309bd10f6175881118ca23cc3c982ef02ee0924080806b00ce017421e87a909fa1f0c65c8c9719b633d417f81d701da45b23e1c06709663284259806719c212cc0358067198603b40eb810100ce017417f8b6b071e33fa3d4c06718510f8e1f1908a887b0bbc175881118ca092406a80d3087a1ea43e180c5002a0fcc96f47a982ee035c062806709f214b42f785990f5232ae2bb8d088f5313e421e87a9078636e23d4c11b00ce31dc0e887ab08de1ea2614cd0509663472479c0830102021406a80d300ce007c01088f3185230c41f482cd0802069a479c083010e03140338015195a4a6c27a8c848937126c38547e5871649823e1c3c308491e4e632881105de0bac12480670f7e1a8c686806b00da192c1ea8067020201ac02e833f053e0f2431587c31986342c657863508a2010c1168793222e4bc23e1c067096623cc3f28caa8f7f05dc06b80c50a6617bc2ce80d501a60314033801f088a0d2420082f507e6069c63b87c30f7e15dc3328d249927019c64b84b31941319640882ef02ee0bac25a84bb1926319429f8eea98cb324c17584bb10220bbc0bb806b1d96324c1758249006e2044177810119be12ec0bb805d1aea038c632829f1d89337e649881105de05dc175824919be339c07180eb1ac9339e45884e702ee035c0628dbb0aee339c6b08d730d2e17bc2994ce79be21bd4380803719ce027a6ddc4bb1da9358625d8df105fe1bec3ae83311aea339e16b81011be21bcc38d91dd0dea1c0425d80370042027416d81b71cea3b9c84b8ed099bf324c17584bb096a204417781771dd5324e17584bb096a092440880d701aa031402e802119be324c673852d0a66139c34b8d610a7e13d46dd86a32036408427e84550c6a0c3497082f50cd60b3c7c64dbb8a7e3eb26b0c0d7018a14b4273805d0976034c2bb8499093609cc2ef8dc899cf075c0748037004600542f185ef0b323584673848d09ce20e42bb8dc89ac314fc673c577203d337e17584bb096a09244088cdf102217bc175806b0aee3d8266fc0e9006e15fc08080d7018a01ac29684e719be339c2798d891eb2353661d91ad09fa115437f877111fe133a683c50509fa3d6a673c06b1e99337e06b80c50a5a01ac27b8f4c9927075c0748df105fe1bcc37b90d7093a126c9004c65810208b489d849924e1314e2a586ba90230924033811b00d220440be48ed837206cc6b0481191da17cc17588110aee0bac25d84b9207123b6175857705d6314c47688110972092408d806900ce4c140be48ed91da15dc81e4c5385d6204425c84bb0d992046408857105d52046124811b00d2019c0be806705d6034c40880d718a6177c68f4c538aee0baa408c0670be615dc68f473d8d621ae41da42ef80ce0bbc1758ce705de019c02e824900d632d40348c650a7e30d439e84e705d613cc67584fd08aa09cc64980d701a615c42bb8ced253233ba139c03d010204040eb8c3b01ca1c0c37f871f0dd21c2413981488e7b092408d80d7018a01a4033852d1a9a17d40c0453f818a005427b929a85df0bac06b80c500da12ec17780e301d23f3c98f8dad1dbe13dc2fa852c88d71cf412942ef849200dc8b382eb0976092401b80d701aa0314036806b00d2017401086f50e023f3c98f8f3d1c9635342fa81010a5a139c27984f71fbe36b422a809f19320b5c1678f7885d701b440882eb1f9e0bbc408824900da0bac235803701ae034c062801f0bea14b427384f71b4a038c8b386f50e0202740d881b720de3a5c1f781a685df2044036931f05d711ac408824900da0bac6dd8c531b76341c235824910220bbc03680c5002a14fc94d42ef99be0404075811b01ae034c062806d00d601746de8e3105de130c7aa902505fe37c437986f50e361c048ee8fff0886471470e902e85df03ac06b80d3018a01b4035805d1ea20bbc81182ff1be2110c37986f50e02471470e90289c63008c00a8e2389e6176c923848c9b7b37042618dbc9c3b079494b4cdf80da01a466f4dbb82ee11aa6b6c2df0135341e235881100da05dc3e54c8b865210ea177c0eb00da01ac0348e591ea23fec17f82ee85d701b408d8023002a) (ReplayFast.packedGroup 6 0x40c60f9842aa05f046c841502d97f64114607501fa03e2a121edc40907b540ae1a68376a0471aac1b9501fa40e29fa80ec21501bd4066144864aa02f04948414fc988ce3f226dec3111b793b2e1218ecaa02b0b5401784e49ff719643644fdf8b1e16445ca4fcf83e2043c0d44fc988b2188a7dbc4050dbd3ec63028fa49f5f081c0e04fad824a14ec2ac4f938b9a3e4a5c5ce8d17153e467c88be49f57108c1d74fa58d7a191a7c9c49d20613e4633f8bde9f1728b42068a1a9ec719ec3408ba49ebf19ec3408c089eaf19ec3408be09eab303c2e38bfa9ea3081c2f44e8d8a763a327a6c12503813d2e2e68fc29d9314e47644f238a764482790c539245d3c7e2c7855a987b30f40c14ef7880a4672778c49d0c6d3bbe33d86dc9ddb17242f44eeb88122c7a774c409221d3b9e23990929dab239c5d44ed38b021552768c12524ad3b3e2bf86d49d9708d43124ec9824a48ba762c1251e053b0609285569d7309ac3144eb18d520dd2756c6a70aa93aae4d7812517d13a2e33f86de9cf307a406f4e75848e0de2739c12506e9398e33b86a49cc319745ff4e5d8bf219d272dc12506f139661df83aa9caf081c72ac409086d1fd602e87f49c6f098c3154e3192ee197c4ba4e1d8b1a163c5d54e1b88e638226f8c57f02fd374e02e88809b9319849604dc7840e06ea6dec31d0d4936ee11d831905a936e6092855a9aef15fc2ad4d7583d208a26b9c5571ae31aac1ba4d6d8b1a163c5264d6581ca478a6b0c1f902a51e4e07687928933039424c4d5d9bce35da6a7c4712341353603192949a4b03a41064d1d8616475262dc6b718b5214e044885291c3040c4704c99807e3bb23e5c0631931193e32787ca9a2319ec9524d0d83c24b72685c22124a1341e32a928681f30c5407c4d05807a47d22d7c53d0b5d0b0e18382c299cf03b48944ce189fa43f266fc309207d1e3601a878c8a7f07d429f47a983ea1ea261dc03d1875048e1e9812299b7194c9294cb3864249f2657c1fb228d32b607a929a995707bc8df478980c21e223c1c0e30f0516ce0fa85b287c70c6c1f14ca38632416a650c05104dd326e27084df0a8211642b44c978c6a1b9264ac01d1927142426f4c91810602149094c8f8a360c7406f4c8d827215a263bc2270bed31d60ce87da98e7021c042922c98d70d8c1d64c6587aa1b62631c6bd18bf0f543694c5d8d7a0d6a62dc3ed07e6426262bc0f12311311635b864c988703ac3724c3da372061261cc0f5015d30be16c87568dcb45ac372427d846209f2615c055028930a67ef8fed0cd63de2493c4751c1123b64768d711ce5248e2e691729217198432d8665182d23ce07982f30691239e33f867b1745231e5228b7b024a25ba45acbe308ea2f12458c6530cc2197c5d3487397424a145cd468b806a1a2a2d9c1170b65214e03380ef20ed20e6116830b04e9204607791ec900f2484493847512451f6e2a085ba8f7f07d447a47b58d7645343b5c60d00611a3621783ef0859165e11d85968d17038c8c2453f8a264c4a24dc1f708591116119829086af1a2c06e868c85df020c08281dd21a90bae2c28589116909ce1a686ac849318d4977405d80d20bac139805d049212e425d8e60849301a40338c6f096e31ca02ec27305d601a4033805d096a315a02ec2ef06ae05dc034806704e60bac12480d701aa0314035805d0042111462f8c5b093631a4296853f09ce13cc6138c6d007a06e427e845518761bfc3928771099e16846e38c59020607543b5818f060a0f5c16a8c608f2706e46b64445897601a40bb8dd31c7201a429f80d7018a14b427384bb006e03a46ae8d4e86af09cc175824906ae12ec2f785f500d211143c981db1cc51e4e0348e38888b12ec2fa80691c7212ec25a8069088a395c034853f1a9d111607480370bc606e470d43578bde17d4034806704e60bac1248c5b18e2231c22288f306ae309a222c50300d2019c06280150a7e4a6c6568c6909ce13d462c845118da040c0d985a5099e434c0c8435780d2019c13985f50bde31c44638c5b0bc6092401e80e5037231cc1ab82d723c50d5e033827300d201ac62f82eb0c66140c17780d5018a0d5c62e822d261e42f4631830d088a0d243518c7486af019c139806900d6317c17586330a060bbc02e829f18c60bfc97a80c121ca0d5c39b820f08660e4a39dc7030e76094a24dc0d500d2019c01080850102020c6308c2718b20bc41f482cc893300f441c443d8e8209da139c2eb04920bbc4088c65087a12640bb87b50046005424885990b3609cc3df848f09ce035c069806700ba14fc61e8c2b010e13f422a879303ae30cc07682ff093615dc3b98c4123b2133a3dfc06b00ce14fc6174273802a008c24784e709221534080806b00ce00f41398d11191909ce04880150046123c27380d701a60314033805d04e6326c29984fd08aa1efc3ed8c91252630a40f285df193d1f6e036806b00ce1a8c650864b12151efe17f830d19221a8c65147b590e611a40bb857f00da01ac033805d1162139c2418c390f7e1a8c291864b0f6a09cc65086330bda239a3dac06b00da192c273803d01020404033805d191a32f46618d07198a075c0dc80e51876115431787b50e061bfc20083ff07ea1ba43b887090fb6201c429835109a20c3c94f4c39807a15fc080806b00ce30e46468cbd01ca)) (q (ReplayFast.packedGroup 6 0x131498189a7127908de1288523046d270e14283aa929f112c36948bb8d820ec211bc67507de131490b8237024a253c4e18b5b16ba4c0c5ac912b248a15fc45d49c39da208da4a7c237024a094490b8675129e270c7819307214a160c55649c3898a303c9818c0b134f18144b3c4f30c4508de33a83ef098a08dc5168a39260628dc3ffd24508d2424a11bc251242e023c8f1867509b213144a78a7714e61ffc9818a71266644ac35e92450afe11a42438555006214dc11b494f8b023482497c605123b1b0493e467584a2148c90b867507e6253c4b389a707ea259c497891d049a0fbc8c48e08923b0fbc48e492f87de24ba4b3c3f507de259a4a7d2170cea0fcc4a789c3134f0fd449f892b135a09344d3847312e5270e1fa89a0929f485c33a83f3129e0fd42628929938624a412691451c1211cc4bb9307128d24a649690bf0d02318c49449c3928242fc3408c631279253e1fa8995134a4c1c4a78807881a443a33ac25107e6201c33a9217138604948ee8a7b1e0627124e1c97b138629ee1268e5a93874c1c50b497ba60e306a33ac3f304a2201c09284c5242e19d453d88a7024a2ebc78189bd260611cc4e1897b0ab529ee33a8125098a3c0c56f930324022b6233ac125098a29ec1f78675114e4c1c4ea467586c6049433a9307175f2794239855b0b1a148c5044a7b94f60fbc9838b6294f70d8c2628a7b0ceb04941bc83750d5219d415982dd05b2486421a8abb830e10141f64a7ba60e2842510c523024a1b2c2c789499e062b4a403c80714f63b9c5244807898a201c510894907de2ae67738a2c929313144a48a21944242fc2918934949f1ae41f649358cee1a94192843b086a081c49a4a2188622884206852325dd28362c886ca94170d148b84935881a287a403c4c5100e252450590bf07de26cc51d86c11269282e1f78a2d137f198c960494987de28d2403c4c5100e252485f89b30d82148c49a89b9949a29dc103858d0bd926ce34093071505252697085231292198c52149498b0a1b1a403c4c5260629e4360880714fe24d61e286d2900f1b14291880692370a24889480794fe48ec537425187ea0944403893512364c144c1491b898a261c9818985235642fc33b864b04e248f4144896112362522403c3f304a2201c4fc8bb3013213142764807a60a09441f9880692fb01440584807898a46ac4034979936e42fa403c807260625e49618baf1762093485f83730cee0d343258289157125e698189f513ee42fc33b864b12f248f44e8497984e20a244df891b869a4252403c9b32586293a128c3f507e6094448d880712fa24ac4bc9305134125e6126847512f226b44d3c61d0d4e17ec2aa89a712f715fc89549798c3a1a9c2c28554900f4c144034921a60626aa403c3f307ea094490b880707de46ac26289211372259c4d293030a12267c26f86bd08ca119c8d68647129e24ee33b88cc924346ac262897f12f2142485f930309be19dc4bd84671f49201e2628921100e13aa499c24d2289246e48d9305098a24fc499893b137311d490384ef05ba249a128d30507e609444dc84c51416049426289ef25862efc5e38abb06c61afc28484df08ca4b6a4f7c9ef141a11d48e94a0b8d8a04940d88a0b237f476404c84ef08ea46fa8ecc8a7177d282e09289ef141a11d42c2855a9373131498289b884a34c1412849eba6062852355c2472665094612883f30d5627ac09284c52586131498188a7178248045de49eb824a13144f591d914224c0c9008a0a93d746ac26289eb13e242fc981867713da3e942338c928d571aac26292c3024a1b2c1bc8591049a2dc2355c125261a1b2c1ba85910d56156423a89dea61b27ac928c6c906f20dd430b925084a30944982cfc919254c0e2ff86810cdd4bbe51a834714dd4b7e35e864b0da6295614c86a484a30fcc12849b78cee48f2128c4c525be0f5c4db8a5508ea42fc18484ef124e026404b822f04a249aa52ac9b7098a46ac0478a55217e19dc32586a50a1203f426f915708ca068c2dd52e18b1e34824dbc4c5136d4b7e90389b794a64b0c4db4abb93de2aec126902aa5bb1b0463552c3813213b2952c5370ab136f66de82ce94af026417249b9937229ec52b84752537026427752999372295c04c81bca52b01440555293869a37d2943c2071ced4a167818ad6a4fb0a2432652718d0228da937c1251ae14946355855894ab294c52a922f8d0242fa900d12b23eb15fc6b951ed880a10d26fac24706e537966f28df5036a351a8f1c549034a16ea8eecf0315b5476623a84ea9ae335c42ac51d58b162dfa8e9c5390ab1471636589aca37f306c76489a0a36f14e496151ad86c649a28d5c45f0a22137a8c4c96708e6257a8c2c40d157d460e33b90be911301744444803a40e200a8c0c4f30a12158c2a1854109c945e62848532a2db032c272516b879e0aa28a5c3c30551451e2a190d2a25317342d451218cbe198c52551178b9a1b8287fc5c70dc143f632f866312e9438628484e4a1bf04c48bb50d38a3e1392863c0db085942e62e686dca133023c2b1856508b245e2845c4f30ac541de32f8661175540ee22c903aa0df1504279903aa0d3166c2b2505b8b32158a81fc5990bed227e02e889e90cf0174433489980ba226281dc59b0ac540d6015802d05aa0374272501581b2036c80a50338636) (q (ReplayFast.packedGroup 6 0x1ad43588650977f18243114b5b8a12176c27284651919294e0dd8a5314cd2b1609c8c4e8ca30a343284a53846e2d6c36541bb87de06ea51bc377146e1872490c5410ac6491c22c8057091d1df608d8f02837706ec98282370efa06ec241924518ea13145628a5312412b16241924514d34c0c5b44a53890615042b48523023616ec0c384c51b8e49144fc49b98c120964312477d837608dc3be84830a82487c2b1477da60a06ea0dec60904b618920ddc23718ea0fcc2a085bb14d206ec26281bd177e1df44968977049a294c85f86570cee26ac8a28953051241ec325477d8a461df45ae89d5167209344dc8e09097a1f723bec5410b76148c0c3877d141209342a08ac4977f06f411b8c7507e615042dd8a6903762efc4bf892d049a38242388976977f06f41f98a69098a2efc59d89d5013213bc2388b38977f08dc2a085bb004606f41f98a69098a2efc5048bbb013213bc2388b98977f15042dd81870ef906f611b8c7507e615042dd8a69142206f42918b6318ea26942a085bb030e1df460241bd96c626940c3802317822ebc60241bb830e13144dd8bbf0a46250453f8a3b14ee407c10381bb037a046c16e8569179f11a47044bbf928228ec0c3802314b229dc5d7c09924152e561e189ee958b382451b837894d308dc5628a6897170a0c306824496b715fc8c04ac58a822ae6365857f211529a611b921f0a82158c530c4591925008e28484df005e008c00e85992131297604c84ef037e28de234811b0ad127e69818c0a931f1b2c1a6857f06ea046c92349879e0625e6365811b0afe159249ec54100b21ffe02a85688efb081c6e3811b127a159211bc23713661ffc4bc8a61046e2f6c3be83f313f2093428484e508ca119c4e28b5a92f70c948884979846e25ec1f78a3707e6261c4c787ff18c60fd42628523158a4c0c5a18979130928de3ff898f046e297484484c50a1213942338a3723063e9251bc7ff14ba297c262922e938b0d8c35f86ba937f1acc326498f846e26cc3be498d9f92138a3beca370ffe08dc262877d179a41145eb492986c60fb23bec4c50efa41144e286c88efb2f2c365859316ed1db63be876c8fff08dc49a823712521ffc26283f51319184e30986ac915322a41b9498d93323a344c74929937e1ffc11b83f312f624d436284c507ea24a44ca8e8d1319294e49689b9134926fe4df8a37846e24d2510c059092126fe11b897b137d281634086dc940311bc4ffc58d11fd27be14492dc937f0fcc3ff8237098a27bc4df92171d1a0fd44ce49bfa11213144ff8a03137e093485f86770d022fe48a2864b05122b424ffc9ff0bfa4944365854f0d5a154c1b88e0893ff48ec5f549ef93de3a341fa893893df299491d8a6c8fff08dc3ff897b9f92139428f84e2926b142429184e08fff06c449a84c5046e0fcc4f781250ffe1b1428484e509c200bc016801d08b209bc0a2852312f627fc1268df708e62e2c5ca49ff94024114503497b92f647723ffc125098a1ffc29189ff114e28047468a068fff04940d884c5237e1ffa4f7c4c513de29a24ffcbf51d1a30024d9cfc921c124d64c3823714a626cc4c383f3126a08dc2918125098a288485f86770d02229c84484c5175e142427284671f4a281474689fe9443422426289bf0a1213942339303144219dc758866e94433e945f98e8d17fd26fe6028e8d17ed26e61268dd6936708dc49a8125130e494452984c50a12148c51084e508ca4c0c8d6923b17fd261e11b8a66926b08dc4c38a6707de42242628a53146e42fc33b85090a46139423389351f4a26e455c4935936624d4938498787de08dc4c38a67137e28b4970852314852ece35986b70c8d299e28484e0930f08dc2628987146e294e7e490d2946f299c4f7c53b2251261e2718fc914ce294c29d85cd20bd260e2bb8d428fff04944f747ab8b921b72128c58b0d9508de12891e307e608dc3ff898307ea1eac26c808f146d260e12885230ffe08dc5d983f5130e260c26285fd20f64c0c33789850cee4b7a5d9c2370ffe0fd44c090a913112d662ff86811de11ffe11b82510ffe0fcc8f184d9011e374c51bc96709e6188c35a86b70d5e09a48f04a2f887628dc17349678c56189424392268fff0944291823707e613143ff83ef12ce28bc5a28b4113a22cfc1268dd7217e19dc70486a516560c9425e82e70bda28de0dc837892cf259c4bc857f225628dc562cac526062f641268dd71c1212f45be4ac593ea48bc4fb4a3793f22f6c1269145260e2b124bcc979146e09348a28d21260e2b0251bcd21179d25e669089f292cf298452e8a5b040e42fc3408a5f225624f62bf85ec8fff0fcc11b87ff127a13144b38b59146e25e48ea4b5ba28a2b124bccb5b049a375c331897896b716245e74b598d9628de1f78b4892f30fbc595496793ea27e44bc89d0927b0fcc11b87ff07de28ba3ffc7ff127a259c8ea8be692cf24f44b38a3717ba09346eb8e09097a2e0a51bc6c90b1227165e7866316f1259e4fe858913e524f63658d2117ad1ffe52d8a63040e16242f64675840e10ea11bc2510a4624f41288675046e1ffc4b3857f1389259e36886af12cd27161fa93070fba26644a68539069a15543e68469248a265a3ffc67507ea08dc3ff86cb0b22269e2c7896c8fff13144d6897726061ffc4d5493d8cea08dc12883f5127e) (ReplayFast.packedGroup 6 0x2c6a9dbc37322020d3454a53b58b9a17245f8539d94da4404589505fa0be164c9ce53b38d6a16fa99ec0c726790ece59d8b5516720ecc5a453b18dc24e4420493af8a724dbc2aa53ad875a05941da53ab8a4623429d4c3230d292a9655289d4a74f3f047f186db1fcd4e962a4819b274646fc2df53a38b7216ec26f819b20f94e8629e853917994e7e0cc85baa73b2aa4556858f156d4e069c086a4a7372c3c8808a62a7331b049bf86baa6ef40749bb539788122a229cac5c916352a965528af5259a2db29c9c59315ed4e465a48409161d4e3e1d881130d754e3651582bd15094e2e4ee858f13b14e261af836100614dfe1b2937ea6b701ac06a935aa2ff014c8bf538793ca28242c689fca70b07e40c153838bae15049bc53818a1e14b29bfc36700614df6286852ca6f73ddc79d8e491d3a44cc7e153798bae16fc0cc863e9d3f3a7c7bd8f3f1f8e44cc726537795ea104c5524bcb8b922f2a9bac3ad076207dc2154215964a1a045914197832e04b410a81d0a6e31b7c9b886dca6e7412c01881330ac9280652c8a7714c629b45008a4ca6bf4d7c5ae536fa6de2c3a9b8c8cd08122a3c2e38a8ca6df2c142378b02a6db33b43458da8a6d71ae41d65099a1322b229b4c58f151541be8378b39169216345ae506fa0de16442c78b2e821b233408686dea6cf17345364bcb8b9a2f2a9b2cfbf0b4a3a4a54ccaeb08262a6280ec40d021b102454a410b8216043435d421d843a40729b1c1ed08554d8621481d0a6bf2cec5aa8b4914022ce29aec4091d154d6e03480d308560eaa20dc5490b75106620c841aa6b3014405651d58b0a47529abc58b16552dde2c2858b16ed4d5632a865f15014d4e2df85e0a6a30324063842ca69f28541268a82a69b1ac490e534b9df23c543358f0ca6932a1c3308a4ca68f195c6105345854605f29a1c31508594cee074807288eb11d499d4ef18cf23bc29a0ca19049a2a1a97ac67b25e946de8db8bc6a67f19ec85c533d8196178299dc47316e94ce6329867925e94cde1238dd68a3b149428e80dea66317fc338532f82361592994c66314594c9e35a854314b91dae305876aa647093430d51898c1a4622990c9eb00614c7e23e8568a62f046c98b531d87860ab298dc24d26330de41b9811b0d524b7c2b4531788d215aa989c25704ca00c2988c323063e192a97dc391086a09c497d530d8ee21bfa97acdd70d3a0b6496e52ef8cee19c2975c405222d4b861ea86d6a5bf11a430e5023a04616aa96ec5fd0ce14636036918ca5b7061c8915299869a4a1629e86aca4fb475c257527188d2188a933c2a10c49406680c85bea4a3036c296522f8a261382914c5cd0b55489e33d88cca403172450251dd8cf24766194869ca38b0ca433d869ea37f144c26f509388de424a8c4c2830c9914ee29d9054a30719ec34d5171803600bc2465147809a0aaa894c60524cd43865bc86caa1a709a431550c98b262f4284ccad70b1a2ada837d06f167d422e5f392a117c535b66b68a4d14ee16345314d6da11635b42c98a3ea117290c2c88a5aa0df164c595505f95821644556502d8c6a4bd280fc0c301a214ca5bccb790b02162480f4b7996f216148164b7997ae162c5bc503b894e192a816c5831731407e2c38b82a033144c2ef4fa58c9a191c14386909d9719945234e8d86d20dac0184df7a1c213e26e9c4f901ea14ca688c311059d31d609590c90419313e2658d1098030a543694bf58b0e17a25f9c5c926692ee636082890c0a19225d7c4cb2605246e360891a96b7182430292ea966b132c2754ab9823639d252ec64d0c92294e28c84a69473120c922423d8b3608f2517c329145d281e76582ce8ceb0ca433a49d38b021f724d0c3290d3d2666302862692a3120c295493f85be0de249ac45909c524ae33f87aa851714f48944237846e197c3328b9c846f30643318ba88377013c0544023804624d40118a67037608dc0118b5b098a40b48a38ab8847b04e42b54023846e08f42a085bb0a46008a11ec237047a0a2c44cc59b249d0a2e11b823d07e615044cc85bb030e31d40dd84c5260a0a2c51c893f14e6081c94c428b8a8216ec0c3828b11322684495824d228a4c1c4a84999847a08dc2cd9180913326642a08b611132274c12683770d5218742cd92289333371c44cc11b0b36491a11ec3ef07e608dc0dd8c750a8216ec0c3823d098a0a2c44c8bc7135a2db45d78a169133131411b81bb0a8231d42dd8187047a42a4145cbb913322974503423d846e06ec1f78c7509e646042bf823d248a294c8e28d2116da2d847128b34847b08dc2a084f30ad206ec2dd8899011e135c0d1852701be460426c91e3027a05bc0b8815900620da41f9828b0d86478411e8bdb86720a9a145c28b08420eaa529c6cb181d06ee0dd823714a62d6e28484e508ca40ea529c2370a8206ec529903b1925294e11b906f037526ce1268e08837706ec49a81bb1366299a51bc24d146d26ce52989b314ee06ec53684c5208926ce4d9823703762d6a4fccad1081a2d524f5c6c10c1a1aea4d9c23714a606ec4d983f3228e27ac27985630ad2046c4fc92850afe29a62e385e693f33c0c56849eb898a42fc33b908913f211a4704824d203227aa4fcc36307de158c2bf84c50a1213949348a6913f2348482289929367294c0dd84c513662fdc8228c048ca3))))) (q (q (q (ReplayFast.packedGroup 6 0x71c74f4f5d8d621acc08c4f07890e434a00ac40100293b5e3028e218d820a2452e40ef81de02b26d1c6070902188a5add3cd1691035e31586250c0e123200ac3f5002a2efc76b80d68d0f2054880886481af368c9998247002a49142408605177e035c4dc868716b64dcc035806d276e42625adc0c327011a1e00a8da3248a12045df89b90aba3c1c34393c516b64e0c9d14b5b87ea368c78386870cee491400a85610aba15fc06b83fb09022efc4dc93811c4223448a180c30062074408a91290d964dc45ad4f0781ae1a926d1cda3002a2efc1fa8ed7a7564f3a6d1c0d727812efe24490d281af005406b9245266618142408293177e4d3452e4bbf81ae0d1492292a3002a0fd49e780d7248a00542b0855d26660a7c14982a104b2091c1a292a30912120430283f5278e0d0c0d88a5d0d661b0421390991eca071c0af811920fa00c43a88dcf09924dea4c6d0310755035e1a283f506860ce44c68bbf254600549e780d6977f18ac3118293053e4f6206bc98d07ea4f1c1a280150a5a122424083390686034406b80db26fe10ac5df8481091241f41e1814d07560a4c31286b70d5e0eba5dfc60904b20a04122498d87ea0d1400a8bbf04d202b49e7898c99db21d432e8868931b0054562801509022efc1239099053e0a8412c8269027226342bf9373254e06024c6c015090212ac1a28bbf04d202b414f829305420fd49e38da30a8215744c68cec9b470d1400a8343177e09a412c829f09021884361937d05260fd421393c703621aec9d1836d022a04449ee937a977f0d1400a83f50c56189495186b5027215942bf93cf0686189430486b5068a18ac00a848909020fd49be93a30d964ed45ad901d0dc12d6e9e88b5c940305dc0ba82ac802b0fd491a8015177e434c922862b0c461adc357860716b628046d186a50a421a549d491149b4700549228b5b278128061fd86af0d6e091c50086a50a424eac34a80cf01aa47849d28221025a368c0e8857f021e3a7e9a2817e9b473d74365939d26de4ec4880936698971c9c37a4b5b802a18ac14f829306720d0c31186af0d6e0fd49ba801521a60d14056862b053e0a4c15083390686188c303824707ea2efc1699245246a06c42138a0104424de409681c916b641f49e28695189615fc0c185f700d24a9c0fc8954989733b40ac85ef1d3e4dec78386db1dae368c6728fbf1d2613a46254a01a7c228029bcc2211ecb0744931817a940342647b293a5274641f401883b3819a177a00aca01002a148435283b323324ea434a82850cee0f0c11082af075648e60b19238a6b7190435d43b394020054352867704420ecc2bf9239a47217da1d9ca01002a0fd411086a5211e48d41d98057091a00bc303836d0d761b0c33b86410dba499c2e185f6a4cf05c40b782ae8767280400a917f07ea088429086a5211e11a40e883b301b21a242148d9f0bde1b0c0a9817f02fa0a8c03d86250d6e47421d9c69527364cca00aca0107ea0d1400a93e5254615fc19c83450686423c1e1935b26f21234014860724ce0eca9f2c3f514020d0c1a292a3002a0ce4847846907864d6c9bc848d0c0e18949cdc2471eb94de61108017009a015c0bd81d1029e4de42144015a11e0fd491a801504d2188412c8293091a0db422b93e70d750ece11081830bee07e49044015868a4a8c19c8343064a28041fa86250d6e1abc8e88017002a013402b822103a2498c0be93790afe1b2c9f283b2a6f3066429080de9ebb1b2c848939a940328048cc8f5d27814db614286949ebb28041fa834525464f1c7ae5199a666181414493b704d246627aecf5d04d218841508293053e123442a84570b3e2de46764fe583f610aa676cfe51faa3dd46d48ced1fba3ce427e84bb0c66038c18286e49ebb06c431286b70d5e4744026936c940348d41fa8f5d27d2091c310885516f24de46cf8a00a7d34ccc9e04f5da11e0fd47ae826904b20a4c246836d08ae45349f3c6c327c71a8c3254f658d963d927aec3f5068a4a8c1a18339211e48d499986250d6e1abc30491d1052201341568b79278e4f8c7ae53e5a03a10d29f1d37d0b7214242964f5d884e06c49be925108523d740bb93df82ba4f7a9dbc6c10c994db62cf83c316f236a49b68f7505ba3c3a500c6cb276e28029f0cd6d228a417a9efce5f27bb1b2c9da50998fea01748a28820a0bf417c84c53db8a82151421453d98d6e1abc9ba53d78d120b529eac36708514f4e0f681d0a38703248e153d18f161f729e7c139044216642fb81d10b6615929e6c58316714eee1ae9268a6af16149ab53b9827235229cecb49167211bc59d536185b210d29afc4810a8615a27b5c2d923393c2e36d8f0a9ecb4d7c9b0939d2772102487f479f9eca1e7c77c4f079f763f3436d8fd09abb35747b38d8f05be3bea77fc08f2775367e91a8d95a60a16e26bfcd7f1ed6367c16e8f069aff35fc16c82df1b2935fe6bf82db1dfd4f2e31f85bca7931ac452e441b8336106a9e3c31105a14f167e484dea7870c441665251818e49429e0d381275f4b943525361a75e2c3a899d2e527013e7e7878da905be3e7a7cbc0590c453d7600c813726c13ade11a82d29cbf401c72f8f5d1d6e44cc7cb53bf857a0b829dec2bd24254eee22c8030a7274e4c57d8591160d4e4e2c79392a71b4e344dd42c58cd60b129dcca772202) (ReplayFast.packedGroup 6 0x39a28bec4131ab144f648187e9049a2052833c89d2602225a109c0e5037230ec8da82128e7700fc16f873b193140e61918690841f083c39b875a9deb00a42474eb5806a026a720c4fd0e11027e0ff8e410ac2039475a809f20713ad60ff8e411d6a29862798a609d6b15842fb81f90abe3ad42df83ef25a93ad62b085f703f2454a743d33d01bd3a0689e832e9c5f07647174e5988aa13f42514e53818e036c2974e4183fe039404f8e3d8b3206142fb817d0aca0efc71dc1f925ad36a60d384198032106241cc1f5034d027e07b809e8e9b02140418d548c4318844f4474b845e0b643a646e79a6a34bc3a58d32883300b4247409f83fe16642fb809f07f60fbc8f387bf1de9062617e8332813f07fc04f8599079e17dc28680670862178c373829b06860cf419b82a1031214bc8bf838b09ce0fbc6d4809502ae037c0e982110e661c046a58e3b1c5a06d401f809c831307fc04f8599079e17dc03384310bc6062410881d903aa36a40ab84191c5d1b9e1e7850d00ce11340fd86e70a8217820c4c7350e8607fc2cc83cf0bee1434026806706860cf4150852f22fe139c23e83ef04da06246d481570262106472c8095107200c4115827904ea18cc1858e4e907338f441c8e529b5316642fb850d02fe35240fc85e083131ccc3808d811c7e30ec0ab8df8813f07fc0a385991dea075c1e785f70a1a019c21885e304221cd439987310e3e1d0c04f90d9029200240078419089a0a6c1a1833d066e0fbc297917d08fa13cc1368da904f206243169066831336a403082d103123904186830b0ae2402a6d4ce7f0ae23a020c4c2750e12062473f44198abe04e428681fb0dce022c20c88f48dcf07ec28686e709e64d4a373c1fb0a1a4d4c286852f011e46ec91e409f828e166477a81310abe04e41e785f70a1a019c1c5809f089a0fe41f781fb012a1efc8dd935309e648f4297418989fa141475a409f87161dcc0a38061079e14342cc804d00ce0a6c1a1833d066e0a848be852f0e7e139c23e84f307de02549b780df0062391c115808704da36a4851845509fa133c26893c7032e1c049a5803f0dce027c04e818905ba3a1a851cf35071e3ef26d4cda90ae2369277ac3cf0b3205fa4f6c9ed0c663c6430b8fee93db3bd430b8f4093cf25c433089a8801b480c251800d002242f23e5c459237d1db63b68684887b1f2c21e49d793e21b2c4f389f10b16275a4f4c05904dd279e1ea86d913d2166c4f349e98db227b42ce89e893db1b4c29c86bd13da1b642bf85c92146275a9bac3cb04ce47368e686249ff71acc369445d879211721ddc3bb2455117613389b920c218941c4845d00ae04bc018499b8d6a16ec2df8467237d259628984dc92b7412c2b14939842e107c226492592ca0fe4492937512b6266c49c899d0d923fec32f89972666265249ccc5d07a21b4c4cb86af07ee189449c8995049a194c789495ba6ea45ac4ca83f9124a256c12683f7127145ae1a193330d4a143c34a832122d54dd6123895a929b45144a6495b87de0fdc4ad91011271087e1df821f0899202627a8808a6e7169473d53718c6a18c47ec4c4385fe310a88ec1e9034d028622a84fd00ca021c0ee87130e161dec8758701099e44740c580a08ddb114c02286ec989700dc08181b301d206446258072a6df03dc03381fb21854d9e046831901bd4d3608181d50321472e25f84e9239534962f281db1a494ade08787a8a3ef02ac00e84de8e2f00dc38b51f1987647dc3c451e181ee17bc9be511584de0aaa876c5390af5426612382aaa10b0f0c1d54fdd8a0a08b47ee50518a7215e2444d0512152222281ed03d0b922222828c889113e172481e5039879e060a814cf35203b15dc79d434186821a923c9c03d0f25029e05384f890a707ec4294c9981ce3262682c0e51a093f9e35f905096d701845b54fe383b247c27efc2bf21093f7631a90ed04913f5629184de927f24fc21d4fbf84c64cca7bac05709193a7e07d91049cbf16642b24d1f865210e263bc59918ed346630292b6958b3f7c5bf859317a5065e06c80db0d2100561ff8401002a148c0cb4aa588121b7a529c089011e13e22eec08b011e16fa1dac64f1a310bae81c90290976347a0e2c3af052a0ed20cbc015032e120c5624197832e227c17586ca832f005478389b9032e188c35a86b70c0e07142ee803120fa1a1e06685df0f2107160cb86230c0e1adc35a83f5137200541fd8f071bee0224018812d16f22a9409686230c0e37dc315810f038a167c74f4197802a3c1c4dc847f0d0e1ad435b81970bba3bfc018808b0b7d1776096841b033604642df814b09ae177a0cbc6870c0a0fd44dc83fb0362065c06680cf01a210ac34a85dd0b3e2de452983c3274d294e06680d10bba033c04582d3254e0a442648e5e832f2de400a86870c4211fc4b386af0d6e0fd41fd84f70a3e149c0cb80df14a60f0c1428f65829a0ec2552c119029a294e2eb859f084e1b2c552468787ea189452982470d0e091c3658d6d22024e4a552d3b5154a40748034a53802a3c1c4dc847f006218941fa82d307f6294c2a4819b1d3713cc2df4a5381fe139c0d884f30b3e2de42eb8f651f7e3dd47f18fdd1d3613fc0f085a503221cbc3bd84cf09a611543358fd514a63f9a7dfc5d716f2167c09681b107860a5421384f727be07427b2c12d021e)) (q (ReplayFast.packedGroup 6 0x20c6044808b03a220c43d98d5310a131be69786171a7531a6047808b0d6216fa630cc650b3a407a493c6d302f24b82049d3071206249c48c8653121e1b041448092924f00fc06880cf011a022c48a8c61124e24a4432840918d20edc1fe87e9057a31bc144890f0d2a31c63408f8898df022404583ab07fe31ba634c08b011a24a44328089002e009c63482a3052e09bc1d5840118df1f1c0ad81571ab131a6044808d18d231b619f82f898d302343f4913d057a3bea493c4311206034406780cd011e005c013808b0856471c1f887c707e61fa489e826f18d2249c457852311e2177c9e58207276a3b0a493c08f011202646be892709964f9c4624c698f8e240c06680c3011200a400b82290a4622bc450848f013211c46bc4c61922a03440678017011a009c43e83ef06860fe443287e9057a316489e826f1eb6243c34a86811e0131661fb887c98ab0a5c3cf4493811e02347c786331e5100fe249803f18aa3164983890298b3124c32b930711413156983890e892700fc24982eb0c6623dc41a890518aa0fc440583f312661f7a62ac0cf019a10bc0c94c4788261b82620c0cf01a21a52175c0cf01a21a541754c2787b2210c3bcc40d10310bae06780270522023c65e808d09923314317890483274a9c067802705220344046869503260bac2648633106a104c42b44c9996219ac66242eb999619ac6804193819e009c148808f19f231b465e8d6b071e20d2049c0d1019e4bfa01fc093007e101424985770dc1024e3168493011e022401480170126064c6138c6d1a0616846e782eb092231a2175c45509fa12cc274915b0945064e0c9803e858706d4106419381a2033404780250116054c2f083a527664eda049c03f011e0234045809318f6333c6308cd30b4a0b0a049c093007e0334012819302a6023c1cd8cea832700fc16180cd004a064c26581530d820e6c3698914858703340128153011e022c360839b074a4edc35a85c10da623720c9c49308aa13f401f862d019a00940c982c3099e1dd48778743094612cc0a9838b074a09f465c42c388aa13f431680cd004a022c0a982c30e921dbc25184b3190216946844193892600fc31681930b4200fc0148017091e034406780cd004a054c1cd83a50c961a4429184c919dd0b0e1c583a504fa31e42d28cc08327115427e80cd0052009400b84cf0eea43bc3a184a3096e054c248838b074a373c13e8cbf0b362372049c62d0926023c0448029002e022c62c8c2718e231b42d2850303c2115404984cf0eea1ddc87790db09464b8c2b684b3188e31bc63485610921024e0478c6d0112309c0148017032500fe2498065011e022403f8029002e0234045803f190a4a9c6748ce51c660bac62c8c2718c231c463685a50a06115404984cf0327139c274848f18d1024e18385a507b21de43bb877b0ea6436c3898d0d0326024c00782c285d7321433e92a719d2078c3168065011e022403f808d011615dc68d8c411912334c27e83d9060e0bac3b490ef0e4e1c3493c80e5036e327c0b48c5485d7023c68d845509fa00a400b84a30ae212cc1758d090b361242674cce518ce15dc67e4ce58d7a0ecc2f786d0876703441d94cc7811a3322642c6bd078a20ea01fcc85078632143168493107e0f3c43e840d079220541a68df5079202346658089195244f41f982f9067e21949538299007d32166428ca58d8220ea642c83f15e6168c43e4af3881a33922d1c3ef0b4520ee144864d0d6e0eb201fc08f0112022c41d8c3719f231fc6338cb7195211540828305046200fc21e483b811e022c1ec8c79190a316427e8455071e20c441d866115e530c66188ca505be331a249cce918c6124c48a4d0381a203342f0490787b233da249c08d199a023c687866b1a2e240c06880cf120e1a4429188af092622842388d0299d333a49f583d527c94fae48193e98cae2282249c029002e22bc24984cb27cf373c46e490781a2033448388f0a7cb1b4c06880cf004e1afc34a829126ab345c3188cba99d3243c1ea8ce89f630234666808f1a1e345c33589151f6224128a5c289067e452a70cc4831c3248c2893c02d0a8e20e62df88390b713ae62448eb884b7182412d9230823b0d4c08e837494fb0bb439f4783a24e1e0a53cd35514f2196453e53e18b6a41d213cc22d04f14f7e3548372a7bb13d407a85090a5d4f663808c3a9ca303d427b8e50a79b0c8c35253c1933a04945eb53b196f6197c5c052fb869a10348a2824725f54eae1239100a74f0ce414282aea7471a2474f539d8d121a92725cf3d1c960e3c7e245b18cee4b72232c4650b6213928cbc01b232d4e6e02780b0a707098c312537b8906158a778c65b1de14de61a88374a6df0c2418282fd1e5d3a06740913aa1bf15041b181a521bd4d2e2cc856a98eb04040eb8c7481df011c0774e6980ae158a6abd34b1cd2355a9b5c08d063a3a7a9a5c1b91aad4b567de86331e61480e185827aa2731ac49b54af38c660c2c89c4aa195e6104c5504c978a0a325a81bc0e300e5409e18e82d4a04b142c2564f5b877a3d3e14482a89cdb16ec26e4df39ad63d648128635206d35ae6b58f4f0c5e3d6a6b5c6330c62409a6adcd5b036e06cc6b54d5b9ab606e47364ddf9bbe34f26f1cd411bc606d46f951b59bba06d46f64ddf9bde06d46ef4d579ace06cc6ab4e69836e) (q (ReplayFast.packedGroup 6 0x21f441f8865080e033c0668425067a246440a87c707ba23c419484010fd123c6044808d1ece45146cd8de70d150f7643e840721550cf601f82eb0b4621f41ee833d10ca20fc19f87e91c56403a249c815031623746e78ec511890cf601f82eb07ba0cfc2d1887d019e03341fa87c7092610b43f4808f0112023404583ed0d72177446e8915067a148c4578099099636ca249c40d107d0f7601f82eb0b4621f441f840d007e0bac2d1849307e620fc06780cd085a0f72249c815107e21f406780cd011202344328425092621be9d582f88927101c1eec8150fd24a4c640433d91e20fd41a387c685d70f54983849305d6033c066808b067a10b41ee8843103a104c74943dd8cfa0bac06780cd260e10b419e849300de009c0458291055a091c1ee868d0ef310243bc468d9d4618cc73e43dd87ba202a249c2eb07aa124c983833d1086033c066842b01a22074369841318d217847a5886e8927033c06682eb07aa0cf421580d109261fbc20486d318d217847a587fc892701bc98380cf019a0bac1ea833d08560344047808d004e1b4c35e8c6905221a542f082ad048e0f740508d6b184e45147a285a510550f768a28834867b033c066808d011648ac2168ffb07d90bae1e085a280ff13f41ee403f80fe4c1c01f419390960af446a40a1867a18c43178f26807f00fc1758831032601fc0468915121e1fa4249887d01422bcc43282bd07861a32579c193121e2454175807f01a20234045892927521a044df809306522462050c49310fa00fc17588310fd2064c487891501a2033c044808d01421a3c48c867906523db46d08ce305ba0a5c78440a1807e0bac41887e9122a064c03f89bf10ca0af457980a1052a331a579c089011a0a7462a49ff90ca21f406780cd011a10ac34084091f1126fe068808d011624a49d486a4892700fc17588310fd2245403f808d07de0ef443282bd199200fc17588310fd224541f78865057a064c48780d1019e02240468493052e45ac34789190cf23db46cb82df1e01124e01f82eb10621fa448a83ef10ca0af40c980d1019e124c34a923c929f1134264c15b0755124e0c9890f122a0344067808d0d1e246433c833d89263e52175c19300fe0344067808d05d60f041f78343067a245448788650d1e24643f482bd0cf233547ca829b092718cc79542eb892601fc98381930f2a0cfc3f4890f122a0344047808d01160a4c15082eb057a219449493a91ad61a04264892f8c66345a249c03f00fe4c1c0c98795067e1fa448a890f0c4a18ac35a85dd11ba24bc45784cb09260af443283f1120f0fd4483492f88d2148c24188f1114227fc4624493811e0234667829b0925241e046808b080621e6494840525411e56983890f1232196c450468d9e4a18cc7b8419380fe24bc01f407f807e01fc0c9868d05424cca346c87907de1a343ca48798c0a21e49c1809490f3033c06684250f2b4ccc14f8927107e2bcc43e42eb999a18cc658419390f2241c622803f00fe1e5406880cf0d2a0bac0c98fb0920f00fc03f85a30f2a0234045868d18f60fb435986b7129d21e601f807f0f2a033c06683f9067e0fcc21282eb18b621d23cac2a1054a168c31286b70d5e1e5436980cf019a10940138291107e21f4432890f080e4b523cac0cf019a0234045842d07d90b067378dde857f318441f407f8d1a01fa050c089011a30c40508c2d05b230ca050c2db05ba329a03fc03f011e022403f808d0116168c43c8c790f2a20fc48a887d18f626fc9538865120e101c63f8ccb186e33e466c8c67057e0af416080e709fa11540ee81050142030486a84cb21b6025c0c849bf811202341f989bf0fd24ccc14a8cc9186a0b6c66b4c7b807e21f441f80cf011a009c045890f052231ec43283f107da205435b8c83a526189263dc907080e18cc65b4c79807e21e42d18c79124e0bac43a4c79807e21e406880cf124e1a5417586a518b50bae06780d10d2a009c14882eb26a9316e06780d10d2a242441a89050cf61034680419383260bac4824907811a022c666890719050bae31982ea924f181435e864d18024cca43ccc5b10f231e4953808f011a022c204892718f60d549ba8c8105460a5c9d586d31c8e203435e8c69057a1ff44058e890bfe169a640c089011a357263dc089011a20dc15e8d8f1ece0b7c77d82a31edd249e43c8c79081220c463d8c69124d31ee047808b1a061f5c1ea93651f8531e643c8c791032033c01383d50da61af4206829125aa215a43ccc790b4621e44214c79811a022c1f686b30d6e1b4c151862490f3168c43c881d06aa20c496587d098b7033c0138c5b05220a5c9994c5b90621fa42d1887d122a20fc62d890f137e37ec4324c5b90fa02340458c7918b6101c43283ed0d6e189263cc24704ce31868a288149063022404692b081273cbc3198fb2807f00fc049883098b7022404692d50546316a622c0cf019a3182418c83112064fa4487868d1889318604a84248d1b033c066868c988b023441f80890b4621f42068c4505360a5c62dc2f91aba1fa2622c93b0c9527b63598c44937f192c046808b07da316c4df483198c2034406780cd011200a400b808d004e022c1ea86d30db205d435986bd02c605bc2cd81d10d1a0fb414886950922168c35282a1106227b43dc885722fa20d24f6c65713da2094422840710d1) (ReplayFast.packedGroup 6 0x169a3d9c08b011e16f42e187d48d1b203c2d3803f110e197468c88d28b4f009400b868d02361ecc0a283f50b4d1f56045808f0b7e1ad4358803f01a2033c01484a70d22191c833865d0cca24222d3c03f0b4e1f54841858510911f562c287fa867b00fc19e88910cba23da3d9c03f1b9e1f546e7868d02361ff473a8dcf007e4ccc3d988d28d1b1a34406803f1b9e210c36585850b1222da421c08f011617cc2de4831807e198c33288fa905300fc44e865f1121203e29182ea8f831f0401f480d807e4b4c36546ab8d5600fa3f9c0991e991aae46b8665110d1a36346803f0d561f5646787c18cc6221a355c68d0ffa00fc35592d30112022c0e887af103a166485488ca8d57022404581d10f5e235435588b28f671974443468d8112022c0e887b30f821e6c4068dd50d1a19ac40787f307f21f2415e87ef1f6e217a355c1250d551f063e087d4900b0cfc41847d5807e373c3ea88bd0cba220a3ead217007d1f0601f9333048e1f0401f8dcf25911f06044808b03a2373c42d86ab024a355c1e1914510511ece044808b03a2373c01f92c71b9e1ecc01f8dd50d1a1f5440281250f81201601f88050caa2034405866b1086203c3f94843802e009c1fc834304de3d6c2d1480f8dbe1014204885f0fdd1f566e7803f1e421f0645c866311051ece6e780890116074401f80d1019e1f5442187c10cbe20143d9885111f11f06044808b03a20344067880f122221443e047d59b9e022404581d101a2033c3ea880f12221f0446088519baa1a34092866b11151f566e780890116074401f80d1019e19643ea868f0f72241445e880b1baa1a3433581251bc91f5601f8665113600fc332808901160744428885b0d1a375433587d510f221d2445c6911bc921e66e780d10112022c4418845024a217c81c8de490eb1fbc1f787f28fab00fc044808b03a2181442d8dd50d1a19ac9c1803f1b9e268490b87d490bf023c046808b07da1ae42df485b9b9e4b1a428c03f0cca022404581d10f4e18146ea8851069e37546e7938310b60af473988be90b7373c73987d490a320349c182bd0f91210e01f88c10cbe22e2417c2bd105d20fe42382bd115520be0478089011a022c04c8d931aaa132c0c5885a903b23b46f14795807e222c32e866311d63464472468d811e02240458d6f0d1a39c40dc8d5e8ef3091c63646ab8d1a375406880cf0112022c3358de506f2091c99986948d1b023c044808b1ade3782343c48314a50e3608d83f506ea0d3c1bc88570d560e322d3c6cb007d109601f880f0cca1fda1c6c03f10a2197c42f433d807e198c32a889685d7034434342bb857a4b7215bd21514a500fe01f802904d9097e19f86a481431024474403f807e4c1c0508c59056d028615b83f1019e0334218842b056e00fc1fe82bb260e1fa448783f110ca0344067808d0812245434a82bd18e100fe15d82b707e2033c066802705220bac212803f10ca210c42b83cb0ef24b5201fc2b705d60aec01f806f04be21f4050887485d70fc41c6425f8576033c0138291056e0fc401f806f019a022c218842505d6028441f8355080e1a341e4883f019e033415b83f10862109415d802705224a9c01f806f011e022c1568e4704ce240c2fd85a711ba1ab429b85be8143033c06683f1084a009c14880d1011e023404583cb055a0cf412f868d0da631a42f086951be602847a285a503261f5a175c0cf019a0adc1f88431084a0aec0138291007e01bc48788350796101c15682eb04be1f7c15e890485770adc15d8493879619f219ec77908262072175c089011a363c01a80e3011e02347c091fb1efd0aee01f806f056e0aec1f883fd107e219441787e885770fc443283b705120ff415782ad0fd20c9412393bf12290ade01f806f01a2033c175833d056e21f415d87950512124c8b0864a8f2b00fc17582bb0fd20adc43e83ef10ca243c3ca923d122a19dc437c5ff07b91e5601f82eb121e0aec3f482b710fa0fbc4328919122a1dfe2ff867907bb0af433842bb807e0bac15b83f910f90ade01f82eb102a022404682b705760fcc19f886f10c90aee19e803f00de005c01382bb0d820a2497c826f26390aee01f82eb0fd20adc19e808d121e1e5415d83dd122a1dfc43282bd0d4602823cac03f05d6005c0138903227a09bc48a803f05d61fa419e808d0efe219415e8efd0c5e4b723bfc08d011621e21eec03f05d6243c3f48431067a184448a82bb064a0a641ee82bd120e21921eec2b70d2e00fc04682e305de12ec7b842ef806a199c81b877f0df90aee01f82eb121e24542ff82b708620cf44df8865057a4bbc4ff42b788620cf401f82eb00be01bc06880cf0186023c044808d011624641ee87e906920ca4249890f122a1a3c33c8fb51f663db47488da1012613f422a82bd056e0aec071803505de219472283a51251124e00b80270d820a2497c911487bb00fc1758919067a124c4818653121e0a2436089ed07ba101488943dd807e0bac1f983dd10c9124e13193330f290f7640a8089011a10d48808325048e0be219ec3dd007e0bac2d1887d067a246440a883f01120234249840d086a0ca43f4929305f1124e06780c307e60d221eec03f05d6168c43e833d123220fc06780cd10ca109420383dd2156101c40a808b11e2124c74748f181120234194886f0fd10f7601f82eb0b46)))) (q (q (ReplayFast.packedGroup 6 0x2d48fd88d3807222ca2a5c06b07461aec8a681132096152a467c45309a1232e14e8d369183130425784571a7522fe01f86330c6234f48c78d4684a7094c377c0f71849094e11782470c8634f46a2862d01c2032c01c84bb00e647ec37a8d3f01fa1bbc69a82d904a631bc22c84f309bd22f62f182109173432c03948b79a7e125469e4441888232ba45ac4bb1a8922ce69b82951a5d22ae4158d2e914b0f5c0d881a691470764180870891230594448815d82ba34da0b2c1651a6d227617f83051a6a4574699489b8a1e389a448c14d029e224407b82e49123053c034838b1a821fdc6128185073a0e7c1cb8d31112234f444bd1d704d9224605b80bf09f612e427e85051a7e351c04780df063a34cc118882904e9222e69b839d1a61221e8a6926c910734a40b18d4090f318cc6a24875a376260a0b9c1731a6d21b669a8869854a34da42fc2d90661216e1ce8d3690af115467087750aee15b48778d291a82499425d816318491196289846487330e6469b4851a0f634f2425c08519b9212613d90e521ae000469148478c6a1414877874309460044124484582f234da421ca611a7520fe03380f7106b46ec418c03f1a891446288806d0c6249d46998231190e421c86b82d90de634bc8d584f31a7647cc612882b854634da414d0d722c9209e2f985de904b01e46124819a29e34a2406c2951a6d202e69b880582c2059461284b91a811ff62828d4723764b4429391e48ff71fec0ae8d2c8ff707549318d2a8ff3092469e47f782c234da3f7c757041f10cc0ec820e8fd70d1407b82b08fbf355c6ec47d79dd62d8a3eac7d5153e104c57847d5881a102454847d3954210342048a928fa31114158458fa6ee163c20485a7081a4da22c7ca990b1e1f3e54e841315dd1f26074820a8f732d244b4812514751ece22892648f5f22d460b47ad81c64aba3d1c04f02891e7e02b81448f37077486d8737239e06423cac1f302311aae0a581188d1b08642fb45a78812103454745a38c2e2dea21ec40d272d1096989838886db041438186ff0e0a1c7c392873721b245040c7433d8b3a175a15cc8550915064e00d8095805e124201fc33d012a00fc3628015084a064c00b82b904ce0f2483093330c4a11a421e86b70712046c09f80d70a461e548388f1f040e1eb215cc2b9007e0cf404a86c50d0e148c87042b9812a00fc21280d1019e168c15c8695087a1a941928435081a209432e88348573168c01f8425067a02543628015100a4914234836d05721f243cd925f0ff10db600b8029248a1234999824701a2009401392a706da129c2d386b10d1a40ec33b86ab12f20de2355c7eb25721fba346c2930c821a922d3c60525f21aec14a82970abe15740c045a3867a00a476b803f084a0cf404a86c5002a20140c980d1019e023404586950d4a0c9421e8435080a24a42d1865d0d5624122d1c409108910f6676803e884b168c04a833d247a034406780290d2a0a2436084a725f10cf601f84250cc6169c3e98425087a00fc3318869002e009c2d3868d06de09bc212824d007e198c04a8343067a3d6c8a288248d1b10f401f84250cc621a41fb87f6899b0d0c158443d802e009c2d3868d04de00fc0c984250cc61954047808d067a1f4c3fb8933049a226c412837306f238241e1828906a20d4c0218ef31df23c3418284cd08791a361f8803f0b4e109433180d100520cf43e9884511360af496e900f0cee2094144903a8b4f00fc21286630b4e0ff43fb45a7807e109433180950112023419f82f907e6091c8808844884b00fc1288890871b102488b4095812a20c441442e5830a477c0be42b9819e0334046808b085a0fb41a58df52665087e14482ae812b00fc15c8095113a1a344608193007e19742c8890911fe181493840958b4e00fc33282e5071a02541f78844812b00fc3328659084a091c0c983d7057a02549df83250d3219c4354929f07c210140c5821f0f4d0e3601f86650b4e0b9432c80cf01860d244348329071a1fec9df8247084b4ccc44b42e585ca00fa1c6c03f0326109421d81ff0cb21994346808901161e7c1c681d08f3f0344067808f004a005c04681450f3e1a3c45e87b9024a37f23cfc6050f4e188c44184691f591aae3ef87b91016215c0c593bc8d1b1a1c06880c30a5d169e01f85a7113a19647df88968b4f00fc32e86651f7e2422172c6650fa50ae648886651135064e0c98dcf1019064e2d383fd0b4e0fc43ea81930f9e1f420c9c7d5007e169c34683ff05ca0c940c9879f079200fc355885b01320ae2355c3f1114622ac423883f277e403c12388272466046c79042b987e20f2406780cd011e022c171842b0b7a16fc88885c30d621ae435586e10dba0eb4204828905721ecc19e46ab906e0af440c41938b4e1a341f883ff05ca0c9445287af0132064c17142e58faa169c1f8803f011e022c3cf87cf05ca1ebc35587a28f9f023c04587d70d561f3a3cfd21710d90b963ea868d0b4e0fc406780cd011e022c172842b0b7a170c3fe80990f3e1b8436e840925ce13b23cfc089011a363c6c584330f3d1ff695588468f3f02240468cab1ac50b9634688a50132169c1f8884b011202340c9900f05ca20ac12383b90f3d1fee1f888448f83101c94f47b387e2346442b46aba55a16f2346c68d0f661aaa346c80f0d1a1f0446747d587ee) (ReplayFast.packedGroup 6 0x216c6a1875b0e8a00ac07d89551a5a34d421983330d2e1a4c3168c871009216e2818d3d0c724ba20fbc01f004a0084070910482c3007c01280211a8e058407080df0a1a07da402d2f31a6505866a3885b02c207de36d8d4282c322cc01691b31a7a34dc31e8d310c6a018c0878d2b0106094c0ef870d0dee43bc0b0880503ee3092459c5050a0222da42dc62d1a8e043c69581df0c7a34c4129802b25e634cc4258857805a1bae282826d1a7918f642d8113022200ac14886eb1a7a18f432286ba8dd7044c088802b052218ec6a3862d021e34ac37588cb184a141407f802b0a12143469f8d431a8a11542d284bb0946215c3b48d330e4e1bbe68683d705a91bae00f80250042037c3778025003e008406f80e10226044401582910c76351c282862d021e34ac0418253116622d437548b3804a007c01080df10d30754347c0fb1a59118e01085771a8615c4231464381ee309425d807884a721a41298d47060623da129c50f10d20bec00f80250056008406f864305aa34cc17e8d350d1e094c459468f868a1a3a321c02505f6007c434802d00323a3432186950c7718ec9ad464390d20bec01081130a9234a434a86431a7a15dc44ec5e11a85220e1f9859707d921a6698801f108b0c346a380210a1e227241fc1e503b634a43fbc15d1a5919461b2865113d51c6e69e81891a8615b42bb888286130c5c88240078e92435c3b786f30946001c03b42c586120b120c4c50d00420624231ce271a81062607b850d08c634f40b98d2d00ce00846a2803f096e037c4348d3501da1c6c41f8321063a34e46988d3303b210cc3198c870e8a1d0c39b8759042206242f186970a651c6e6a28d3d1a8e18bc69a806701ee008401f80df05f61c6c9b38297050e34cc17c8d2f05b2278238dcd451a7a351c317850502e634b469a80ed1a6220ac00682a903ae1bee0b08d2888c7351423187f71a51118e8d384571a76117c37d8d41097a4bb42318173028e05fc15183d518de189c5d0858516f51bee27c91e083ef01cc00384a28043008469a81f710d23092010c1f7184a351406d80c711a614cc2f186fb0d32351c38d80211a620bfc69b80211a62036c06c82a31a5e08b413b862d0d251c6e0b98d2d01da074c3a28737108a08446a084331a6e34e40b081fb0e3634a2469c6970df7008469881f7184a35144158d2f045a0c9415481731a5a05e40b08d411a521bec3ac8ce71a7207ec38dc56f1a851bee0108d3105fe036c3a182770c5a18cc197c4ad1a7907de6a280211a6207dc0748d2d03d607a40f68d291a5634e41c789051a3a1c8c83f800521821be4548862d240508ae351853283ef08ac0108d3103a607dc69e8633097600341858a9d1a7107de83d8d3f010e0084698832f1a8608ac0e980db11d6351c0fb807511d907de04380211a62018c0e980db018e1bcc37c86f70e361c9494b87371a9a0c1417f8d391a6a07b40fb81f313fe1a8c6968d291a5614cc93985a50bc6065480782108457036c06380b7065e350c28184ff1a7a34fc22f822b098234ec27992511faa14ba115c0b7065e350c2818d3d04564592197c0211a62074c0fc81fb1a5243a469c422ba1ae1c9405f80211a620cbc3168c8704ee09ec699822b001e1bec694838f1a7207ec6a184ff11e11bee0e980db01b207c40fc8d2b1a8613fc69f845f05aa172e27283d723810cbe05b80211a62074c2e58d39065e350c0fc90e91a51172e0fd8d43065f13fc24a8d3e804323dc01080eb81da03ac69681731849008606c8d37053a0a546128d2f15261bec3ae80211a720cbc69481eb1a5a30bc3ab8d3305ae4b62197cd37053a008469c8301184a2a4c37d875d120e350c37b805f12120a5469789110e4a1c6c46988ff1a8e34b42e5832f0aee0b6469e90531a65008648481f7153a34a469e88d31a8e008465945cb83a607ac0f481ed120a34a469592731a72102c2038083032a172c3864a9d83ee07ec4c18d2892231bcc549891091f30c0c47c4a939a8a23dc06d80eb23e601e469d84bb233634f2484c80d12112a4603b84c1097634ec2548d3c921334bc48488f6920b07ac0f489049213232c6128039071603ac8b386f30e3627fc69b839d1a52433448449ff83ee07cc482c9051a51241e0fd81ef120d25e628285011a7a23c683d8d3e91a7234c0f688f11a5924464658c2491a7232c4698083121334ac0f4890791fe34b2469cc251a720c3c47f8d2d03d207bc6958d430a0e241c01c8d2f0526234c0758d34920f07bc6a18507061e01840e990dd01d623de47d8d3491e3232c0fd8d430a0e07cc69581d301b6309407488f711e123fe47d88fe920b436469548ff81b234d46128d3908660c04074880d1a5e3a0416b82d925b234ca47dc2991a6d23e634c833291a7020c0e988d3226d23c62bb88f11a7923de06d80c701a60c2418783031a6634e469a92b303ee0a640bd48f1810644dc01d88eda33634ea475c05f061a18c445fd0bd10eb1c240028d228a2301b401f80df24ea0bec18f83151a6634c469a8231117e09dc07587490ec246c433585111a7d008611d8d33046634bc013802111d6190c12988751a7923ae01792e91a7a15dc2b88d431a82226e0fd889a91cb03f469a48d585f601ac01f88d50c5a411c1488d3300560bf469a88d71a5215dc07e91bb1a85235e0fb815291ab)) (q (ReplayFast.packedGroup 6 0x34d4075800d1a52018418f8d3903c61c4c3bd83211a8e03740ca8d43018234ac2888d3d0ae235042f8846320ea34fc2d08ce088c7144c9f0442f832a350c19980c11a56144469e800d1a520184129801f004a00848fc850d1a5a037c0eb85711a8217bc2ec85b51a7e021c38486f30c863512199c01f004a008407090c285ab0fac6dd4161818234ac016802b010a021c69981611a7d06560068d290a2215dc69e41618a2a0b540d284e48183144469e800d1a52260c2318d39004a0ccc00f86eb018200340c38f5d0a2234f40b084fd1a7e1ff4326416188c634e401283331a6a058400f802101d61bbc06f800d1a520774041806104a603fc38587270e5a0e2c21783d7032a168499e472d81060304698800d1a5207741998d3501d61bac316825321c9118e1998d35018234c40068d29071e118a199c3331a8e007c0128021062e458c377c3330a1e351a375c3331a8e143c01083331a8e34d40b08025003e4b9406f446382c203ac0608d310e5a0034694801f004a008427d80df01ee03ec61287851a59058607583331a8e0304698800d1a5207742888d3d04a603fc01080dd06460c7469c8d33071e0f640b0872d032a140c2d0889c86670304698800d1a5207742888d3d04a618d4282833308c634d407586ef071e1bac69c4463866603742888d3d018234c40068d2903ba03fc0108311062a34cc69c83d9071e15dc2b88cdf1a8635043a087270f860652199c4630a2234f428280c11a62003469481dd01060184129871121821d6c69a8333049221d4612475b801a34a40608d311a6e144469e850503ba094c04180610e22430431a829f25e234ba377c5111a7a14140068d2903ba094c04180c11a6218d487244638a2234f40068d29003e009401080e101be14344c140c18a2234f40068d29003e009401080c101d634d41898955130503060c384630dde003469481dd0106144469e82530182351c69b829d1a8a3094317913e8183020c0068d2903ba094c030818708c61bbc060907f01fe00ac190829107160522377c5111a7a003400f80250056008427d85050a06351c6a183210522037c1b381190a924cf2231c187001a1444377800d1a52144469e850f08c51cb60068d290106077407f825316d51bbe7ae8bb30c8e1ad408c46eb862a0c6c69a8d3301d6212a31ec8cb1a61172e0068d29003e009401091bd01fa34e48ab838f1a611446285802d094d09d6010878683ef23ec69841618e521d0c1188113871e09d2006c02d03ee351c089875b001a07dc6a383211a620c74699823104a6058443c827682c300340fb8d47064234c4031810f1a560c8c69c831d1a660f6418b8d3501d6058406e808304a603fc01687410e861c9c475870c822700340fb8d47064234c418e8d3304620c5c69a80eb064634e406e810f1a56044c08882530c5a18e469e88ed0e5a09da0fbc00d03ee34d418883131a6634c428887410b9618b464345cb8a221d0400681f71a6a0c4c69883111a6608c43fc800d01ba00b42574511821e34ac00681f71a6a0c5469c83111a660f641898d310462058406e825301fe00b48758727058e065433588d283ef144469e81f71a62003406e802d050e12ba288c1f71a621444612805f021e34ac006831f1a7203ac0b0808304a61414388875d0b9610cc3fb45cb81d623e46a24511821e34ac00681f71a620c7c69c83191a660f6469c81731a5a10cc075874b052e34ba199c0eb0c6a4c3c45541f7805a1bac075816100c6043c695808304a61c3400680dd005a129c69e880b108d058600680dd0192043c6958253003e009405980bd03c207540ef8d431a5a34e48dd8173063e351c6128d3102c234f445a8c9682c300842888d44801b007c012802103ee037c34787fb1a8e215c0878d2b03aa003469e83331a7e0584316849482c318f46988063021e34ac0418253004a007c01081f701be038406090db066634fc0b08d3901fe00b4872838b0b9610ba006c7fb1a8e009400f802103ee037c070863d1a62043c69582530c6a141400643338dde34f43fd8d470a021314012801f004207dc06f80e102c234e431e8d31021e34ac089825301fe00b4257862d06664d4c6a146ef8ff6351c31e8d310c6a1bba3fdc025003e00840fb80df02c234e40898111005a4ea4348862d0c7234f43778d3f0a4e137a377c025003e00840fb80df01c218f4698810f1a56094c27e800d90d2202c006433380c6020c0f090e501820e2c86d842f07ae34320fbc33303ee34cc27d80cb02c234e431e8d31021e34ac12980250a1644942868d3d1a8e350c31a81e110950cce285850d1a7a350c1998c2501d234b40af856d1a810cce285871a83ef058469c81f71a6e0e6c3fd41f78a12043c695808304a613ec31e8d3100c6030486d81f71a8e1c3487780ff005634fc16a83d71a1a350c28b8d3d0c6a115440584a283ef03fc015851b0a2a350c3778d3e82c3043c69580ff0056058419990db03ee146c28a885b1a8507de19990db02c207dc0878d2b0c7a34c40898111005622dc31686391a7a2014476c1df04a603fc01683d9109623ae0ca84fd11a716842728d3e916f1a540b048b38b42178242dcd3f1a1a0f64402475ba5d234f2349c5290bbd0cce0168111022605840878d2b03be020c129863d1a62018c0fb80c1004a007c01084fb01be) (q (ReplayFast.packedGroup 6 0x3401080fb01fa34b469a90d908663f8c69588a50f9102de006802102a6222c05b8d3d10f203ac69a82ff02e6309405b8d3d001a00840a98891000e038440586e481d703f400340b782ca0034010815311220e2c00380e1019605cc61280fb01fa34b40c28d35073a0e6c1cf83971a6234e493e82ff03b218b4424400783ee057469e806d000e02dc69882ff02e63094075805f0042142c0c68d45007e037c18e8d33010a094c386884b0dee18b48f984a91a75094e0c6815d1a7a01b428580211a8a00fc06f832304f106360ae8d3d04fa09d469f8d4702ba34f4285802100da09ec13c92751a6619ac05b8d31046207dc00382ff001a321c3a0874921d61dcc3b082c70d0a0f5c34b852f09ce134c2d0818d04a509ee13a8d3f010e09ec0ae8d3d04fb18b4812427b83ee001c05b8d3105fe05cc61280eb00be22fa13ccd390a1600840f381d91a86209c696427582ba21420fbc15d1a7a07dc6a3850111e107de13a8d43000e02dc69882ff01d605cc61281f704f634e40ae8d3d00da20d213ac007016e34c417f80eb02e630940fb827b1a72057469e806d0042141c27f8d471a7e0c8c87141f7801a008413a415d801a00840fb80bd02ba09d6448815283ef05cc612800701d602dc69882ff10f20c246a2415d800e02dc69882ff02e6309407580211a52057431681f71a8e351428783090a06350c413801e83ef05cc6128007016e34c469482ff01d6008464b84b90aee35046a185ef0c7d057600380b71a620bfc0b98c2501d6017c0ae8d470c6a14141e688be82bb34a400380b71a6205cc61280eb0042351431984bb079a310c8968d43003e05746998829190d0576449936a816f057418c8d330642351c00380eb02e630946a28699101a34bc87b80b70cd61d6469f86f714c247cc69d415d80d600848718d3f03ee057469e41f780d6008428581f682bb01ac010815d1a8614340fbc83101bd05760358d45000e05cc6128021007e037c2878d470c5e0c0c41f9134816f0bf442f4007800e34d2008c4f30a5d001e6a281f7000e00fc01086310c66351c69e83172319001e0b98c25000e01a4035806d1a5202dc6988d3d0976057413c8833071e34e469b829f1a5e00e403986f3002209d46a34279800e05cc612806d1a7a12ec0358d3100d202dc1c582791a5e0a7c69b415d82e63094003806d1a7a12ec0358d3100d202dc4f6815d07161b041d8829f1a5e09e613c80391171057669b800702ba01b4035864b1a7a01a469482758882260a0aec173184a01ac6988069016e34e4185827a800f0ba46a3803f02e63094010827d04ea34c4325815d22b2037c6998007062a02146438d390e86435c379807902e630942608d3b235225e46a68d4284eb0ba46a3803f02e63094010915704ea34f425d85091a7e11540ca876f0dfa0a4c697803900ed09d6189803f04e909f60fb82e91a8e00fc0b98c2500420c340ae915901be34cc0038c8721ae1bcc13e8d3d0a0a0c2213ec173184a230413e415d861a00fc0b98c250042037427d815d06121e1c69e430989761b920aec173184a057405b42e9807e00840b0427d82e62092116c3030e1905ce436882b1a8a09f46a3803f00ce03dc010871b0a16037c697863d1a8a1a6417d80eb02e634b4318822d04ee421c3a182d90eb234cc673831b1a7109f66a2803f00ce03dc010871b0a16037c075832502e634b4190831d064634c46998d39086620ac69782a90dce1d2c7ef838f0df509260d383d70829004686b876704920044932427b9a52078c40c415d81d21fda05bc03f01d634d4010806f000e1e1c69e80e91a5a34a42b88d4102ee34da003cc2501d634d405b831706260c446a38d311a6618c4643815d1a7a12ec003415d984a03a4696815d1a5203ac69a83131a620c5469c838f062e351c31883111a66321c86b86f30e8a41fc0598149000601dc26091a51a75094e2148d2a832b12ec932418983b64a5a0b0c0fd061103068748d30803f13ec01085df028e3612006c021004a007c016800d1a52144469e80c11a56058427d85050a0613f46a38d431a7e16d426e90630a7e34b428e8321062e0c8c6988d351a7206243c28c2482c310bc69881951a86144469e800d1a5200842b88d4102c203ac1998d3501ba17bc2e58317062217646a38d330c6a09f4995851482c3144469e800d1a5215c46a081951a86007c012816103ae34b48fc80dd0ea105862178d310a2234f413d8d3902c20c5418d83231a6a34cc6a38085046240b20b0c4e5085e34c40b0838b04f634e42888d3d10f210bc69880c11a560034694806104a600ac42590bd1a6608b41f5909724c234bc17482d7086242dc69a41618a2234f421781611a6109ee2888d3d001a34a42178d31071e058613d86431a8e058443c8253085e4394698464384f610bc69885111a7a094c31a90e509cb06546a180c11a56007c0128021010e34fc28985b51d0d09ee0ca8d43018234ac01080dd04f6021c69f85b50bc109ee2178d31001a34a403082530e1a1d0c13d8d47063a457c699427b8a2234f4129863504f510be0ca8d43085e0c6469983211a8e021412983131a6a03ac0068d2900c20c7c69c81e30e261dec28a87090e62037401084e51a5a10cc0f188bd0bb114560608d2b0a2234f42d085b519c234fa272c42f063234cc04282530626) (ReplayFast.packedGroup 6 0x10044ae83fd128220a69d59332901b100440489890a720ff44a083f312ba0d3c40686ac904f25fc4c989231359203620085fd13592026200880907fa25041f9895d069e26b4406928513261504412c599205e159240cc1870b7e1f6c2898c9a901b17f42ff89a51f7e26aa405c36722ed202620083f912d226741f98ee912b90f1e19f86a50802098c1e38e36900b005c77a47fd8316442a3fdc263067e18ac35283c7837a39441e347f981120be23fbcd690f8d1f96016801d02891f263e4894284c3095413080308f9310243e447d1a11e1e7a3e4c41312891f0e89093488f67302c5028c0e8f53266c3144789883220e2183c30b060e3c923c3ce1d181d1e160d98e548efb1024884476fa1fa268a088c11111ad1d8635b86b30d724a746dd90270c911d6e29e875a8af314f42bc475b8b9a15e23acc131027a00c2161c1d50585007e07d801e8e9b07546254223879e088a17fc03b05fd1d2e26c91268e93089c71e471f80561c7a38dc6b50e35188627e930a845703f4115400781fa001a11cc2390c411d1e01a90368e8b1424404474383664d323a0c3bf12711cb6040874c835f07c40d7472386ce4e3a390c6bd0c911c7e00c93a48e37151c9e4436586ca27aa389c45708c215a237ec5c917091bee3e882ae8ddf015484e42c381ca0b0a10bc21708991bae16d8eb48dcf0fd420093c28023142400846e581ce30fa347c1f324e91a162da90788c9b0c74908464381ce439c04d463d89661eca30dc6af0d6e09da2ecc457091d145632a8ba28a23166c84f442f885e29cc288842f14e6172428a45cb8b92311a28ec6bd26660a5497c4515885e179c53945118b0e2922272cfe702a5137696b91b90ac9134e2cc921c88cf181491844638d7a18149998c0114b9110e33f869a888322545309222803f143c00f442f884a2a141288a48884b16746324415a3324912107c0ed041d025604a826e87d70fac610868118450fae33d867f183d0f2e040805f01c64c92115c50f04550b9e04c82e6878f0be41f99026873f17d48a1439d873a26c41cf877d13790ee61a78376873f1afc08d83c70dae15fc2cd90a513b10e7609f811b13b20f2c36c857f21490e6e79283d91e610c7e18f829087330a4c35243978bca10da1c9d3df0c350e3e239855a86671a04998432f80661922107c20f19cd0c6e0eb820c8633161c53441a7834e06b40fa85b8861300ac017917112ce1242078c0f1015d0bfe25f8d2521f64cea174c1030e2d0b5627f927e80ff021c03f42c7818603341144223844642b213ec3c9027e159435c85430a8a109213dc35d27764c8213cc1090351013e02780aa84ef475c2554275a7121aea001c00312160924331865d1829092648582491839094e2ea939e8493184448593468477010407281b524f60642116c46709c507de2a18e20831b053c1b18faa82e712142b4416586ba0ee409d838882bb142427a84e0822717245f640eb8b922fba070c36327a9031604082fd05b642d2060c305109502fe07e906a81730e4c2b786e0814f11a426280a6816f07ec2ef407989f201c607a80a880671adc35783ac803f0c8c946400d81da08b2005c38f0f121c84901400983e64f4a003c3170d460d22002c4f5192a2342001c8731a0e22c45d640018002001469880031a720c0447b4003800a34c447d8009071600146988173184a000405f800701c234d418182fd0006351c6998d3d1a8a411c46a862d1a7e47bc4214009800a34c405b8d2902e63094000800701c200340758d3505fa0c040018d331a7234f46a2823b097601e400486f3230e34aa004d28f0802425a002c001000e0314422400380020c0469c82fd1a660c0c6a382ff1a620e648294001800e03ec00080031a7e00144284003816e34a40b984ff0005001605b8d29000e05cc28180fb0007007c6a14001817200240008d31000a03ac69a80b71a52001c0708173184a017c86e8033000600ec01c8b6b1a7634bc1c5815c800b02140418d3305aa34aa000c009016e34a400380e102e6309402f800b0862000437986f900e21cdc69681d70f921c2404181be8003001c0708173184a459c05c8001000901c62218d368017002405b8d29000e002c03880048173001c05b8d2900e3075c3474005800e03840658173184a017c384870d21ba1bcc3a1800500f209dc24e862d065d002e05b8d29000e03840b98c25010a020c05c8d331a561f948674009816e34a400380e102e6309469c81e3018223dc00380e102e6309405b8d291a72078c0608009016e34a469c81e302e6309402f800701c2002c38486f300e234ec0898033007234bc0aec233000e032406280c302e6309400682910c5a00c477f84571a7e34f489a8d44822702dc6948d3903c605cc612805f000e038400590dc80e305cc612803b02b9002e69c80b71a52000400580711a5e057437990d702262034698415d800e03840b99167184901c60038d390d1e05cc61280831a56021c69f8001016e34a40f1800701c200342198071227606c437c87a90e6e350c2e482108013002469c40218be2118a004c00711ca05740418d2b00120e2c05b8d2903c6001c0b98c25001a008407d8d2d0866052488c872303621d1c124415d871602dc69481e3000e03840b98c2500be1c2438687310e3e02dc69481e3000e03840b98c2500be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23de5988a45017310341a680b90d95234e1f8834183162adc581827d0682234c58188f7124220ac5c748f792ee2e0c47b8ec5149923de1fe858997564b344f24475882643fa13ec18b04fa2e6458185cb156d09f60c58b3916062adc2098c3703162e8413e8b03156e0d044bb87fd08ea2e3c2c48b8288eb148c23a90908683062c5818ab717560d542098401253e27920c5c18b11ee2a7c4c7834113922ba42c487fd07ee290449983f913b52ba62098b9121fe16245c349c995fa0fdc512893307f227221a0c27d031623dc54f86cb15d215fc57e83410b8617342fb91db15f10d0636e867706820fdc612498f931e062c47b896f07ee24c41fc8933123d2ba620992bd18ed2a7e47b818b131e1b2c54f8ae906aa104c05c4ae995ee3b141fb8a2492af089c91048f783162abc54483f714360fe4617418b931e10f461f8c4311ee1b2c4ab904315d24af421b82072216061c0c587db17092ba64b692a90bca1b824abcae912ae0d1c57d48f7988610f4365857f188a23dc4af92bd0bee476c3fe8b2c91ef15fc47b92a8988b2bc45744c43887a2a244a38a9718860d1c5564c438d9615fc47b8e54987f1b2c61f8b78934f269c4b54c3f887a4d5c61bc57f15e310dc47bc1ff11ed263e1fd843d15e2263c365857f0272491c5c6c6e10dfb173437e4af1a1c2263e21e86cb0afe088447bd2bd0bed09f647b827d156e2c0c4c789770ffa2e3c2c4c4130dc2170c2c49194931f09f447b8b03156e263c5c793b911a5263e13e8b03156e248620991168b13061c3ed427d91ee09f42c486c911d630dc49087c31c62197c3fe898f171920ae2a0882a92431b244758c370b1209f447b8a4512de1ff44c78b86905731dc2cc882b0b7e460449045898d9223ac61b88f70b122bc432f84132772445c5c6458991ee1b2c5508589172109f6364803f11ee1b2c2bf827c91cb2abc47286c891ef23dc5d68ab71606104c4748baa91ef1b249d885850d924ec44758c3f11ee30da61fcc3708262e7c4748236986f23945574a9f953e25aa21ec43d152e10f42098ae8986b4a7416945b18b6248f2619c541263530c6523893313c130be73289bc8b5b132c29e818b0b5930b68808b02984f451454b4c25a21a28944e48aff12664c6c0fb8a88981b42a45214c01a1522e4a5f6c59904f92dae08c8b3d82e600c21bdc37b110d2bce2cc822895e3197c8548b9695df241c1418a5c91d723ac58141f78d6a07da550d3cf09a604e42cc82210ad617dc02984f70b6601aa54fc58512ed0e8e07980ae80bb01741d1489180ba224242bc05d10ad22f602e88bc90eb017443a487380ba21ca2b3c05d0acd1bbe02e86ee84c30174130475980ba1d6200fc05d003d1a3e02e868e94170174505427d80ba09f2184c05d06111dae02e876a84eb017413a427b80ba09ea54ec05d21c5221e02e888682c301740b04a9380ba4e62548c05d2449256e02e895a950b01749d14a7380ba4daa524c05d1d3d117602e845c843b017410e49ff80ba3bfa4f5c05d2711260e02e937e92f70174989497980ba3a324b3c05d12cd1ed602e87b492ab0174959494580ba45624a1c05d251524e602e927481f3017407c491180ba4822485c05d2375242602e91bc8677017419d425d80ba097206fc05d01bd00c602e8030920f017482549058d962e8247fc8c71e4123ee09290a491f306ac2de48f78a720d5406986c691e34e4c58148ed849a0e4a475cafd0cbe2c02472cab50cbe2ada46ccb370cbe2ce244fcb8308ea2e82444c931049a25ba034c3f508022722033c47d0ac5017602e806707a2019c034903c910317fc778486788a211e2033c89f243e01741e78067111101a62ce806780ba01a40338227030520862d081908feb1ae42b44613a0223d24319900081ab101c9b0900e80d732b40e8405d80d60f0c035861300ba208406a805d104225ec433461387921fd206ad2931939034e309855480db076c106406b80da034c06a806900d60eac20281ff086e219a06ac89f00d2019c90f818281a7035402e882100d2019c0c0888100da227c06986ca9103046c09f8f030fe90356036921f113d034e2c58585110101b691580d501a610b403688669127428c727406d80da01ac02e8821081a236436986bd25aa224a46cc06b00d2392a46bc541209923565cc86611821234e2e58b988da30fac80845118d7e1442313c6d10d5e189a468d011200a19ac7c348cb8b361eda119c60904661892460c5890b0a27ca45fcb270cc22c0a11bc237183641dc61148bd811639e245cc5c90b9a299245bcdad03723b7a45acbf70b8e30122a5d33309210e8e1d188750a9522ae2e68992914b03341f8842a913b021404080871b25224682585689117019428290f08acf1d642b348798a7a2cf243ac6bb10e715242a3803090db127416040cb8196031c2ef486990d207740eb81e31cd521a643481d503be38d2434ce2f1c51217e46c83ec90b73d7c6064857811a323a428c0c701b614ca425c023244521268108f8d0cd6406a423c1db03ca38e2031c06100c6390a422c12d03a1210e7f693711e7920fe0f58152906b00dc07491669067021417e870c906303f4299482b8b661efc2b2480d8d661adc3244809880220244c4853907fa25041f9895d069e20344d586ad0bfe26b2406c401105620344d2482b87e6) (ReplayFast.packedGroup 6 0xa3449849e38cba19644f14a8193b219744fb495b8c0a4be422b8a5c9263120449848e791ce196476548e794961974540418d848e18aa02ec05d190206344ad84811dae19643328ba311ce3bbc3d590b90b862e4c5c485990881256e0c68c8100ba1964332803f248a239c3d5862b172609a412c859912b531ee0c393bc82333144315813302312e96303862280bb017463d83571902063401f83c3174a19745d48681190a122424084a90f563f6c5cb86331e7e0a045204c8580ba2e9432e8ba90d0232040c6803f0c5609a412c89070f56416c5cb4ba580ba31ec1288ba49903485c64086650cb231ec5be4c8180ba31ec90b8be10cba2e0263fc8730b7131ee02e818d007e1b041448bb925f247940cb851901be0c5c360828925f2181401f83c306ce0aa463ccc6d08ae188a638c03f18df4ccc636c9b904d200c2520c9070ddd28f63038609026924c6302848914811bbe3ac8e5e80bb063402e8da3177e00fc4dc89070dde487c2b246ef807e1d6220ac9b1147a497c49841199b4600fc31186b50d5e1bba02ec18d00ba1b1400a84150a4631b408c86a50cee148434a93a901b20a14637908f210a477c157815b247131be31186b70d5e444a08cc521031a09a408c803f05260a8414f8a0b18de188c3e88c6a98df1adc3578a9102a20ec2636c18d00ba1054291862b01ae013463686a5055614849b64c6d831a0ce41a2862b00ba1b1400a852301ae013408c87d1007e148406f83c318d7053c63344158d8249143028289082a11fc52e4c67843205ea622ca29081228ca211c14f08460eaa1cac14f07550a3e3608689051e192208cc9b9007e0edc1ae826720c218941c48607026a3dd202ec18d13720e5402e86c5002a00fc1e18c4518c2368c5df89070eb2260c018814d0232487c0bf818100fa35d2630c6c521c1316e5c9923b16f931662c890c898ab00fc1ae845c988b0d0c617d13324792dc692890a68acf368c01f86230d6a18242b34b5f89122a42550c03f12092436241890d26f524160188a91083b11fc3114395831a1b148708381807e09ee6d1848318a2188c30487588447149c28f80de80bb1b140c68015248a4ccc11180590c0a1b0401f805d1b4629741468a4080bb016430286c1007e45c424692350b3e115c97c829722520e0402e83950301088e0c6821fa48a181423f8e20831b0634617841d0446087c13d83c30b32217c5af8523120a0fcc550865d15fa102457849058d8a2a8432e8b7112de277c04c8905188a312e8128c391b493116317856d0db92a861288b9a831b1074617818d10bf0fd4550418d84f6087c111841d185e148c3318655007e0f0c2cc8bed166625c45b98a4715e210142048aff06c60fcc4f080992636493435885450a820acc0c6885e985f30bc622865d242e2dea622c21f185e2e6c5068bd896bf2d7c32e8b30985f087c32a86631803485c5be48f78bfe0d3c36586ad06ea15fc29b932e883f198c730441d883a42a420f865d17211d0610384c98b9217aa20fc41d043e42a45ff441d843e19543318c00844709ec11184c9083a107c01f923d0a1e23da111cc2f04f60efc11183f70992107420f83f9068600fc287801f01be03dc3f582af074a0a040bd813d04dd132661784c904f5088e617827b0d8a0d0c2cf84c9083a1d041df803f0a1e037c11180f7229113261a18741077e113462293a706421322622c03f14921132621c5cd17d530fe3ed8513170930de0aa83aa859b00bc1664c2fa47a09ea612c52d228603f42264b87a48636a43ed4b858a822be641c81090b7d0cee01f833b273a037a54fc5410d7529064838a92946b03a48f744218842108c06f41438a8e152426f911d0b7904d60a1813493df276c2b2856308fa1d624edc543120e1d64242856a8c171834305493d8bbe23fe0fa85be8c171ad430587590ac9123e35a860b11d6123c2b148f78a52037a475ce690ac91bbe377856891a701648a3483ba65228d210fc27b05121b0410f84050dbe19dc324864b0c1609b2406c4c524451f0e2a0893c843f0f0c14486c1007e444c41d83ab101a14640a7868901be282c03e821e865f07ec06f427b8d8a000c197827b0d8a0f0c14486c106ce00fc3e1835d02ca1dac47b476f821206b2197c76f04f6197c197866305121b0401f83c306ce3b245c0859903ee397c2b1813d0ed6388422b93b68edf0cbc13d86630ede276c469476f84f6197c3b7432f84f6195432f832f21523022197c27b0cbe198c5cb828907860cba069c53901a504d609a803084f709ec52048d98b56061c441427b953e2be420b866513de1b144b788eb04f62e1c415c53d0b9a4b3a13dc9ef11b20a2420b803f0e3620ac13d88ff27612be6360866513de2cc414483c315f22e1c2e692ab15fa4bac6354af985121c6c332896f0d8200fc1e1836704f6291476486cb16f615fc44a924706ca015c4ff8759235a20e213dc6c105120f0c1b3816504f52ba620286e086cf0d9c7b249ef93de2a7e362800293df27bc520c251173d27be46c8665242e2dec4edc1f709a50cbe360910f0f5619dc202832e927b24f48c84417882e0ef44f749c9868e2cc246cd0a911b1263e33d87aa91ef4edc8eb8e2091cb0534018416584ca059246ccb910cca300a469d217276102e605c83ef068102e647288d30d9223dc46c80b90f85)) (q (ReplayFast.packedGroup 6 0x1e6e1ea817e80ff019403f40c581ce0312082c1050f350db60ef836c918301048e5430980360c22451c0ed11451fbe07687ee8ddb021c37648a591824e1a41dcfff19fe12d47fb44df970a137c06d88f5187d1fee813864a8f9b036c5c345458d7215142a1897b07111b9604086e48cb3196456347c182ae0a9a3dec0cf114904d635c931f06be04d40b989ea8cbb062c36442c985060b2232ccbe513f64b34586465585e64972164c2c90489164e08d92428b0b089c0c2454f807e1ac48c489068a2b172462144d3834616fa22ec0230b79044e2e68112883f19543e9439786860e0615882af088a0c8435243718d12192a0c5c37107fa0dc41ff818b083e19644f1818b07020e5c1b88ba911e2117459b8dfb07e2269a22ec3f706e1107e1cb838103162764362800306e2278422e841f16e511761c0818b072e0dc4362800304ce18ac2418c0087030dc41fe837107fe19940c5865d072e284c362800306e226a4332865d07022f0c20fd25f08d241821c0c6650cba099c3158483141a2f820c5c371031600fc20a418b87020dc402e86c507e2062a1c0c41f070220ec1b8441f87020dc420f803f1b462efc4f5845c87030dc401f8381082b099c31286b708b90e061c0865d0cc60e5c5ec8bbd0b2211bc84843818a46107c1b8803f1e0e26e4550836108b90dc61b8825107020e5c47388f100ba1b1405c803f130e1ad42a1854518da18921c0c38104a20dc41cb8a470caa29145df803f1372241c6d186ef07020944606438187021004128805d07020dc420a83f5072e164c5598ab111ee2a2220ac37104a20e5c02e84d30b0a19542a7438187020f1c1c082510829134e1cb851517390e061c0837109a6164e4c386b51905159e29b856489a70dc41c08da3007e2efc4dc89070dde017412884d287030e0432a825106e201745ce854f955e0d343e68537130d0e061288371072e01745588ba313c225c41a6858507022dcc365857f06ea046c9238b890ace132c234929a870301741cb82510702161208cc4830231107e1cb87bd083d0e061c08371872e0dc42a7859311ce2bbc3e0840113b11f061cb8ec511e1164e1b884010a9e0dc43fd841580ba10522a7c371072e198c332865d0a9e30545f082630b2218ac234909117c1153e1b88397080219743318a0d0ff62f621b8c54f07ea0dc22c2cab118622e6a1b8c6cb0b2616142c9839706e223c45778ec513b10dc663085930d96153c1cb805d0a460dc45be8aa9192e19541238b7b0c560fbc06b8b2b009a4bea1b8c3711902321c762896e8b27153c1cb86650cba1b2c2c884bd0b262a045f08bd10a460fd45d8925f1309153e46c86cb0a9e16162c28a3e8a9f0e5c2a788f1134e0d345778e7313b20fec52f865913c62ea43e08b3694bf2e8c4f087c1166527664b8865912e9153e02e86c5031600541b889d915ee2aa49668b7e86e33274123862b0c4a11a42fc8d710a9e0dc435649a79642196457f48f180ba2ac432c8ab491b323641cb805d0cca19743658591097a297c5408b0b15862f845ef85231762497c4c287c107f62d0a46cc39700ba1b1446c86cb271635b482f88f1158a269c3e083fb20dd1f061a687c0934f0af43628d6d00ba417c1a689a718b64a7c73986590bfe101c5c08671136e41ba577cb7d0cb22e0246cc3970cba3164365448f848e11a43154397872e3efc24744d3a1522ab2247c05d04a20e5c20ac6c507e6062a1cbc41507fe123c1288c8f082a0e5c02e86c509a602e2247c2510d8a01746478415072e02e43028c0d0d9615fc82089870272150c2b5848915dd105664784151076105446c8251072e1b14647805d017228e424786cb0afe1e2c09f9247081a2e3212ec54504b923661fd83f708291aae1aa8e66882b09441cb8c8f0d56017436280b90d9615fc2b38251072e323c02e86c5017228e42348415191e094402e86c5072e02e424084890c0a2bbc4c346ab991e094402e86c5072e02e451c848f956626f44a38aa7013213b492f84c5099611a455592430a8216fc08d8187037d0e5e1cb933304ce0944647839714724ccc123924508d21b1400a848f0d562362247c05d091d27265c2924691b34514606448f937a251c92f8aa6872f0e5c647848f107700fc5f6448f939209441cb86cb0afe148c647805d091e20ec6448b30907701746478251072e2724365857f0a46123c644883a891f123c362818b155e26f454b8a1b26362bc429b86b10d72150c2a0840514ba2aac2e688d89393017412886c507de062a1cbc25100ba1b140c583f50d9631c464289c907e20e5a4e4cb31081a27221cbc251107632bc97e840d072d32be4ee8933148520ee4e78933107527264b789c91721321602e904098e3323c12886cb0afe321420286e10b86110437e44d389a6368c2a28c7095df00fc3588aee994f39442b481710ac5327e07a92948d5749142448da3007e26e4520419f833e1aaa512c3ef1449327672d9145128d325635282931929323e6479333048e0174128921704ce325e5549145147d32568d2864a834321cc0d085be991f0174365858b0d8a2de42bf818b07de4d5c2c28aa9191310345784b1da59a2c72643cc8112662764762891e990b0f3c01f83430d4a113410b8a849903286c4a38aaf155229ec4de4b219642197458049318c0a00fc6d1862314ba) (q (ReplayFast.packedGroup 6 0x117e02484930fea0fdc1f8865d26ee109c999849307fa0ffc09d807109f23362024c0490712142435986b720f63e92024c3fd07fe117c04784c50fea4ccc24983f10cba046c1bf80490a1203dc097852f20f621b43a5803105062e8a22fc08f0ffa0e2435986b727ba142402d89eb08be3e923fec08f098a1fd499983f709260fc432e83fd07fe046c1bf812f02761dac83d87fd10da1d2c0188283048a4f1c153486d8c9e2c349038c8f158d1ff632e9377084e31c47f78cf5164212e454c47f586be04fc1c486b91cbd1f563fa83888cc715142b44659850e0a5c06f814b18cd187e72985090a5e1d7c07b817b030a479c0a992d70bde00b4736438f8cc622fc3308ae70ffa2ff21afc3f707e20ff41af8247070e095c1338265203e187c24987d5071e230443686590aa215fc36c48c1884e0d5c5078b9b1f8e19ec460898516c121b61c7865908e62e1c36f47d5920e41a230fc3fd06be099c1f883f70cba091c13e861f15ba318433082371bae261a30fc3fd06be099c1f8825707ee407c1328387048e2244234865d26ee08dc8878c04846f187c36882368f0f2c7c15e8a108da33824590438f887a1f54545847318290d7e295901f071e0e2435b835f071e0e241a5852b203e04d43c383570d660fc41fb865d084e21b436986d0979713e442880f7153921b621e937718263b3c436478787e20fdc32e83fd09264ccc13e8add18c24ddc3308c3725821e1c5094591a6ee1f542c88e24871f0fdc1f88427071e04fc32e835717964dd45bc859f07d64ddc8054bcb871e0fc409f811b0a560fdc1ff8c9d18b211a45b3874b23a62f2a62cc52b07fa0ffc62c873f00fa326e8bc84f898b30ffc1fe813b0a5601c427c850910620ac2436c43d0faa284c545438f87ee0fc4249813f084e2de42cf933304fa046c1c747c98f9210f443687d2926b20e40d38c588f9b24d43e587cd193533666388fba99af3df478b82dd1b5d33569bb86de99a31a44668438f871e3f02669c0dd218d33460468427122a1fa4432891926ee496a665cccb1645333e808900109763402666cb790b3e3fcc6638f829997285460f92cd15c533265f3868117c5331e2398ac6998b413c95a8c1e958f2f9c5638b0e97972f2c52fcf571f21261e2398be68cb3297c4b38659244e261a660c6310c5e3d0a65fcff90c2e3c6a630cb1f15be31845084cbd8cae3f122a8c55b0aa215525e5cbcb0dc532ee06786949973187c62d4cb7862e0d22659c503018932c63258007055d2e7e2ce86c297372e6c5cf8aaf1ba22cc2657c807172132763ea8a8b087a1f4c6098473209d325e33d8be8991f11cc8e94c8780060fac1ab9020990b197464046d180061b42640c59f16f2175c9da9006871f1f545458591071d31c66388c8117b92f96331865718e236bc5e28a15013226aa52fca5f17c92f0e94f8bc298b72c7c60e8b6326ba305a590c7d50cba2c822c8d3770b222a2a54cc27d0cba31c462d92b50cc222fc5e18b6f1bf62b9a545ca9908121034545431385620c4c1564c5ba36e2f9a590cb1f15be306c1aa8c5a8f2b1e545868e1b17ae2b245e68475161d27d67f98f83164231c44fa8c8188de11cc5e04c7188e211cc5da4589956e16245814c61a59a306a62dcb1f253e284261bcc3713f931669da85d71d4e385c6da81b7222e264a3fbc2c70fed310e03e9380883f1f5420f9376987f17246054c3797ce4a7c5874c319fe633ec260900898330d5c32e937707d63f1a60ac7d50c3e304e3e986570fa9031e06c80c7069130366888597055d30063a582eb00612f8657389af17fa37ac59341e583ca3a725efd10f14112f6661b844c963b40642dd4add9432308c59392cd15cd283e5078add163a30625e1ca110cc228625dec8bf163d2e7615e895c961b26945fb8b1f0ffa2b7a3cacb0d15c9193e5ce8ae4876b1a94293851f064644943ca80de870b0ed43278cd107092ec61608c49096a356c0008bb1036a37725d8cded096a37ba5d4c2d104892e8e306864b048a0c748b44b9d935a2c943fe8bfa971317345db4b879ec63b525c2cb850c6218cc7ed4b859e6a18bc79f492f925e32ec3178cc496cf015c248492f8c6224ba186cef31b020b74792430b860a0c341858f8896432f9c2378bc6947b475451e4b0d935a2c946f58bfa958b2b1442890af0a652c26360911295ff142c418421181d208421c2c64f07092bde28685f695df17345fb4aeb8aee3f6a4facb09057a27d256dc0031fd92b1e15e89fc81d717340754ac581ba2d9a540cfdb1e7e18cc7f64a5f9d162f7a51ecbab0b062f9a509c473141b3ab430c49fb9c321a1c241935f1bee0144448825b00e1278e93487858ed62a4a3bec77d0f0a420a486c59912190976343825c93c3167c79c425d827e0972135ce190906096c135889093b70f2491f435f86c20d7c314847f090e00c24ecc46924852746343825b13b64dea43cc53910f123c6241924284bb120c47888d904ba15a24d4d0790045269e0a081331521261e5638ac326ba2a2a4c2cc191ba2304a4b3c9d1168e2d0c3bf8aea86270c4c14848f7890618aa478d2310d0e28f470c48e7893a3f62460cadd15b2220456d436b81c623020cfc36b033d02e636280b88dd7038c3754309804e0c2238fc3a112cd1076016871e8743181c20e41118742044246cc543263d) (ReplayFast.packedGroup 6 0x132c5c7427d96da4ce44ea41679b761fea09ac2830555034e2b280c58d624c9a060c7cd0f11018e999863a8093012409a80630182099c20a80170a46035a060c04900c6496409a83f707e2109c1fe83ff04fa162406080c50e7e148c245855a818b0124031925901820fdc1f881350b1209f4213902506c103061fb83f1009204d403192590b12030406283f107fe0fdc2138049026a018c92c827d07fa162432e80c10e7e059c1c4834b0a46197413e842718e2122c5908c371fee160c069416782de059c29185f718e2122c3df8daf1fe63a842c1898881830fdc1f88427009204d4031925907fe0ff42c4865d0c5a09f41bf837d083e3adc22f907b04da0d7c291802908c212941578c710a4a18e45058daf19ea3df47f88f411ff2074c071850101810dfe1fb83f1084e012409a806324b209f41ff83fd0b120dfc1c487610a460ac4192865d04fa109c638848b0a4a36bc67a8cd71c261a2c4ea81b908750dfe1bf8387055a0d7c1b0c38f08bd0d7e322889680c704d402483f707e20d7c9ba84930da61acc64e839d0712018c062c2a125761a92031c35f26ea018c1ff813507ee0fc42498c9d084e012436986b3073a0e2413286b10db215fc1b78381064a0ce41a290f306c20314248874b1719031627c8a9d018a07fc21c85ed165d03160bd91e703f216ec06243618a5a49449be8b710a1223e40d580c58dfa0d82031c3f100920d7c36986b3073a0e241fe8eb704ca0fdc1ff849326ea04d464e86d90d2e109c2c8873f0c9e0a8414b817502c6139c35292770a1e152c34a806501b218fc03184b31f76124422c874b035621a430f8f85200636d47d384fd0189018e806884700c516461f8804906be1b4c359839d07120ff475b826507ee0ffc2499375026a327436c84270d8e0e0419c8345052643cc2c8860f095212443a5833d0d46088c66781d30c2e196466081128cb33ff425d8cfc8c2f3ffc7c38cff1b6e3d1c28283050795183e22f849509f11646245919f08bf117c41d454b9c2a3b8c7278db1112647c2031cfff1f0e36dc7d48063196640321cec3f707e20ffc1fe835f09264dd409a8c9d00921b642bf842702360e1c09d816b02de1fac18982ad015200bc184904704da3f1422f839d19ae4aec2a590a516f5152e30b8cbf1e323afc654862f0a0a28d21afc3f707e20ff409a83ff0cba152c2c784270b12318413e835f0b22091c1328eb70f2a1d2c2488ccc8b230ff41f8838906963b9c61b45898b2209f22a5c13507ee0fc421385450a9610541758c848a97152c1fb83f107fa04d42a2860f04f9152e1fe83ff07ee0fc40248135070e151409d835f084e346432e8c610b12152c3a58c808b13162436f8ccd0cee4f1c352463b93720c4a307c65d18c2422c66584732341151632e937686bf151403e83f107fa01241af858f07ee04d413e85910916109c9c0865d16424f1c666454587e20d7c2c783f7026a09f424584270cba4ddc6388cf51fee130c2cf8c3086bf0ffc09a83f700920fc41fe8387027602c406b835f02de01f413e848b084e4e0432e93c726ee31c44fa8cd711490d7e2a283ff07fa04ec058813507ee0fc4213848b04fa0d7c2adc65d164231c45f28cc48a8b0e1c08d813507ee0fc421383fd1a320ab432e85890916328c9bb8c7119ea3fdc7be84c30ab62b1a09ac0490cb209d4291813484eb166c36c41358cb204fc02483f707e20ffc31d813507120a84352850f0da232ec09f86d10d860fdc1f883ff0cb204d41c482570cc6163c24288d90a8a183c13a46d1827e196433180490c760fdc1f883ff026a0e2415084f30d4a095c1fe873f090a2364273854d084e1a2432e93770fee15144bd82230aca03fc0d081750bae4ed470b8ee51a2636d209ac427026a19749bb87f68c770fdc09f858f0cb223641ff863b0d861b1c2a2813507121aec12b860e8d8f4a9c163817a8c7704fc32c866311b201241fb83f1084e0ff41ff826d0cba4ddc3fb8545026a0e2464a863b1961198e52986628cb3012409f858f07fa0ffc1f883f70cb220142a28bed0aca166c20c884d084e19743e693771269196609f83f70cc61f542b580c3019a4a9c2cc8af302f6193e1508c428c3f044c32b85148b1f099c31286b7071114964be87eb015d117e22f8cf509763fba22fc4c1096633da20fc267071f148c24543619c2e3b94753878f19f90d7e2c7841f0d8e4dda024c35f24b2012211bd3851879012602483f707e2109c60c404987e20fdc24980491a3209f2024c3f70cba124c1fe83ff07e20124123826704ca0e3c11b836108d212443a586d10c9d0d861fb83f107fe0ff42498049048e099c1c7823704ca0d8403c42378cba31c411b43618092124c1f883f70cba0d8414b907b0c9619dc66a436180920fdc1f883fd06be124c1b083ff048e099c1c784c508be14241c3861f20f61d2c292897b0cb232c222fc65d0c9e2c3411b8cc7240d0e3e1fb83f107fa0d7c249836117d908de32e9377046e306c4748c1c86c3197406780d119a101261fb849307e219749bb83fd07fe4ccc3fa804908d229841c783890d720d2c1b088390c9e2c3495a8bc317790e3e245846907fe0fc45b3874b0c9e2c3495a866117c1012699984930fea0fdc1f8865d26ee0ff41ff804908be0e2435c834b06c220e43278b0d186e4b046e4838f135d)))) (q (q (ReplayFast.packedGroup 6 0x1b04922828912b50cde3028bb905124edc28c8723066e1a42391c2890c0a1b0439193b718f23d3a16ec2dd1ed10d9e5af83668edf09bc4f487fe8ec311fc24389828d8f4e6c0c2468b935a04945f3466397c604944d54659a0ae4f6a32ac9fd024a24b2053d2b5014e19ba322cc9b0a55154623985508c772a1c3298a8280e30144038458d8b1a4242179d07b234a13e20c1c2f30559053e0a78219030518e62cd90a08c53166c8394319974e302c18c8bf88c1f183c5cc4591855a058c1d5458f8366448a2a1c5410a86163c8d683650eb1163e2a0854302e60d8c4f1428d8d82260c9d683af051a23922adc0d901b61a522a1c5410e960d943ac8b3c814b029409e848500b514966eb842e8a0302343fc41e58a020794716450183ba078472444df8b3246044e444db9b1218d46e044a59ffe18d47a34493834a00c222fd19713d110e62cc835c882b02642658dc487b317ec99143c986863d6a1ddc3cf044e166463b850d046e0ede07b852e8593183416441a1803206821d8c3d504e9019e2a18066875b23645b5436980064642164c3690591068606681a08477075411d4217879e085a1d4c9ff18fd0e3e0b8924287130f1c20143878eb2490a1bfc7d102f90d9e35a89a70ad10d86340886e86bb2724923889508b2137a153c59918ee27248a942818562035c026862a84fb0efc4a74267893a3692132c7832345097621e849d0fa5095e0fa80de8303061441f8180848b2ed404c89fc847f1cfc5e54165952221d209fd0a513f904ee0288654825f23c44fd40c7980a26941038b62818303f42964049920e397a001c3f100060fdc1e4836106ba1b0414488bb161205941b3814f0f7a10ac3b583230c91000e00183bb06c1000e1f883ff01820e1c060811b018e000c1b083fd06ba0edc21c8049027e2de41bf8415025e04ec11f8c0105020eb43578245071e149211fd0a5075104fe29180488183031c024800307ee0d841ae83b7087248cc2c7825704ca08fc249852316f204fc600887301820ec41d58339076904fe9da85e70f65031e09f800306c20edc024866308d2148c1b084390092097400183b70a0200fc6628902800710e41fb83fd04ce09f41ab836106ba0edc1fe804908720fdc001874b025e04ec22f803105a61ef43f4886510fa2464702891480071294063836104fa10e41fe83f706ba0edc3b7845f05a6316c1f583570006331475e8f99158e1b7c23983d91605031e1b0827d08720fac1fe835d076e01241fb83890e9604bc09d8c55018e00c43f4887d23b22462063c2810c12031c12282a7071f42ec322438986c2129413e811b08720ff41fb812f18aa136c357862908d2474c1c7838917d1129609f827d87ee0d841fe83b7087248cc133c24704ce0fac13e8aa50949152e45289fd1426284226dc43902ca0d741fb826718aa136c54889150fd2243c43e91dd1231136e2a58628894b2c8c58f8cdb164d10564c4925713390ea65e692bf17ad0dfe5879257163501261ff83f1009103068f38151163901261e480c1260e0122060c43906fe0f2402483fd02ca02c4060863909161b442c8812f0752091c12b8eb70ab620e42a3887320fa033c01f89150d2a21221d4c591025e046c21c80c1079201241bf86390da205941ae83f7082a0a0414284a507520ebc8f3899b10ea1aec95288c487530a1414086d10916321c08d86b107522be42ee803109b61a5431d829b0d4918ee368848b190e3f4466486a50fd6282c29682191aee060a20ac3c9009210e41bf80c10c721b442458c870b220fdc1d686b115f2177420a83ab23ce055c0a785bb054e144c50544158c761052322c1570755164621c83c900920ff41bf80c10c721b440b280b107ee48cc12382570d163adc11f855b0b2216fc41c91e707620eac31dc3392799164643987bd2271156e24a85910ab518e60b2835d04ce276c09786450c764742060c37f079201241ae813f13b6030230bcbe3093a2e0a2adcbc1134a284460b86391742026424e8d9086ff0f24024930707fa10e42ad826706fd156e21c83fd0ab60dfe363837f198a196432b89ab178a497c50a455b8ec2185c2ad90608ec304fc30b46c786fe19642388bc5178e195c5ac465986fa196230bc3c900924c1c1e480492466099c21c8617048e1b1c368cc71113d185e1e48049246610e41fe861704ce099412b8247112211a4363c59106fd1a2e0018cb90f5e494c62d4659a1722e3a322c7a90c52022c548463b8d621abc3148af922e227fa31cc787183503062a080c12485187e5f185811815185e48a87c710ca1fa4457882f11b9183e32b8c0a8b4f356c8da80008b23187470485fb183d101e20389cc84fb2dbc5b1827d16d1162650b92b51421156e02b80d68a974534629452597b62ea2280c13f2466095c46c816507fe0d741fb890712f605348bb85271aea05ec14b82a1076a0eaa11fc285047e0e62252c7bd10e610521d8c14d06ce26347ae43ad86ba0ec489883ac892700a42488a52872b4cf42f0890b072910568188fe50b750eb61ae83ad07ee48cc1f8911f0829117e14082a9018f031c9e3911f0066091221cc361083f017436444158f820ec21cec67f23b10e3e4b38b448713297c8ec89cb26ba27da1c0c5a70f9d0dfe60d8bc1182e2ebc5fb437d97561a045d34361879201221afcbab16ea) (ReplayFast.packedGroup 6 0x4de0ab8e3f02de04462b88f38820f072473d40418216010407288748083042c0208f39022238fc0b781b10bc632d42fa8ec7020e0c6a088c0410d55041e03a873480831e1c71f8041020e02f673d810b0bc612fc3a386f90e6e0b0c0aa8ec680831e1c71f81b103863b1c05e8f350962010427384e91e6e055c65a82ff1e7616d4533404180821e8c083c157196902f60e18ec701161e1c71f8107008206c408585e3087202f4273809d0e0a1cdc10681db03b23cec798851724c604441d38421026e49f48eb85b30f0902f60e18ec7011601040d8810b0bc610e4436809d0dfe1c143b88737041a02f40ed81d91e763cc428b90650d1e242c79b866d119d1e1e2b88f35021601040d885e30f0e02743828737063621d61108ec68f0f13a43c3486d89d246ac79b47a38e8e038c8e446ab82b23ce2228c10700061e8a227c1551c7d0c660278d8082170c64085816b1d8d042e18c816f196a042c79986ab089e1304228444f82163ccc21c84e7009e113c6c0445182163ccc43a845110d921d618c816f196a042c799803b01d201cc37a87390afe046c85284788d570c640b78cb501d2073c0858f33063205bc65a803b03623604227809d0e0601d637b80751e79113e21c84e709d249448e18a9d1e6d0cf6273919e8217042c18cc3191e7231945bc410b8632167c35584f302161b4c358833c8217056471f810b20510cf6227833c8d57056471f810b1e6a10e49be901c825b2e1c1ab8f3e8217015c18c9175025a1aac254860502161af45bc89e08d57000c3cf412d8d5604b418c805722ea115c63784aa90df15bc8d38f3a90db3cd42298787a0f63cda18cc4390632467c9be8f351e761e1c426c57702b238fa3c3cf3b1e6a1c6e2b68f388dab1d8479a444f91fe18fa18cc44f06323cd48d28563112a1ac436a871b21021e1a38dc71b1c7d1e1e3e08f3a8633113c79c87870ada0c6479d4787889e3ce43b0c5711c7d113e273816b089e3b1a3a4c4b71e791c6e79c856f0bae3cea227c54d02de158465a8f33098203a401d80730dea1ce443384791e6a113c13646ab807e3cf2331cf2d1d8e3cc422691548cb31d3473d464d836a168413c8e7a8c3f075c2c7c1631c7d137e25d8f3c8983130479e44c389863cf2247c7ad19320b5c16d8ef3090f1934792443981ee03f415743ab83b6076479d889b1e61029e2fe80a6866f0ef419b431983f218fa119c6bf248a181424387610d7621d4119871a8577160c97b427d83b21c22000c31916460fcc50a83ab135600045f180031506198c53d8c17016335c42478e5a8003243c21c8c1704f6285421c8c17177e26e413e8da3075626ac4878bc5016202643ac800084fb368c13e8b69075626ac487811b18a22f145208099174e302c10382ba8873000c54183ab13564d3c1b983790d52046c30e846924862fe49a5858f18150aee92f846905750eae18c83f516450c66426910104fa2da4204919d07560b6450a840106310eae13e911b16d10c664d5827d0efa2da213ec3f904f90aee0e0811b24862fe42e28bf484fb09f46058bf3174d09f660f831917f209f457182bb135628541f786ab16450c6615d83ef0756137c18c43ab87de0aec21c831997c6000c54182bb13561e1c47d42bb942a09f45718c1f07ea4b34591427d87f609f41f78b230006420c541427d87de2c8c13e800315060fe450a8319044e0efc4d5811b0cc61d2472f873f05750c665e2834f13560dd492f811b0cc611a49218318857719646ab427d87de2c8c60f861f07f20aec60b8a15057a0eac1de8f7b04fa0d5a15dc2bb142909f61de827c8c3f26dc1f543ab87de2c8c15983f715063bdc4368c2110de1ac41df83ef1b760fe41d58a15278e0b4c75b8bd9089a006c62b815f0a46159430f8f9e90df0fbc6dd83bd22720fe461a486d87ee2a0c60f867b07de2c8c4d5834f1ce62f8c4158bf909be30fc36e48699d6219c2426c0031505212607490d0908f3fac5758e4c907f254c0928ac8907745145548e5b128d20be001842e900b16d44b247ff88a613a416a930d013918ee286832e8c5f18ec53f429b892e18bc14d82a1170a3c4c79e8fdd1fd918be679862f19e11ff632e8ae68ff716842eb47f9978a4c045e446d78caa26ea349c90b03f61a4a193c5070606076c19390d0875f1b5c1d7818b17591b5e1d786c917590ebe3fc83af166e0fdc1fd8639149625d41f78b81024a420c58043af8ff23f9c5cb85c90ff6101435f83d508122c041b183af028e1b5c2bf859b21da2e023fccab50ff22c0420987fb87aa1b642ce910f172d1fe655a83ef166e0f5497e86d90b3a17245cb47f7a5062e9a314c3d50c511fd64af89cf05ce2ca23f5c97907d91f564ae911b12d10e3e2cf838f0bad1f4e032808709fa1c323e7c3f505a11f366758cef0b4a31f23e0c65d2769163e2c790708f7f091c30e47bd849a000c51147af912e0e123d4c02b003209ba3cacc2912291e3e59c8b4921262cea3c4cb831762262217cc6b51d72241a130c26105f11e1e5d3858317c51e0e2cc8a41120e12042b141398272120c9a5472391ae09e472f471f81520064028871e8d8f46bc24a84ab08c216e21d1c73f074625f415846918dbe101476d895681e31cfc07886c684fb146413e428593723c1c482427d868648f4287869527520a1413e93a68a33)) (q (ReplayFast.packedGroup 6 0x390204ec1870a1e3cb407380351bf200f421c85e3013a037c45e81f103e63b1c22686631c7e3cc40968433033231d49028b2c813b178c18e83231e4a3cc416d891f0fde21d204ac50f006a02548d28f35009e3cec0fa85df1a92178204ac00300b2122c8bd849109e600bc22d89e907e610040d340418e4a143c0ca8cb505423cb40738247006a37e401e8e7b0206010416b825501361c1c094875d0d2e0cc405d82fd031e3c941eb93d70e1d010601a8df91cf61c942878195196a0a8479680e700060164123803d0122074c273809d0e061c643c088e10a9a04a40208094825300d46fc803d1cf6040c381871902521c1439b84390a66178c1618ec720da056c88081e5031d010630886970081074e00182390a1e0a8402c803f006a10e422f852d04b21e0c91a848d0572115c2df8f35009e3cec831890b03a2198a0cac03f006a37e401e843900de038c3d187470f1a139c37986f905ae1d9c39b91031e5a065428781610d4632dc77081d30862086c1058ec6832b3cfc5308f37032a3cd422b850b207612a20cac4550329077e03080351bf200f421c809d265a0db417d832f1e61075e279806b073e3b1a0dac0351bf206dc08186f30dea1c9438081b50321070e01a8df91cf606dc65a810320f61f843a386f30dea1c9438081b50322168453341b5806a37e40db843903c2077c79d8f310a26255407c81c2825b00d46fc81b9007a38fc08081d7025a1c64095854d036a139c61d84990dfe178c2c087711e72167c89186211e6a19f481241b59c7e075c01a8df903fe06d479984e90932178c08841b59c7e00d48d2817f1e6a478480e411188720442096c0351bf206e407284390e061cd461d831b09ce178c088d19f26fa40a2036c4e7098a13cc27a82791e6636043828737022239ec83d806c822300d46fc81030586411411d406d80da07d42da915080db3cd40278f3a80d73cd4284843900d601b465a91e10a5a3cec0968d81008e02b4200881080db01ac79a8509006a37e421c80e902221bcc37c87670e6e01b40d881b923ee3602036c509087201b479981cf0a623cf431e8f3f0d460eac1088f2d153a04dc0da41cf8bc617bc10681db1e7501b6284843908b220142968f3b0bc601b2088c035106a37e2035cf3503fe00d46fc8e7b020606cc0ea806b196a00dc07481110e6a1ccc37b872700e606440d687e0822307fc79a806b196a03a401a8df91cf607540d98509087208342f1852c80d739ec2848035087247842968f3b02223604023806b015506ee01a8df90366040c79c81bb232632d40e78f3284f300d46fc84e709ea08de61d8d80801b10e454e8509006a37e439490f5001a3cb44a283150735003601a8df90206075439481910b4210e454e82111e7e00348448f34801b075404180650a0a0032108c31706463cb409b8f30839f11640268e22837700d46fc80e91a4a0ba479d8f332352176c79a85a109721d320d6c5a10bb5055e0ff80351be1055683d8f34826f03b48b7412d8bc604b476385f50e3504b6040850300ca00d46fc843903b603940dc90d105f62a740f88106822300d46fc803d0102140c03285e3020607840db856d1e7217d476380e505863594868873305ae0bec393819121ea16841eb82b509c60b34792404f8ada15dc2c78f388083062c3334035809e3cd428584a7009e3cd409b8035008211842b181ac82173ce405ec4bd1e7900ee01d933a809f00d479c87610216013c09b8035112a15347998f39096201042f1843902aa3f3c7638e7b02ae32d401d80e900e61bd437c87390e6e219c16184e70631013e020804f1b0204442288e3e809f00d479c8761009e042c09b8523006a3ce479984b102ae02f465a8f3701c613f48f7862d0259013e01a8f39026e3ccc25880410872013c6c081bb1e6e13a40888e3f02ae32d41b587470de615b43b881551e76188476381f90c9906ee21c8041009e360401a8f390ec202f601a8f39026e3ccc0208157196a15b479d92b70179044601a8110836b07cc7984137806a3ce4020810b0bc610e48d28f3500ca39446c0808114c23cdc27e81b5026e32d43a380e30de61be42b685710e6e3cec71f850d0be607e47638237058639ec04588f501be108417d827d1e6106d68d28f35006a1d2479c41ad80061f9201cce511b0100d60e78039006a3ccc2b0845705e63dd201ac1bb021605bc65a80391b0200d407185e30bea17bc7638f3b03b60bc479b84ff08a613a40da8e7b05fe08440d682f70ee906b621881091e6e010426784d10b4206b413c81f31e6210cc796800707d219b217fc73505ef1bdc8d141b5836a1ffa178d07b039d06ee16b810b008205bc65a80391b0200d40e785e30bea17bc7638f3b03b635941f981b51cf641ec136810908c2069a01cc439021601040b78cb50376013c17b8ef3007217d42f784f51d8e3cec79b82f505e203a40ed84ff010e3cb479282fd226d0bde21c804105ee06ea0e7cf35021617bc4268f3a820f15dc71f40418082073c6c040418082041a0e1cf250dd63cb2020c2ff1d8e070c65a803501c60104799810b0362178c16187350e661bdc3808747013a139c22784c31e71113e08585610bde3dd479d815908ae38fc1d3c5771e690bfe085844f0be617d479d856f1e71070e0208f33026f05bc79c81571c7e04dc79a845710dd) (q (ReplayFast.packedGroup 6 0x3cb40448161015707e40bf40479e76003c79f851b01223cc40ec800d1e6e021c01a8df908721c2c38887090e021d74398803d1b02022402380ab036206cc0548e7b05ae07d406f83170eae3cb2055c1d9001a3cdc04387090e62434409b85e304563cb201ec1d9006a37e40dc8d05026e082c16b8f2d0862001a007c0911e62076479d800d1e6e021c01a8df90cee0c3c0078f330156360401e80e50372038c05991a91e6a019422a888b23fe0a6c39881371e5902ce02f80b281c7003c79980211e723cec05dd1a90e923cd2059d0b3267502ae0078f33013b45fc2008e50801f008479c80351bf211a42a9800f013a15ac43f409d8042042a04ac4e91a25003e0108f39017a003a01dd3d90e15003e0068f37010e008479c80911e620764187803b196a00d46fc855308d2003c0768f2d1e7a0a84779862b0ad6168a007c00d1e6e021c0ec830f007632d422980351bf2154c021870d0e1647fc38c876521d61cc423c84e709d23604023881101de06c416b813723263cb40079291058a3c9201dc05f097e03a4859803a812300840ff8035030a00d46fc80211e72024479985531e76003479b8439012a3cfc429890b1b02022c2748d13020639ea04ac0911e7607ec21c850d12720084792800d1e6e19ac01a8df91e723ccc2a98f3d097a15ac5bf40919e7607ec21c850d12723c940108f39001a3cdc8d48f3508aa3cf401f84b71216242479f866d26de2e1479692650d321db2020c0411e7901b667388a30ea900860368f3b00423cd404880951e65024679d850d0bde10e429684e700da003479b80211e6a13f42bf80351bf213dc6c080e5037230ec38187190122058c71f812d0aea077c15b88e08123137c65a406d9e7600d46fc843900da024465a803701d201cc37a87010a1a17bc29684e709ee08da048c43900da058c71f800d1e6e008479a84fd03fe00d46fc850d0bde14b427384f71b0203940dc812d03be061c0e887a680db003479b80211e6a115427e8091094617bc03680e901da3cb4115829a80db14340068f3700423cd427e84551e6617bc03687330e3a1bd401a8df900860194043843900e632d430f870b05f6058c71f81010292027404480df0c7607d47988e7b081643e204ec4390a1a00342f784f90a5902460068f3700423cd422a84fd0ed217bc036c773001a3cdc21c850d0a5a139c3fd84ce804300d4010406b927a175a010c5170bde129c8d787130cfa167a006d07b013a36040108ec7006a37e40dc80911e66010c006806b09ce01b465a87e10f45027627a809c8147018402f8e3f013f058c65a409d80423b1c006907b00d5008621c80211b0213d428481cd23ed0086048800d02ea008483d87e0804300d400680911bf2008473d81b702ea32d47998043011e1e8c27381c2804300340af8e3f00423cec83d83a6812b12cc79e4091801a41ec28481d6801b003404e8f3a801b02546c084f5001a00748df400d8f963ccc28980351bf2024473d8103012a360479c8439015606c48c987150e4a003476384e10b42064405981dd0e2e027a006c0351bf23ce40488e7b0206464c38c800d03f2055a04fce3f02b632d2048c0951b02027c79d84f50121027e2da815c812b3ce401a8df9007a025476380e50372027479d809f1cf616d42ed8f330aa6028c71f8c750bc614fa051c5b5256e0fd40d7409f812a3b1c04e8f3b006a37e40dc8f39020607540ab81f9001a1c648c981bb1e661ccc2ed87271041003639a800c812b3ce404780351bf2027c65a80e320f63cd425c8747012a39ec0db82e9036a06b47994095813e131404a8f3b0be614fa04fd07b1e72056c36a409d9e7215b40aa4095996a038c04a8f36813700d46fc81eb03e2196476340959e7232d404a8091006a37e401b843909ce13d42798d811e6612fc03987a30dea06c40dc81b70e023b1c73d8d75089210fc7968f31091e1b6c79f40959e7200d46fc8cb5006e178c04884e709ea13cc2b585231b023ccc25f855300e60ebc3d686f50df2161439c8763165611ec2ca83290cbe1a82048cf390ada46ac79a40499e7a012465a809b0559012679e803f05ae024401a8439009a025418682a9062201241a482271d8e027c1848d1080930c442918a070916465c0244095812a496479e82d705423cb416d8f250d4a3cfc34c85e3211a3cc40c5820f10ea26ba04ac2d7013a0a8404a8f2c813b143c2f182d7012200d46fc8439061a0aa44a286a3000e394c10c843109ce084c763409b808201a625d8011a34a3cd2004c01100123cf2008cef305be3cb4048830d1e7e10e418880690a460044156885f009a035c245406986220b5c1d7834907f619ec4b94009806a37e401e80411de63cfc04d8f2d01220024186831105ae3bcc3e7801185ae000c5038888801300d46fc803d00823bcc79f809b1e5a002401a8df9007a01047798f3f01363cb421c8aff0a56004479a8b8509ce3cdc72c91fd014500260488343067e0ce448f89cf006a01a42048f310012471a04dc2df06061a643214041832a32d41508f2d00823cfc34c86a5075d01060ca8cb505423cb407380351bf200f402086ff01360b5c04ac2db090d01062878195196a0a8479680e7007e020401a843900820254131809d0a6614b414284f308fe043c08b81151e6e38fc1da8061094e3cc479a830103c6) (ReplayFast.packedGroup 6 0xde01b8bd5006a2b042068039a2221b7c1928e62806f0ca401a9111158100d698380218cba2f5a008c3f90d7e2b0459f840d1ba22f5495d825e801f11141908398801b0e4c292400980123b1c008800d001d004601c8f330042130465a400d806a37e40108cb5006e01dc0068f3709fe00f4008803b094e00b401c8f3308a6002476386f30ee2133c16a85a11cf607a40d482210df900f6008803b094e007401c8f33001a3cdc27384e9195a360201dc50b002100e68d280108043002476381750022469401a8df91e723ccc2a98f3d0db212f42b5818b170500460048ec7002207ac79a80391e7215b479d863f1e6a00e479c856d00423cea01cc0091d8e057c0084021801217cc76340119c7e3cd42bb85711e763ce40048ec70be207bc31f400f9e7607bc2f9863e80130024799800f03b6003479b80351bf200e40088d810b8a01a2008c009001e008479a804900210086023803a8023004401a8df900123ccc021800f03b6003479b80410fa61bdc0104039807600e4008800d1e6e00247998453006a37e4021800f09fe076c0278d81008e3cd402087d3007a1bdc3b984cf08de008603980211969011e0068439008d013e22984e918764c34267404784da118400e802d0396013a01ec011001a3cdc00784ff03b6021c03280410e1500ee01c800d1e6e00247998453001e00d46fc8e7b0b4a1d0c397877b05aa139c274846f1b021d3465a8811080203ba01cc0351bf200247998043001e003479b803b1cf6040c0d985a5007204aa01dc0091e66003c0ed800d1e6e00d46fc803b0bc601a46c0803d01d203b465a8f2d05ea011a01ec03b007a018471f816300bd01a6274849880bf178c00880351bf200247998043001a3cdc00784ff03b6170c0438cb500be212438681b10dee3f3c03985b90fc2151c13640618076178c01a8df900123ccc021800d1e6e003c21c810118ea02540d88d810aee3cd4136802d003a1184027c1a707e602a201dc011001a3cdc0048f3308a600d46fc8043001e13fc0ed8087087200ec295853309ce142c79a806500821c343b284790093013c3f04041807a003c0748cb502c6041a01dc0091e66003479b80351bf200ec0f892511c7e040404a8d81008203a40768cb51e5a0cfc023c1cb0e7d010603084e70022003479b80091e66114c00784ff03b6021c38587730b9a133a01dc08b00220024799800d1e6e003c27f81db010e0104023804900d200ec65a805f00ea1c3201dc03b1b021a5c01e8011001a3cdc00784ff03b6021c40881630e7e088c71f82d7066a018485a8f2c80d303b410182051e5a0d0c59f4049808200240238981009203b41048f2d06862582024c009008e00f4051896b0022003479b8f3308a600d46fc8043001e13fc0ed808708721c3438587190ee604ac07f8101035238fc2d08163099e0cf43f0403b807a00440048f33001a3cdc00784ff03b6021c01a8df901ca13a4051803a808f00d446b85688083010400880351bf200247998043001a3cdc00784ff03b6021c65a80e9226d01060c3803d001a3cdc020850f0a3e011c6c081630259011e12f80ee8083002400684390a5a072c27c403d801a3cdc0048f33001e00d46fc8f39007a39ec02381f10b8600342b692631e6a142c13684ad08c249a42dc80e0807b040c0d985a5232600e641e874280230024799800f0b86003479b80351bf210e417d8011196a008479a850b04da12b4014846101be00e479c804725da41cc2a981f11cf617042d28b77179900e60088cb50872008479a826d05f6142c01480df005e003479b8163007239ec09681f31b023cc418083071e5a1b9c53e4039802232d400781631c7e02d40068f3700123ccc22980351bf206cc2d281050e861ddc39282d50e62139c0e781108043013c007401180123ccc260800900de0bec01a8f33001e07fc21c80111e6a142c136802901be00840bd4011816a0bec0068f3709fe125c8f785770c5a38fc0088f2d23d62e1479e4021801a3cdc0f893730135004621c830105fa0c0c7988f251e7e02348924009801e00e40048011196a01a479e40118022058c79c8749001300840048f39007a39ec045804103e2027c0068f37001e13fc0ed80351bf210e402f803701d201cc37986f90ece1dc40c4873705f6083406f850f0a163cfc79a84551cb2171434184d4808300e4007403d80123ce4007800d1e6e00d46fc85a50e9a32d40b180399c7e15dc00840098042003c0ed85e500120834072809d1b0100263998701013a07fc01a857f1bf2003c01085e502fe3604682803903a2022c0f88041006a37e468280211de600243c981611e5900e6024896c804300d46fc81b1037200e2007cf3b0042003479b800f09fa3cd401e8f39006a37e48d48f330aa6011c0fc91af04da41cc01692ed1e7a2e0c02e8152808f00d40ff817e807b3ce48d480bd1e65003e0108f39001e3cec01e80bb1e6500f60108f39017a003e0078f3f01223cc40ec80211e723cec0068f37010e00d46fc8439008e32d401b80e9267602cc37a86f906020c1c38087371e5a215c01e81f51b0239ec17681b305d245fc7994047801e3cfc0488f3100423cec0ff80350872038c0738047060e02ac42b40e780423cec0328f351e7200d46fc91a904da3ccc976855310fd038e79d802103fe00d407280ed1b02))))) (q (q (q (ReplayFast.packedGroup 6 0x14e86980950b3a005402c916b012a1674302852300b2197402986070b323dd43048077003e01bc0bd8fcf078e0ab41408c0d06260e9419289290fbe1f52037c0950b3a181429180590cba00042cc8469003201dc036852107861974302861b045a182491a809d034e06a41f980d90d2a0a447a9806f09e22e2204ec65d0c0a182435b809d013f000c1c4409d87e636f43c783ed080a0c7c85582aa81373e5c312409580da007c2fb407780da148c00f80770c4a18ac35b86af009a40fc8e8407780da148c00f82a1052e0a8c131925901de17dc933859902c601da048c4cb1ade415203dca4d14b2424c531407780da007c2fb857f137236f4001852314ce1a5c0048015113a01dc048807b031622dc70840919d9a36340dc8dfe80f70c14118807b1b32359c6d58da71a9603b40ed84ff0aee42f43168c4a80f7091403d809905b629640928e0280f727944f889bb08de36e203bc077031626b44c9897f125a132c6d38f7305b63e7203bcf791f4236b41ac9289060a190a039c94113264a644a9406f9156441c04c8b8880db17bc8a9806f002a1b643db912b053e01b2037d15303f607d403785ef1372000c1e38dbd00e601dc2ad807b0d4a112c20186b707d901ee4dc8523078e36f4001801f03ea07ec0fc840307da1adc03d862280ef26e41e38dbd00de000c5df8da322a603340fa81fb012101ce99e8523078e02bc4dc8dbd00de17bc001922f003e4ccc922912b04d2197403b915303ea07ec0fc807300f6368c048c7eb080501ee3e8817e80e709a400182a30f060dfa037c34322a607ec10b406d8ab61a92034c681085d010e41f8a22803f17d42f980730a464c14037804300d2007c1918015087e01b48c5807300f60fcc9b1407b807e1b2403bc03f0fd21f1c48a88af082a2372034c523260a010c03683e30a4201cc35280f9007e0a7c32e87948087148c294852100de01a411082270086000c4dc83c71b7a100c49488bd1f9e270a021c2190a4201cc03682470cba010c3528003057e282a021c0730cba086403682470006010c15f8a848087148c037800300e61974000852300da091c021914515ca2b445d78abc80d3148c037807700da01a4922829512b501a6036829f00ee0864110844700da0e0c151852300e6091c3528c410786197400089b9078e09a43c18403008601a40d483e7211e1ebc41d407782d20864110844700da0e0c29193050d621acc35785b90aca188c225908f0d4a06a453983ed04c6100a039c5f518c901b6036859d0f6d01b6001806c80e30df436e406d8a4617cc2fa806d00df11046cf406d844201b410c85230e4606a400c80d6808729640218a6c80db1974999822100d217cc290852308ba050c2dd40698a42148c11385f3000201a45d58b6d17f601b457290250b9a12741e18fd680db173497e4069844a086411385f3000201b406780690d0201bc5db8071119a2af2038cb7503fe39548128b051f2629cc039406f8d0217fc5d786df0ce2101420489f9056624a4589406d953a22f406f85bd122a22bc5d788dc80d32db45aa89231675017e7858f1080b7424c4bf4055939a10244ea4051970a210a025c3f5006b01b402f8465006a0fcc1f8805b006e1a1403883ef00d21f0c1b4805500a201640258c5f00dd01ce210892880df148c65585c320f6167c5bc8385103a01ba038c2351b79017e03683f300b600d41f880370a46147c02f854100d501b601a83f307e2016c01b80231096017e510807109f1016e02d879123c60a1202dc3f3006a09646de826900b6203c439405b874200d413485dd12f20a140d2805e806b00d4312862b1e0e1ad435b86af0c1217740b281a51d35013e04384fd00d900d601a804f0a460bac02d83390446147c0d18077016e16f202dc3f3009e0fd401a852305d60fbc352807300ee4f2c11181a50d120c8415482ab02da1cfc27c804d07aa05e432e92470612016c2e183a880ef068c52784d280e7149c48583230b7a068c11140618f7a2b7a02dc0010f6628140304035809e0fc404784d9004616d403480350036016c3f5406980461acc02fc3ed00b707ec02f4035809e0fc401185b509b2135c04783f3006a01a42ea81fb07da1fac02d85d500e501d64d6842f1ce62f9a039c26d04562eca02dc65d011e136427a84f318be01ec1c3805b0b3e2de408d8d7f027d01a61118a0b273900d61f8802307e6317c27985230cba170c26c808f070e2de401a85e70c1e3012030c9ad17ce2db470e8f50806b2de401a85e71731013e1f4804e806b2de42a585e7006a3b9c602404f8a460fcc1fa806109b2013c2e18dbd0596165c26b808d09ea13cc1118069248240ea034cdbd0596090c120802b0036165c046870f0d4a170c2328943121207e41f886bb00d205142b183b1071e16443614069a48601a4632857f0d9e1f7c03785e713020aec4cb406f8bce25b2034d0850d8501861f485bf0a82151c03484f90a46147c248801b00c101a61f983f507d2149c054801b0a46147c030c5bd25e603642ef405f8a4618fa027c0030045012633d80a6808f0fbc8584043975e10ba020cdf7015245b403c403d893a25da01dc125132900de017801d04dd008653c862e802300dc5e8802107aa00d44f980110da500de6318020806b00dc59f83ef160e2f4c01a8ac10826000c52d834d253d) (ReplayFast.packedGroup 6 0x17405ccb390652279205bc623016902ce98380b7083e02cc58183af2202091c99980010fee4d743488b38816f02cc1d7865d175619ec3d58b9881674c1c05982472202107c58140b3a60e00548b5865d160625dc058c77d167100be05a802f075e0f1c05b80b1156602cc54440b1928e007c55683c7137a197455b80b107de2a9c54b82070fe60ec455440b787ea2acc54483c7016726f41a79101253e091c8b5843c805f02d4017840107ea26f45598a89069e4a7c1fd843c805f208c40f894701622a9c08e8ab30cf600bc55481251ce649bc43493790d5211a423b846d0cde23a436e8e370dd21a7c26381e7137a0cac419402f816e2acc33d80b1154e00bc5558ab3016617fc3148ab0805f2ebc6278ab1005e2ab205bc0b703162ada05bd183156502c64a380b11552314455c88f68163049405840b581c602d459883f7148a02f41e08aaf069a0dd41fd88c6816b02d405c8aae816b4bf407081b1195e178c20680b513be223444780b681c3038c5bd896f1d8a0382071c3b1017902d605a83f9166102f632e8ba0816b02e455780af016902e698380bc816b02d459880b9155e038c1e08ba081c702e420f8aae817b107c5d040b9817202f42e180b5166231dc2e48b9081732dec05e85c3071602e45d080b516620fdc522834d1ce625bc2e48d0b172102f66238afd016a0fbc59840b5816a2abc20683af111e10d421b832d0006374405d8a44816b02d405e40e18006291205ecb91017a038410383f512dd03861d78c8b07e6277a05ecafd1dd22e4205dc34d119a4bf48a290950a0e076c98740b5883e3f9c5d040a7806a0fe451980b5143e103405d80a714e902d621780bb14ea19ec05a8a32817702ec05e40d78a72485205dd3071466287c01a80af9276097a01ac65d14ee00d49838a1e806b10bc01a8a750cba29dc0578c5d244e28ca057ca71006a29d421786790bfe26d433882bd00ee0fbc51980af016a287a01ac03514e219746318a76806b10bc4da803506c201da01ac0bb07ea290c00890930576294401a88b8817719741d88a76816f444436f8327086d02d640080b5017a02dc0088a432172372444080bb14c902f632e8a76817729bc1198a70816f10c432e8a770dba1b7c45c8c450a8202cc2fc89c4816b10bc21880b7002202d42fc85ff0dba1b7c5388c45081a287c3608363153e22e205bca512126290a05aca51085e248c53280b38dba170c406866e815f28cc055c40d014f1b7c04fc67b085d02461268a2e80ef024403b809e814712bc2548ba480ef01dc0019307145245145474077812201dc04fcb1b27261b2a03bc077012b091c31286af18bd02461d88b1b0d96024458d857f18c902462c58afa80ef2bec03b8251163501de58a930718c62c5c1ea86d900ee0e042138cbd15f501ee35e86d3248a147422b846280ef166c1fb8a2907a60f0433e8a8f162e004429c82730bfe2c6203ac40916dd01c603889e7133d01c632b865b134501be4e3840713a9018626d8dcc80b724fc7d7405380c2271a01ec04b135100be35e85348053091c1e4401f8052148c029803d0b7e16e42e985d50bba016c00f807524c601bc017802d003a181c6d1883901ae188c1f883e71856221c50586a50bde2444344879b0d8501be014852300a600f42dc85d30baa16fc2ee805b003e129c00189b9078e282c35285ef12221a4c190807700e201bc00c81a5211e035c201838505461132037c9b900de234c0184077977e124c1ae40718052148c02985dd007a16e42ea85d31416244435286890bde170c32e8c6500e100f67e4803c80eb148c014805300ea00a42ee8523003e0d0c91e83bd0a524c14226890b0b7101d6014852300a6177402d809f0a424c142dc84d30b86282c039d2410d4901be31586230c0e31b202dc0290a46107400f8521002a4f1402985b904a616fc2f784e503921edc9a286d880a7150491a403d8a46324a007d307001d00a604a803d0b32148c357862322e200a41e7817108d2189442a859d0afe007c00182631b7a19748bf805b002a014a036d1011649014e00186b3013e014c1f68187135a264c4bf853b1311016e9d0807b1b722f345f380911769014e202882700f636e488b8bcc805300f435786230a4602542cc809b091a00a484786250b3a01dc029801500064e9c2948c2b18d6148406f4053807a1abc312807700a60a4c1cc83210c821bea029c0950b32148c01e86af0c46026c246845700ee0abc9f1803d173e025201ec053007a188c29180950b32026c2468029211e45c431292350b3a1aec1bd801506960a5432e895b2742000435685ff00e9014e04a85230b3200f403b801f0c46423c00186250b3a0054615817b1f9e098c1d18523003e19743ef8826807b02542ce8015012a166429185f90b3a15fc03b801f00a600f47e7817b00060f0c32e93a100e601ec1398ec11591014e04a817102b2148c302861b045a01b4029818b1fd2387c7ec4053812a05c408d85990a4616742bf93a10aae2f345f38bb50c2e132c7e9403d812a1664291805301ae1adc8e886050c3608b43048607246a16742bf8077003e01bc018880b0cba000402d809d193e2ec43c489ad132625fc01e84cb08de404a04ec0031499016e02d8b8312ee3b1455b405b993e2ec402d878880df181430d803f0d9a02244508bb10f8d)) (q (ReplayFast.packedGroup 6 0xd0c98386230c4a0a8413a800b00f609741fa87d102f649440a9400f99fa12ec806400b8da61abc311908f004a002419c86d30d5e18941508223029607f4084817a8013007c3528c650afe028c07b816f270231441ea8c5f02ea058c1d0807b04da310435886b30d5e0a1431286230126003c23484f30b720024226811102c221e42aa4009803e1a5c0328009009e002c37e849d0225002e7e18edd1c9204b4005404f9c16380c6f48e0f009e3832051c17f0d4a143c8d29245014505fe49383d5055e003c15841739b6a33f4177900c82e323dc2cf402f805e286a0a6c8cd25fa141c206834d086a10dc8a2909501da076c0a641698cba00020b2ccc1094905860b08b470cba2d245a2867b084a1eac008416182ca05845a18a05168905960b285c9002105962128b49003e2d040b0910d16850586631865d169104ee3578c8281e704ec07992a30c550576312801f0c9d02ee00f80ba82b70a4c3518050817700445f98b82800b001405d4157800a43420aac00521a90536002930e802700140094149800a1ba20a2c0052169050e3068a5c827f11cc2c6413d80064404536413985b60b7c77e41379986345431a8d26825b3fa43198fd68253143412b4087935e19ec4d6408394b2250404c89ba81031ae41a58375023623640b98978800b1974001800501020ec409b4005810604e40028087241a1f62002c087000600140968129014d04b609b83d5010e020c09e812d076231943698933002215fc3578db924e2238a09ed20d010504b6983882c810f109409b408594f602d2041c00501061e74983813681070014001879902721e5c8a28087010a091c12687b10c4a39743dd4081800a04b404180810f4a1fc490c886a827304b4041808507e604e41f9812d027a020c042813f07be0ff43f8413f87fa1fb209ec3f3010e0214648813d240e213a09ec3f3027a324442e812d108204fc00f920d00ed04f60438085245a04f209fc005025a020c04287a107be1e9209ec12d07e6020c042813990b20f7c43b4137827a04b443d80050f8a020c04081bf241a046c4778d491186486409c4005800a04e40028083010a0fd409b4005825a10941fa813f078a001404180870102369c0e58e98827f001404180870102109c09f8143102e103475281cb1b65050e0a4813f810604fa002c083260e001409fc8412216206a002c003000a170c09f92ab0fd904fe0029307084e14fc0418c91102e10341ea8e92800b02140028145027e21040a18427102e10347c2413f828a021400292ab027e050e1e28f76827f0214213881b08263e12002c00508020204651905d20661f3c09f80d9033616dc61a86bf0d7a054c24a83cd0396050c0a686db1b0618d46d8414d9b8615dc6a840058802001482e8401000a328c04182d304861c841e68495029a05162e48144829b3aec74186351d5d001620080050e5905164388083010a05120a4c083010a0f7a0a2c3df00ed050e6c38dcb0c6a36fa09fd015206a10a2096c12d023e244c096920f1202007c6398916827b236c04180870b5d04b609e812d027e2fcc442413f810e411209ec12d0106021c2d788c8825b04b41f78003027a029c6488076827b021c042813d10b2481c427807b24020f3209ec13d010e02146488803085d04f60418087010a484c217930300f60f32096c12d07f61f12096c12d0273000c409412d810602041fc87e72432230c0df812d0b2504de9098862825b11a40438081010a4934480929b090622b2095d0b1089904a69068798824700cc526411792fe2cec1038bba822b2adc97e8b3882233e6c7de84331db1042e2a091528193032489741078ca6195c1d7405d87f631dc8a9805d23020d72082c9d102720106033812f090604f444a80408207000c05941018006029a07fc5e30d2e03a4273852a80ff01fc27540e9931e03a407f810081d303a4854898f10562fea07fc98f01d203fc35e81231dd220ac5a840e981fe03a485481b107ae17242f1874b05d61b8436e85cb080a102433d8103020a31742888aa2820b15045728b6d0a860efc1b28019051a27ba081c5c90dba19ec080d0a90202274c5f341018b921b7433d86e1081203fc4e98c5d168903fe77480ff125642a400086970b921b742e5867b15c218e45b240ff8d2e172436e89d314bd03e60018a2c81df44240d9908281d303a477480f881d303a462e80ee81f32fcc59440efa152172499a8b7481d32fcc4958b7281cf3d7c60340e585fa08bc94040bb881a444421b832d0175038e343826a81c31a1c13d40bd84aa0b2205bc02b034102ce32e8a86812700941da40798a360e5202ec3fb054d00f63608930806700bc05a80b3260e00cc02e8469007a120c20f897724de2e0a02ec3f5016500f61fa84690cba0fcc1b189e512ee2dd45d5929b098a0d7c9378b83244615042e19129140a0002019c0b5005e00f431193070166017430386050d5e1ad41b183ef002a18ac1e3824706f2046c01989bf18da053440583e5038900ce1238325053e0a4c3fa91ed006500f605a802f260e02cc1b780b70c0e024c00a8f07007a38dc03c4093816a00bc05b805d8c5618141ab8b870d5e4c1c059836304c602f40498fed1f46017414980010c362a02049c29f052a3ee402e800104ee024a05ec357170e0ebc05e83bd083e02e205ecfed07de) (q (ReplayFast.packedGroup 6 0x2d2c3be898a8147035c0518bef013a2d2c0018005014d03e628a92fc81af03e40518111013a000c06b92871461035e04e834d250e2d4c73981610c5224ac5a740a381f2035c04e8a9b15962b3c33a80a28223027407c80d70cba2b445aa928717e103e606b894b000624dc04e8963000a264206bc41f01ae4c1c4c940d7883e035c07c83f3260e280a07cc09d000603e40538675146103e604e811301f20442089cb550cea2fc2088c511022219d4008812523ea4b12088c09d169a05840928e5b24de35cc12384690afe189a07cc8ed01d7198401740d7813a2d4c5f78991040e03ac05bcbf5005d027606b80b7083e027206bc3c1013902de1fc83ef016e0004066ca0316260d845fd40b98006399453640b794060fbc589800314da02dc7328bf6816f20a458940b5800629b44768a02813b027432e83f914062b445fd92cd07de2c4a04ed24f0b3a0274058cbf3005d027644c8003014e262c04e8aca815b2a34051c3f3138102767628010812b196c3328000810b00bc291865d18e101ee32e8be880672c9c33d8b24805f01ec212808500f600cc62e8033005e2cbc03d912b007315fc3ee402f812a00e4017814d020102564038039955a00cc03d862913a62aa2019c02f156200cc5998003029a291a019c095005e0fdc5238b9316fa0fec7688970805f00bc1fc808500660ebc745843d07e600ba019c085005e097c33b86df07e610f2017c07b0072001c1d780330c2202140018dd1005d0216983807a807302d40428039006601ec04d93071379026e2fd8273246e15cc97e4085816a00e403d824d228a4c1c04286811565021603d9307228a1b7421285c9155900e60198003136200e41d78107073900e6001843100f64c1c7c58039143500ce04283f70066026c51f809d016a0fdc03d83c1143614e492a83551449027604283f7006601ec04d8a3f249e15fc1ad86af01ae188a04dc085012b226403d403380f60214927857f006616743ee89dc8067025403d809b016a00cc09d835a8137041c1ec409580f6493c1e8862d260e0d0c91e839702ea143c9d4844c810b01ec4e78085016a000c516824d260e309a042c0f900f6184401980952289017e02f8f1480f7197403d809c800b3744002407b813625dc03d83f5160501ee04d897700f6021459c83af080202e488d409b81360214058409b9606026c1f989e48137021459c807b075e024404d836f0245026e0428b3900f60ebc9138baa810b0fdc52683fb12ee0fe44f2809b1706021430881251e06028c55b409b87f227941fb8a4d01362c0c05683f7149a026c58183fb12ee2eac05b8b75019a16b45c740cd97560fdc526809b16060d3c1fc89e50a820dd49de811b103102de817812e81370fe44f283f7149a0fec4bb809b016a028c55b8f03228a046c12388f716ea4b0c92f89d906bd028e1fb80a281370fdc526807b075e0fe44f288ed126622c420b8ab680f7026c1f78003149a01ec00f80b5016e279412680cd12ee29ec1bc8b8302360dcc35492df269501ee59c8b99019a25dc03d8b8f0213171c079c2070bd503361fa809a816f0fcc04dc07b016e25dc1fd809a816f2c0c4158b8e81372ce45818003149a026c4f284010efa25da04dc003149a2c0c04d80ad9cca02d204dc09b0716000c308812281372c0c03d8b8f156e0d0400f8475173101ee04e809b07ea01ec4f280ad016a093461640ad802a026e04d801f173202b405b83ef0b92045205bc0ad156e026c03d8b0313ca4514123933300020d845d540ad813618441b780a38716048a04dc97700f6279405a8a7b18662e0a03dc09d08020fcc4bb8b030efa0fe459c404f8c0618042358012804b2c7c1268a2a801f143c3af40078006001c00f863f00f6003c2ad923c801f001c0f781fb03ea036c066807b13720f1c00f8dbd001e0e8478382850fd6175c05b840309ea2112007c01f0a5a03049d7400b925e04da004c1650c25001e004834300060f1c003800b053e1b4c634800f00960a1420d8402801f0024005829f0da61ac46ca80068017002400589b906724c1c03d829107aa0ab2005c2a1054a4732003c07b204a001c00483d518be1abc31282a11fae4c1c03d89b907aa0c4c004801f00f6044c812815a800f26e40048339260e01ec148800f001628040048343001e002c14f86d30d620d1400f80070b76071c6ba400780120d0c983800f00160a7c04d86d30d620a844dc833900f60a441a283c70d8a007c3088697004a013c003816b04ba0fd411482c7033e0a1204dc1ed2685013e04481cd0e3d009600482a113720ce4983807b05220d0c1e386c5003e184434b80f3004a109c12e8006804b0024007800b0686007c1fa8b70801f1edc14f86d88017166c0048343260e002c21383390936000c1ea8c5f0d5e18943118247054205ec007804b0006007c983840500f618440129145005e127408986e0804b22e4370400f87ea1f42005c3d50015001e24b8006801726e40048339260e01ec14883430da61acc357809b0c4609d400589ff001e0a14550808b011a033462083ed02a6097472588d1106d003e00f89b900120d0c98384970da61abc04d86230c4a0a8413a800b13fe1ac419c807b05220d141e386c50c221a5c05680250b72001e0278007199e0594089800e809f1bf40b9402580121b4c357801f0006) (ReplayFast.packedGroup 6 0x197440a41f98cba1f1a0fac65d0fc507ce32e88c483e3197443e41ef8cba2bd20f6c65d16b907ae32e8b6e83d319745da41e58cba2af20f1c65d14b1078632e8bc683bf197459d41dd8cba2f220edc65d1775076632e897e83af19744ce41d58cba26ba0e9c65d1259073e32e89ac839b197451d41cb8cba28aa0e4c65d1445071e32e8a62838b19745b641c38cba2f9a0e0c65d184506ee32e8ae48373197460741b58cba2b220d9c65d13f906c632e8a18835f197450441ad8cba27520d4c65d142d068e32e87e883431974608419f8cba2b5a0ccc65d1649065632e8b04832319744e6418f8cba2c9a0c5c65d1529062632e8b0e830b1974432417f8cba21820b9c65d138d05be32e896882cb19744ae415b8cba26ea0abc65d128103a632e895280db19744c4404187f21974001842f142e0104000824d07de01b2020c3fb0cba0fbc001842f00821a2c8418b2480831974020801f0162303a020c65d135a0fbc5928c23008203a407f8c0e81d31664729805c808319744d684e700821664074414d8cae00ba074c65d184603a4607414b8cba286433d8a16813f027c05941459d5240342d29004827f106c01a413d8a8200d209bc3630d7504be0a7805c822b490c01a41118b7200d2076c7db0069031e0a4874e815f0c0c0a2408197fe001c604404b88de00ba014c6d7158e4e340928b9d0d150006025813d134a02bc0008bdd024a031c0974001934a031c58f8001105600d2000c9a5010228440008599018e22544e4846909e6055a000c0c7163e301407689a501fe30742e480af00962d8c0888adf1836281488080290001044606385cb163d031e02581108103012c1fc8b62809702bc040804b17ba04dc4d2814d0a460452040c137134a012c5ee8125029628442188c05018e016a025c04b026e10c40408c05116a031c2f540818b3202046448ade8103012c577814b027e04dc4d28a1107860d8c0408c39178202646d58ae90786246c000802f235e099a0a6c04b0296284409f8c1d000a381c56f840506c60532040c04b0296284409f89030102148c60e80051c0e2b7c202814d92362bbc980800082970fcc09f4137826e012c57786e0822b1b44937411187de2d8a025c13f0296000c53f8115009604445ee404b87e628440a5814d0b32225423480ed134a012c0abd25f178105360018a7f029604544818f0315be150401783630b320f0c86f88eb13c60004363824911cd04560768114829710c40768c05018e132209fcb1f01da2694001877d14fd03b609f80ed07ea2c7a076c3fb16c6102437085d10b9e0fec5b184090bc606c447e8437086a1b7c076830302ad04fe1fd8b63180a04dc887413d87f62d8a09dcf6b2201035606a9100826f10c41fa87d6825f420c58f4115934a046c0928d4917b902be0018a7e81573f347e585a51d2901c6038802e80a7014c30a8272813b029c4a092bf1455026e98d80a6808327440204047879e007c91e83430a1e4e040238c2480f3446c16c83da809331dc0fc8599079e376a01ac09d006a01240588425169500d60018079006a026c50e4035800601e401a80ab14d500d6057804900f2000c2128807006901e608a812300f10456024930700f2012409d8acb076200bc09f8abe80f301e40978049047a04dc08a80070906217c295413780f204bc024885f228a4bf412388cb0a2904be09b812f100e04ec0248007000a2fba09dc425009104de0978137100e2faa09bc12f081a012403c92bd1a1504be04d8049084a2afc4e98aca825b196c0174115959a026e98380498cba01e4200800314da01245db809b17ee280c066c24d01730dcc35480a30c3902d612688a8814711c4017409b81360fcc04d80a3078e2ff2051c09b1f7e000458983f926ba2d5204ec3fb00f1026e03c83f500f22c4c06680012666091c88083ff14d9012603c804917fa026c00a8bf6813701e404d84011405026e04e80b91625012603c804917ee10041fa8bfb14062c4c04d9333048e04f2024c0eb009102761fa8078809301e405a804917f5026e3bf800080f3028c32e8bfb0146197404e8993013601e43be8b1317fa19ec1f989a11405028e21280a28137000c051865d084a29b203cc65d0146000c2128a6d0cba028c21280790002007c5fb802f1a9e148c5db40798cba028c212899300f215fc2cc88fb179901e632e80a3084a026c14483c311ba264c03c8bcd02270494088cd7301f3160c01740798d82182c147864900f21a3452485f6813719740518425013a2b4404d862d0299026e04e80a3003e19745fb8ad101360002079c551005d027604e80a30cba10945aa40d788e600ba056c73b0381028e0018113014624dc05382070222035a051c113014603cc00380ad260e03e456640ad81e64c1c08980ad0246252a056c0f3022602b409281151596048e04d814c822b0d1c1d89184815b044c7818acb040e3ebc841893f0159044e07983b1013a058404e8963000628c409292571695044698380f3813a03cc32e8b5481e703cc32e8bf081e719744c993b501e5035e73b8a1c8147028c06b8111162202745a98e571321044604e80a30222035c57680ff12c5044606b80a30006044449b80ff144d044605180d702223ba44ac4111840e044472a90a91625044610380051caa4c1c54640d78006029c04e80a300ee)))) (q (q (ReplayFast.packedGroup 6 0x9ac0888129050e0dc2035c041034e059c039826a80a706f48d2854f006201bc728846924a2470c31f805300d6000420c919713fe0444979804100e717f400182bf0ef21872035d251018a18fc9828111008e151488b40538062494431f81bd234a153c0628003007e014c000848112f20414023803f037a031499991c304b23efc167848118da18149288117085a0fb43ac810f02ba05ec14f807280a7000c23486110832465c4ff811100820fcc15f4031818a01bc00181bd08d2120c279851f0a46000402085fd234a153c03581110062187404983f30a7a014c01181cc812702740dc9284806306f48d2854f0906000402085fd08fa00fc23483f907de48f482e80930062462435987bf1715024e0de83ef07f2149c28f833b00060d0c24180410a4611a40988217080a024c110834b000217f430e929f004903160de81f7018a06a401f847d13060a2436091a51c42192c3b586890446054486241a985121b0401f91a512b627b420c87b4818b0a248d2814080df06f403781f705120aa2037c0c5037a46940a083f500dd050632586a311a501be0628485009a06f41fd91a5008200fc20081410032000c138828700de1ac435a855d0c8e143c42f821d24a20b92062c03f000606f4062827105120a0c483804108020fec1fa806f84a600042fe81a9037228dc03740c5837a0314154d1a504a600040de84690c96010435185fd243a0b140bc87bf05510b16000804108d2426470442c380820afe2fe861d166a04ea15dc8a903c60ae60ad925f02ad0ade0c3826a856b06e41b941bd81620ec40b481bd08d204b414d81a1090600540ed83c703ae0aae92f81ae854f4d446698532854b0f441cb42a3827a15920dec42502d20a6c096801f0906077400f812d091200fc2348783037a06c442f925f03a90a6e0b4814d00010a5e001828d0527028c30c428d83c623b44eb423383c6007c0518000838308a40ad83ef0213027c0e040238452056c084802303c6055c11981ff207e071c025925e84670a3411980b2851b08a4011801f0002042404181e3014613c2084c22902b60424059809f134108ce1148c8b02b50426291802382ae029c1038233039604246e3811b0526040c01185c724923c8c2d5857f0ace071a011c0a70046044414685ec8527029c0ab82290cea056a084c1870466072c0ab80a7040e08a40ad810901da071c13680350a6e1ae414680230aae02cc0db8d1f2436101415983ec8213029c0848156851f029c6b68eec851b04f46b6402f896a00ba140c4bb005d09f625b802e84f712cc0174279896200ba13bc4bd005d09d624e802e84e7161c01740358b7600d2136c5bd006909ae2df803484cf170401a425d8baa00d20d2c1a5006906760ce803484af152401a4081810205a205dc007017504a6045812884a7001c00a422987e6094c05983f9039a072c20482290cee10d419286a484a7010447483f3039610241fc81cc84a31eac0534249814e072c77481cc807b00f40b44233814e395c0ab422987f2073436f840907e6072a09bc6050d8204da102c0b1014d070602081cb259a072411d804103820812104d2dd05c24cc40008247266605a20e0c1cb00822a940e6823b03fa0cdc0e04205813e4cc40b441e1947205a20e7c01f0a32090c10286dc838b01a40b4419b8b3227ba09cc19b0272364416c8d9c827304e416e41c383a6081c0d641c1a5ba00020ddcf611eb2169474241b9869e0d340c5406f83220d3c0b9806f072106a60e481cb02b637ec0e6419b9dfa35ec16d8f0483334a640f2413b83c609344eb4119802205841a3806c822f007c07d8015045104162e1884b0f81025608b84c903b5016e0cd80348083016c001842f008210040e740418082071402d877d0491016e02081c50352016c0e08251039e02540008091105d025612881cf020a07840d48041038a016c0e08329005e0b9c92f86a1048e11a44cc8094820b04140e781c3005e06a402081c500b60704194924b000204648244105838604ec0dc8599000604ec0dc81c300b607040d48041038a10bc0488105000104ee0d48041038a016c33a81c080b7094c02d802f0a46161c0dc40f191da000202dc82f0082071412881cf0352094c2bf81e1046606e410380990386016c09d83471cee046c0cc84050376491c90583630412061c1e18883084603c431f8daa84a709440e78041038a06a40e18253046606e41038003085e016c2f4811b248e0822119c1c3003e0004119882e84a709440e78041038a094c69081b884a716640e14233849a0de498b88a88387000c0e18253085e08cc51e8d7284ab18ac0004253880209460d48251027701040e28409086a000c09d842e843f087c000425187ea0662124c3f3033100a632e8028848b19749e040018cba000204ec65d0139014e32e80528067197401940bb8cba02ea012c65d0049020e32e8082848719749ca40438cba010a043c65d010d045e32e811680eb197403a406f8cba01ba02ac65d00a9090632e86d6847b19743fc423b8cba4e3211cc65d16b508de32e9340846b197432a42338cba1a2a118c65d1d5508b632e8588844b197464b42218cba2f7a10dc65d11a9085632e88be8427197440442118cba0faa107c65d0f71083632e913c841719749c842098cba3d52102c65d0429043632e810c83fb) (q (ReplayFast.packedGroup 6 0x23a403a80410cf6233402b840f0006012c1f980bb030e14e44d0803103ea074c11a921906f2156408e937910d2025c935846d018d02ee202803107e6268411a817303f224a203ac53902a1015e018805702de405c06f405781420102018c04100ea015c01880a107ea10040c84057817600c61fa80d50062077c03a81ef008219ec15e90590ce219cc36e86a9098a170c02b83e08233471402040d58082471403a40318802010406a807502320504018815d0bfa087a0aec0d500ea19ec1ee414180821dfc0b4411987ea005402a80f382961b7a06ac3f503de005403a840103220ca4019869e80f3071c6b680f280eb0054081801503d60fd40c78075031e0d3c20083db22024d840d8403187ea151400a811900f206e42008141006203543fe403180f206e408c854508020574018817282bb06e42a28005028300c40d640d581aa06c208cc079002a063c0f780050315021600181ca80f3037c00a8003016605040e44015800602140ae8015014e01e41fa8ee9039501e60538157040e0a3a00ac08502ba05ec08c8015069e44040c6807903650636880834f212201e4452417b82ba05ec1fa818d031105ee042815d002a05ec008874100d905ee93789d303ad04660ae83f3023205ec0c6c9d300ed05ee143811987e60574105840102310576042800302ba071c0bd81b307e6062420082a882f7057400181c7003e000400a80b482bb005429c815c810b05ec00f8001010a07bc00181cd02c2405c880816f049a02ea0bdc16113a607b2042c003039a058400a83f30a72021400f8ed303d902160d680b5000100560018015039a02140d683f303de05ec107908282f7005404280bb880206b2042c01500060734234808507ea07bc0c69100810b000c00a8161041e495c13081ec802b000c04283f5002a071c20081b3031202ec0bd4015810a035c00a800084ab148c0d7418d848e093412a408584e20214155846913a60632155c2610109063600180a703ae06bc53d8e5b031a0002042c06d0e82004400f808484e3000c1f9822904e20624154c77d00d909c61f98003045209c4143829f8252495a143c003050e08a2138c3f3000608a41388287a1060494109427180ee098600f80d70001088e111807684a744040948378834f069c135424181d6283211cc4692695088e1038164843b09d40b4421b9fae3a5c2d28fd2836b058491381b484330dbc0f2813b2289085e12681ae83fb229c00040e981d200140b741f9856621a20ded2b5008106a60e68109257a008a0c0c04102b6072c03483dc82fb382402041178006045a0bdce65000105de0c7807502ee397a0b3c3f302cd05de88b813c82cf07540f5877d031d05460b0823902a1012e0e38539038e012c0aec0f90aa9054602585548283489c02041358556076a094c165024a062208bd31b0165043e1f881fc8217023c1354109839210340e640c1818217da083c32901d61a82010c0b302d200841ce40df80060732062c9230081030657b88b2817b084436f409d800608a2049c1ed0246067a024c01d01660fbc024407382d2000408383f90006000400e8073088605a2039c1b1114e02ca02cc0f92149015e0c3826c809b00748414049a106063a01fc09f0db900a6084815a803b047c00e83fb00060fe412083ef007e01040848029003e16c4000404381ae424201fc03f07de0fec0928165069e07e400e800307f209040208029259a4a7c1998043080a05a44ab8e6506860cdc000403f87de00741fd800307f2071c036803f064a062402681b7009101361fd8003003a0fe412093bd00810126120802905c500fe001801d038e0fec1f78189069e255c20283f9048200c694f8040803b31dc08d8e5f0092042a00cc5fd0c3a4ad40758236801f06f4018805900e6006c00c801d090a013402b91a51ca600fc37785990c161ac4172800f0c8d01ce03981bd0902016401f809301fa03dc52082590269024e0188073090606f42408059007e14bc285850f0c960a0c5204073800203ac0008031037a00fc00180b300e610642ec876b123a1ff4049812307f207aa049c03100e600fc8cb8907000602cc0008237263101ce0188003000201640de8073046e000c059847d007e29042cc860b0506034c08d855f152640ac3fe407388fa00c400180b300b206f401f8a410b320a0c05e80d300df40bc0c7405980b200c4299852b090a13cc4a88001043606f48d2854f04e629a4065811080d74cfc0204059837a142c287864b051201640de850b0a1e192c018856100d50166286803112a2000402c814724c603b4037857f0436171429e857a80df036c26e8059837a142c287864b00620164035c03f0a560a0c4f74059837a142c2878bb30c961434284803112a2000401f855d043614ac088828325b60eb2018c1bd00de03140188019090a01640268057234a050403580db0a42143c0a98073012629540bd409396e205dc266407382fa06041e78b7080d706f401891a502820a1c02b804d018a00fc035852901be397c2cc821900e638ec0be4073843240fa035c03109120004242806f1ca206f401f9251018218fc035801d0032006c130825f07e64f5a035c00308d20b0c09e8111098a014e15d84eb027500c6018806f1ca2000c0de8469234a153c0298529003e000420c919713fe010403583f3057e) (ReplayFast.packedGroup 6 0x342028001004207540ab840911da03a40b28b9511610086000802101220134020402188120034202810903962e540104055801a014c0228405000206b402a81b103a6103c208840d02e6000c0ad8b9500bb01940b488b10942127c02e4053808a00c40068001010a06b42078411000600340e989d7035a1a5c0ad811d0172092c12780a300a610ec101807e80a7275c03284f100a613f43724085808a00c40008013010a07640018157049a01b41b980b505161734491835306a213a4811872b249902160188001010a024c0018086812700c4000800304f60a32042c0010146497a022c03100f200340008013008a05bc0ef911701321b842e180a3002a131427740458002004c88b86e1027a170c98d804480f3003400981ad03a610dc1a381ff0dc206bc2e1903e808f004c03c9117008d01e600680131c0e445c09e931b01bd013600981dd1246011e09e8116806300040098047009a01e40798041010a00c4081911700d9021607592f480f30134006804700f206b40e9834704a901e602680010026000c2918069a22e443c09e809a809b013403c827900d101e603c804d008e000404288ed01620952042c085001a000c0e6840903950216001810f0026125c0068157021207340118d2104ea170c05381690dba19dc328819a80f30134023800100f206c4476810280f3013403ad183008101a60de8000809b011c24b800101d609f413d804d0006040c11b88a8809b148c14d8405009a000c14d8b950026003400081050352179c049404d801a0132023c497001a0fcc023829b009a0fcc00080eb00d2003488780750a4607ac081877d03a901d600681d703da000c3be822880d30854887852300ed01761c9824b049e01d408e815480b3004c95e80ec808f125c00683f304ea05a4023804d880a15141e18ca4808f125c13a81690026011c7e282d709ce013402c8cff005e09946db8e511fed01660bc816d01a5013616b84e705060a7414c829519fe02942808265120e329c6db4047801a0fcc000842726220a24215864b032e010499b914a803b046c11c400d87de004c00e800d0b3231dc12e805c803b0fe41f7801d001a0644001804d02b50076006801d00d2004a00ec04700f2004c006801d00b228e40fe407980060702023c013001a0f3c2cc8c77044e0eec28680c1076e053a006c00d00f2011c0428921033d02162e6808480f3011c2e683ef010a01da023c3ef001a011c02c800300260fe41fd8079008200a40dc809f08d2120c00c8000813f004c020813d022a046c1bb8131048e069c23384c5000242fc126814a812f04d40eb400d87de0032042c2730bcd01e6023852a801b0164023901f066e0fe4000800d016206ba006c04700060814126800d22020852023c0590006004c1fc8047147201e436083c9051207dc01b81430edd01e60238059247a004c1f78a39000219dc03c800304a2093415a404787f6000c1fc80470002021403c408783c604ec454408580f6028c0be824d057101ee05881da808f016428c804680f30fe40d789b70f5501b609e931880b301e4036834300b230ba03cc01307f2038414d800300020fbc02c8169008217fc0c08dd7049a48040d7406d879e0d5c108806d15b601ce070801280db14ac02cc013079e166463b850d00d201641dd83b707de04ba034cc770b320d0c1f7895703f6017202cc013121a01ca024c1b103ba02640ea4015827a0442009c01307de016400180490d2e0054014405980f201b402c8077031201a414f4059802601b402c83ef03110166009801d00b101b61a7806d06ea01a4009801d048901b603489d3009203fc036404b82d204b4221404980920f3c009404980f2012c0348049048e094a03cc3ef002501a61fd80128093004c1f78003038e012c009804907f23adc11d8069003e007401b87a907f609845108c2b1c0101a6001801307f2012c02080690396056c12392cd00f2072428c800080d305a4001801307f2010411d80692661012e001801300920fe48b580010096071c0d9824d00f600741f783b9031101ee009804922d60004001804b038e0fe40d9824d16f2167c787404b8092004c8b5800101ae012c5bc909080970124009916b0002035c113804b00f6004c00e8d770bed01ee009804922d6000406b85230bde122c07c8f1c80970124009834312ae089c00080d700060fe4106804b0bee14a4485923c8097004c00e8d76809301ec02489d3034101260098003009100c60018236802b0fe4009c0150062004c03d81030462016201fc0d70481004e0258013000600c4107805880270054018804b007e004c0428003013d0216042803108121b8c2e180458006008a009c04100ae19ec09283790dbe1024207817f1ce649bc08e937910d21aa4022866f08a61bb400990db0ea649ac90c8d0d0db901d619682030875015e02080a102c900fe00a803107e600fc0e98087134100fe001804b0062005408980230b8600fa025c04b008207a400a822500ae0fcc0b081b3065200c403681f30006071c0da86df0dba082404884050b9a0acc0008285034a24a2025c0150082012c0b0822500ae0fcc4d081b280af06240018161006201b43be81c680970104018867b00ae012c0bf81650006072c73981291cb649bc08e835110d2011423681490d3e1d3c072404b8082))) (q (ReplayFast.packedGroup 6 0x43434d812d00790056002800f0452000400f840927564ccc05e400f801a00141f98013001e023c0f883b3030a0e3400a400f800a00041e3852b000a0004009825b05f24dec1318170800b000c000800d000a003c03981de801f00340028001001e007c02e400f8082001400681ad001e05bc0f58013039a3bbc49185c307ea03b463d81ee801f00340f580990026497c2768469098a003c035813c801f004c2b4811b037e061c035826a800b00640008023003e004c007813d0042275c0f181dd008a00140ca89a11c0e079409b86db0479008601480190002008c00f8013001e04f4010802500920264013808280530004011801f0042074c08c81d4804f0114002819102e604dc02540258046004c007813d09e211a482d4023801e00640108013027a01ec01180b1012e075c2348099022a13b408d84c5056e06fa011c04d03a5008600780210026000409e8023004a016c1b38624804b003c00c8013027a03b413587cb19190086009800f027a0004010848119190086009800f027a006401082a3004a016c09f826b0a261d440e893591cbe032a012c0130002003c09e802318d90086009800f027a0084011c08b02150086009813318da0002007c021001e173410886dc801f003c000801f07ea0064010800d012a05a45d780408043006401080c503c5008600c85cd0a7a16a485c8001008245cc3348519033100660398000802f004c000812d03c1003e0068001071a173436e86e10a8a073c0194001804a443c00c83f5001e000420080030052005c0108194801f000400780230162000c2008217014d008e0588019804a000400780190026075c88b80030dc204f4053877d04860fcc01140258002003c0138025016200c40d7824d02010096006802507ea003c00b809480630004014c0a302f9009e1f980258032003c20480b100ed008e01380a68043005c00081e302764402007c00f0045007609e8044801f004c0068021003a151414d81f7001e416a011c0190042102400b8001008217f400e82930329008600980190b322bc200ec00307e60fd400b801d0042078c11982b88043000401083f3002e008c066821880470004010801301e20a6c0fb931a80430fcc1fa8017003200044eb80790246028c2028173045a2e5414d401d802600741f983f50006166400b8001002600840d889d702b6074c01180eb0146046c14b84f105461a9c0db92288043005c00c80010042011a011c017000206c44eb80eb01463f8200ec003003a0064000802500461024034804700aa074a012c0190002056c08380b28047005c0008191032a08540519308803b08a4200801900a6006400b80010efa065410a80a303790066006801907e607bc00181cd003a015c0b7401d88020066000800d035a00641fa81ef000639940e64019800600340d681cd00020934009800d02de005c0ef8a5705664c6c00986b9027a445c2e680191576426a00bc031001a005c00e80230f161d6a011c029004a016401181d280b300a400b8023009b1d040d740238006008c00e85cd0062000412688ed11520dcc13b9314805300941f98029009a0164204816480b30fcc0268029002e10243a08076809b005c00e85cd006200343c5857880530fcc012801d002e006421b838d044500760018013003a0fcc011813d002e000401384c90002004c0128017027a003400e83f30046009c98d81c2804f004c98d81ae8047005c012800d014e055c3a081cc803b005c032800d004a005c00e8077048607bc11180b6803b003400b801d0812017200ec059030e442200bc003002d0066006816f105607ba00bc01707e6148c1148019001a004c0378176803300040758074802f000c0098031001a166403380290032009c04680170112030c06780d10a4609bc1a484a702710066009819b0b32019c012800d00320734011804d0b86469c36e86770ca2071200cc0410a4600a4000824d0026006400e83788053004c2cc815b0346066c00d8013034600340d6802503a6019c0188001024605cc3be8191005204f42e691172136101429b857d030e1fac0a385970e7900a600980010ac60d9423481690536413a012c029004a0272014c06d07ea00940018523005101b61fa802500cb000c0068248804b01a40328041080200041fa836f0062004c0368191004a01dc139875b027a2f3c646406d8812445c2048013027a323423489b3044101a642f801280cb0fd400681ef0002100473281ac80bb4f440f6403180621004000805d00ca09341c9827b11510196006803107ea004c0d681911dd2217c0d7405d80ba000c114815a80bb000c018801310be00c41fa81cb001a0734204801300d20002026c00d035100c60018031001a0fcc114804d02de07bc02bc34f001a004c1ba882b023604f42b280450afe1f740f6404d8062084c01882290efa00c4114804d07e6000416b869700ba1014091818b00ae087202ec065086a10dc36f820104061414057404d80620fcc000804d000608a4029877d031e048c0c5805d00661b7a02ec001080a103c208805d00af0a2424b89ed12350156077843680a70fcc02b81d4809b00341f9801302de07ac0f7882b01fe04f40f6809d008b20940094031806200040068013008a014c02a802102de07ac0ef8003039a23b4126806d05ce1a6485c40218006) (q (ReplayFast.packedGroup 5 0xce0c182ae805b00240b18020803f14e42e4857a803b098c0314011895612b401680db02a500260188009000200f481280c9003a01f4004801104d2096401e8001004215fc29588510c7e14cc54e91e90742211c83e803b14d2095c088401d801200441318001007a032400e401180420024315803d002611a4010857f21221f74008401d802e1bea004c03d001200e40188021000615fc00e801f014e00cc604803f17fd00ce13a8043008a300c46f8949025a19fc1ce8127024245140278636803f0074010857f0b92007c024880715b10076010857f0fba012400c40098072008401e857f00121f7402180188013002401080470071002601c803d0012274c5694009807a000c0048807014d0026206800f0d621a5c01e804100624bf42e185c9010225242e68275001200d4019819d003a3ef201cc03d0082004401c802080930084023c57f0085005e07e8016808b2b5401f8ad28083004c010403d8046008201dc0e70cfe216a019d07b235e0442002c005054d001e00287c88003001c00040318cfa0002017c005070100a6002849a804f001447940238b3a0002010c6d9000100760028426803300145ab4017800a0d22009c59b000100361ea800080174c1c000400580020f441f78004801300ec008400580120004002924f0bea0fec0ff80190afe10c400581250bda2492005c001001a493c2bf85ed00210026000800501f6493c2fa80090a66142c0b58175189a38341408e108013000492781750025001600080050cfa0d0c01086a5089a147c9d44005803a00041fd852b10a2001423484f709e6005c56283f9089a02fc57f8831045606ac06e84fb05a2317413686d30d5e009c31284450542008c0058f531be6169400482811cfe18c475940099ea600240f381bb00c20c2c1e540238002493c2bf90910045009e1fd8003001a45ec0c9879f13d20a4402887df0de2017a002c52b07f6001407b853301ba0fe411f40058002001400786bf0c8a03f4095400f8da60002002c85107f61d1407a800f20d6142c0d5800504d900962d382c1005e3122011c00d00222b0c2e58b0a8043000408f83431886004a00fc27520a1007608f800080330004927857f0006047c3ee80a6802700049838012802f0f04000401580561ea4189401380023174152400f9ba614aa002c0050155003644c8000800b1f34017821a8003000c0028229001a0fcc000800f003e18440098041002a139c20080e302ce046c00b867b06f221a4841869d045e07bc0b288e9086602b200ac041000a08a4007800d07e6004c00a81df03de248c00e4015801e004c000800507e6007c00a818f0066) (ReplayFast.packedGroup 4 0x3400580050042008c0048001028e15fc01c8003001e001c00f8ad2801f00e400180050042008c000857f0fba0062003c009001e1ac493192fd0b86173401a400381ae0014004802124c6057c0ac81630046004c01880110002000c01380a7002a001c15782ad067e091c8798037144200944a64007802a001400786b3004200240af815902c6008c009803100220004001801724c6000419f83450672001c148814d0036064c4cb80a90049005600280090042498c0af815902c6008c0098031002200040e88015003a0ce4148802903260fd40178fef19ea0a047fb4015801200840ac815f24c60744002800f0d62058c01180130062000400182af055a00cc19c8015006e00a41fa8d61144200bc01a85cd1fe9009e0048021028e15fc00f401d800a002401081630062000400186fb056209fc190825f1941005e37d82b101b20c840a9825f0f51001e823926300020cfc1a28339052200a400d819307da02a40038ff6800b00ac0108023005a032400282af003a005a002c0090042008c4288153002645ec96b80050c7e032401880110056057c0ac9263005a000c15782ad002a03f4013840107e62a74012800704ce01c40a2402b8062008400480230076054c01580c9052100ee010802310a1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36925 : (runProg 6 (evenMask 217) (s36925,get4 s36925 0) p36925).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h76 h84 h94 h100 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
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
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36925 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4288,Z7781,(R u1 Z4 1)⟩,⟨Z761,(R Z5288 u117 117),Z761,Z761⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5839 u117 117),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u57 Z2521 57),Z7110,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4474 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z945 84),Z5409,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1746,Z6771,Z1746,Z1746⟩,⟨(R u63 Z2836 63),Z7328,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4687,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1137 7),(R Z5529 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),Z6855,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3373,Z7511,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z596 76),Z5014,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1322,(R Z5669 u100 100),Z1322,Z1322⟩,⟨(R u43 Z2243 43),(R Z6961 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3795,Z7654,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4322 u100 100),(R Z7817 u116 116),(R u65 Z26 65)⟩,⟨(R u76 Z797 76),Z5321,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1590,Z5866,Z1590,Z1590⟩,⟨Z2596,Z7155,Z2596,Z2596⟩⟩,⟨⟨Z271,(R Z4508 u100 100),Z271,Z271⟩,⟨(R u84 Z1008 84),Z5438,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u43 Z1782 43),(R Z6791 u116 116),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z7362,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z450,Z4926,Z450,Z450⟩,⟨(R u71 Z1174 71),Z5578,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 Z2064 104),(R Z6879 u116 116),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3427,(R Z7550 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z638,(R Z5043 u117 117),Z638,Z638⟩,⟨Z1379,(R Z5696 u100 100),Z1379,Z1379⟩,⟨Z2295,Z6991,Z2295,Z2295⟩,⟨Z4067,(R (R Z7695 u28 28) u116 116),Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4371,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z854 65),(R Z5355 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1637,Z6728,Z1637,Z1637⟩,⟨Z2657,Z7220,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z317 7),Z4580,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1041,Z5466,Z1041,Z1041⟩,⟨Z1834,Z6815,Z1834,Z1834⟩,⟨(R u121 Z3059 121),Z7404,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z484,Z4950,Z484,Z484⟩,⟨Z1223,Z5611,Z1223,Z1223⟩,⟨(R u121 Z2115 121),Z6897,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3500,Z7597,Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5214,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1427,Z5741,Z1427,Z1427⟩,⟨(R Z2347 u125 125),(R Z7020 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z4112,(R Z7737 u28 28),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4413,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z902 84),(R Z5378 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1700 65),Z6752,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2678,(R Z7288 u116 116),Z2678,Z2678⟩⟩,⟨⟨Z334,Z4650,Z334,Z334⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5499 u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R Z1921 u117 117),(R Z6837 u116 116),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z7453,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z580 76),Z4981,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u121 Z1271 121),(R Z5639 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2177,Z6928,Z2177,Z2177⟩,⟨Z3613,(R Z7630 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z720 7),(R Z5253 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5780,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7062,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨(R Z4240 u117 117),(R Z7758 u28 28),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4295,(R Z7792 u116 116),(R u1 Z12 1)⟩,⟨Z778,Z5296,Z778,Z778⟩,⟨(R u63 Z1557 63),Z5844,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2542 121),Z7127,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4486 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z952 84),(R Z5419 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1758,Z6776,Z1758,Z1758⟩,⟨Z2858,Z7334,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z418 65),Z4700,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),Z5545,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6860,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3382,Z7521,Z3382,Z3382⟩⟩,⟨⟨Z606,Z5019,Z606,Z606⟩,⟨(R Z1338 u122 122),(R Z5682 u100 100),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u43 Z2248 43),(R Z6969 u116 116),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3825,Z7659,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4332,Z7827,(R u65 Z30 65)⟩,⟨Z808,Z5333,Z808,Z808⟩,⟨(R Z1602 u127 127),Z6715,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7173,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z294,Z4535,Z294,Z294⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5444 u100 100),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1814 u100 100),Z6797,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2946 57),(R Z7368 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4932,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1197,(R Z5587 u100 100),Z1197,Z1197⟩,⟨(R u104 Z2076 104),Z6884,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3445,Z7572,Z3445,Z3445⟩⟩,⟨⟨Z647,Z5048,Z647,Z647⟩,⟨Z1387,(R (R Z5702 u100 100) u117 117),Z1387,Z1387⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6997 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z4078,(R Z7703 u116 116),Z4078,Z4078⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4384,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z869,(R (R Z5359 u100 100) u117 117),Z869,Z869⟩,⟨(R u94 Z1646 94),Z6732,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R Z2661 u116 116),(R Z7254 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4623,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1054,Z5471,Z1054,Z1054⟩,⟨Z1876,(R Z6819 u28 28),Z1876,Z1876⟩,⟨(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),Z7416,(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R Z514 u12 12),Z4956,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1232,Z5615,Z1232,Z1232⟩,⟨(R u121 Z2128 121),Z6901,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3506,Z7604,Z3506,Z3506⟩⟩,⟨⟨(R u94 Z684 94),(R Z5223 u100 100),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5750,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u63 (R u43 Z2407 43) 63),(R Z7034 u116 116),(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,⟨Z4192,(R Z7741 u28 28),Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4424 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z906 84),(R Z5393 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1712,Z6756,Z1712,Z1712⟩,⟨Z2731,(R Z7297 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R u7 Z339 7),Z4655,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1103,(R Z5509 u100 100),Z1103,Z1103⟩,⟨Z1931,(R Z6841 u28 28),Z1931,Z1931⟩,⟨Z3321,Z7461,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z584 76),Z4989,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u121 Z1279 121),Z5645,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6937,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3644,Z7636,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z733 71),Z5261,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u94 Z1481 94),Z5786,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7072 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z4248,(R (R Z7766 u28 28) u116 116),Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4306,(R Z7796 u116 116),(R u1 Z17 1)⟩,⟨(R Z783 u12 12),Z5301,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u63 Z1563 63),Z5850,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2560,(R (R Z7135 u28 28) u116 116),Z2560,Z2560⟩⟩,⟨⟨Z247,(R Z4492 u100 100),Z247,Z247⟩,⟨Z969,Z5425,Z969,Z969⟩,⟨(R Z1762 u100 100),Z6782,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7352,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4712 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),Z5563,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),Z6865,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3388,(R Z7528 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z621,Z5033,Z621,Z621⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z5687 u100 100),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨Z2256,Z6975,Z2256,Z2256⟩,⟨Z3914,Z7669,Z3914,Z3914⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4348,Z7831,(R u65 Z34 65)⟩,⟨(R u1 Z823 1),Z5344,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1606,Z6719,Z1606,Z1606⟩,⟨Z2620,Z7181,Z2620,Z2620⟩⟩,⟨⟨Z298,Z4558,Z298,Z298⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5449 u100 100),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1820,Z6806,Z1820,Z1820⟩,⟨(R u121 Z2956 121),(R Z7381 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4940 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1205 u20 20),(R Z5592 u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u104 Z2080 104),Z6888,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3469,(R Z7588 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z652,(R Z5196 u100 100),Z652,Z652⟩,⟨Z1391,Z5712,Z1391,Z1391⟩,⟨Z2332,Z7002,Z2332,Z2332⟩,⟨Z4099,(R Z7716 u116 116),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4400,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z885 u20 20),Z5366,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1663 1),Z6741,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,Z7262,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z326 71),Z4631,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1073 u117 117),Z5486,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1894,Z6825,Z1894,Z1894⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7432 u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z531,(R Z4962 u117 117),Z531,Z531⟩,⟨(R u57 Z1244 57),(R Z5628 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2145,Z6916,Z2145,Z2145⟩,⟨Z3522,Z7614,Z3522,Z3522⟩⟩,⟨⟨(R Z700 u110 110),Z5237,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u84 Z1438 84),Z5769,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u63 (R u43 Z2420 43) 63),Z7046,(R u63 (R u43 Z2420 43) 63),(R u63 (R u43 Z2420 43) 63)⟩,⟨Z4204,(R Z7747 u28 28),Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4443,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z917,Z5398,Z917,Z917⟩,⟨Z1724,Z6761,Z1724,Z1724⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7301,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z362 71),Z4668,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 Z1110 94),Z5515,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R Z6846 u28 28) u116 116),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3326,(R Z7484 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z588 76),(R Z4997 u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1296,(R Z5657 u100 100),Z1296,Z1296⟩,⟨(R u43 Z2198 43),Z6942,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3661,(R Z7645 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z742 71),Z5266,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5821,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2487,Z7076,Z2487,Z2487⟩,⟨Z4263,Z7770,Z4263,Z4263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4316,Z7802,(R u65 Z21 65)⟩,⟨(R u76 Z791 76),Z5310,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1581,(R Z5857 u117 117),Z1581,Z1581⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7145,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z267,(R (R Z4498 u100 100) u117 117),Z267,Z267⟩,⟨(R u84 Z1001 84),Z5433,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u43 Z1767 43),Z6786,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨Z2885,(R Z7356 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z436,Z4724,Z436,Z436⟩,⟨(R u71 Z1167 71),(R Z5568 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2022 71),Z6870,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3415,Z7532,Z3415,Z3415⟩⟩,⟨⟨Z629,(R Z5038 u117 117),Z629,Z629⟩,⟨Z1372,(R Z5691 u100 100),Z1372,Z1372⟩,⟨(R u76 Z2281 76),(R Z6982 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z4059,(R Z7687 u116 116),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4358,(R Z7849 u116 116),(R u1 Z38 1)⟩,⟨(R u65 Z847 65),(R Z5348 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6723,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2651,(R Z7200 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z308 7),Z4568,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1028,Z5454,Z1028,Z1028⟩,⟨Z1827,Z6810,Z1827,Z1827⟩,⟨(R u121 Z2963 121),(R Z7393 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4945,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u84 Z1215 84),(R Z5596 u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6892,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3489,(R Z7593 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z663,(R Z5204 u117 117),Z663,Z663⟩,⟨(R u76 Z1423 76),(R Z5734 u117 117),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7009,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z4104,(R Z7732 u116 116),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4407 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z894 84),Z5371,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1692 65),Z6748,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2671,Z7274,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z330 71),Z4642,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1077,Z5494,Z1077,Z1077⟩,⟨Z1902,Z6830,Z1902,Z1902⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7446 u28 28),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z576 76),Z4971,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u57 Z1253 57),Z5633,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6923,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3547,(R Z7621 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z713 7),(R Z5248 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1461,Z5774,Z1461,Z1461⟩,⟨(R Z2449 u107 107),(R Z7058 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z4227,(R (R Z7752 u28 28) u116 116),Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4456 u117 117),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z941 u20 20),Z5403,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1734,Z6766,Z1734,Z1734⟩,⟨Z2826,Z7313,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z368 71),(R Z4680 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1125 u118 118),(R Z5524 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6850,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3355,(R Z7502 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z592 76),Z5006,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5665 u100 100),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R u43 Z2210 43) u59 59) u171 171),Z6951,(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R (R u43 Z2210 43) u59 59) u171 171)⟩,⟨Z3668,(R (R Z7650 u28 28) u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u71 Z749 71),(R Z5273 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5830,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨Z2507,(R Z7097 u28 28),Z2507,Z2507⟩,⟨Z4272,Z7775,Z4272,Z4272⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4291,Z7784,(R u1 Z5 1)⟩,⟨Z772,Z5290,Z772,Z772⟩,⟨(R u94 Z1547 94),Z5840,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u57 Z2522 57),(R Z7118 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4476 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z947 84),Z5410,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1755,Z6772,Z1755,Z1755⟩,⟨Z2838,Z7329,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z392 1),Z4688,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1139 7),(R Z5530 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),Z6856,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3375,Z7513,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z597 76),Z5015,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u94 Z1325 94),(R Z5670 u100 100),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u43 Z2244 43),Z6962,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3800,Z7656,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4323 u100 100),Z7819,(R u65 Z27 65)⟩,⟨(R u76 Z801 76),Z5325,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1591,(R Z5869 u117 117),Z1591,Z1591⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7156 u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z272,Z4516,Z272,Z272⟩,⟨(R u84 Z1010 84),(R Z5439 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1788,Z6792,Z1788,Z1788⟩,⟨(R u104 Z2914 104),Z7363,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z458,Z4927,Z458,Z458⟩,⟨(R u71 Z1175 71),Z5579,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 Z2070 104),Z6880,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3428,(R Z7562 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z641,Z5044,Z641,Z641⟩,⟨Z1381,(R (R Z5698 u100 100) u117 117),Z1381,Z1381⟩,⟨Z2308,(R Z6992 u28 28),Z2308,Z2308⟩,⟨Z4068,(R Z7696 u28 28),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4372,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),(R Z5356 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1638,(R Z6729 u116 116),Z1638,Z1638⟩,⟨Z2658,(R Z7225 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z318 71),Z4583,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1044,Z5468,Z1044,Z1044⟩,⟨Z1838,(R Z6816 u116 116),Z1838,Z1838⟩,⟨(R (R Z3069 u107 107) u127 127),Z7408,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z486,Z4952,Z486,Z486⟩,⟨(R u84 Z1226 84),Z5612,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2117 121),Z6898,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3501,Z7598,Z3501,Z3501⟩⟩,⟨⟨Z679,Z5217,Z679,Z679⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5744,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2401,Z7021,Z2401,Z2401⟩,⟨Z4114,(R Z7738 u28 28),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4415,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z903 84),Z5380,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1701 65),Z6753,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2680,(R Z7290 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z335 7),Z4651,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5501,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R Z1922 u117 117),Z6838,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7454,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z581 76),Z4983,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u121 Z1274 121),Z5641,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6934,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3633,Z7631,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z722 7),(R Z5255 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u94 Z1475 94),Z5781,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2454,Z7064,Z2454,Z2454⟩,⟨Z4245,(R Z7763 u28 28),Z4245,Z4245⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4296,Z7793,(R u1 Z13 1)⟩,⟨(R Z779 u12 12),Z5298,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1558,Z5845,Z1558,Z1558⟩,⟨(R u121 Z2547 121),(R Z7128 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4488 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z954,Z5421,Z954,Z954⟩,⟨(R Z1759 u100 100),(R Z6777 u116 116),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7336,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4702,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),Z5546,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6861 u116 116),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3384,(R Z7522 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z609,Z5029,Z609,Z609⟩,⟨Z1341,(R (R Z5683 u100 100) u117 117),Z1341,Z1341⟩,⟨(R u43 Z2250 43),Z6971,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3854,Z7660,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4340,(R Z7828 u116 116),(R u65 Z31 65)⟩,⟨Z811,Z5338,Z811,Z811⟩,⟨(R Z1603 u127 127),Z6716,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7176,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z295,(R Z4540 u117 117),Z295,Z295⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5446 u100 100),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6798,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z2947 57),Z7370,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4933 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1198,(R Z5588 u100 100),Z1198,Z1198⟩,⟨(R u104 (R Z2077 u100 100) 104),Z6885,(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨Z3446,Z7577,Z3446,Z3446⟩⟩,⟨⟨Z649,Z5049,Z649,Z649⟩,⟨Z1388,(R (R Z5703 u100 100) u117 117),Z1388,Z1388⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6998 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z4082,Z7705,Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4392,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z873,(R Z5360 u100 100),Z873,Z873⟩,⟨Z1649,Z6733,Z1649,Z1649⟩,⟨(R Z2662 u116 116),(R (R Z7255 u28 28) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4624,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1060,Z5481,Z1060,Z1060⟩,⟨Z1879,Z6820,Z1879,Z1879⟩,⟨(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R Z7421 u116 116),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z520 76),Z4958,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1235,Z5625,Z1235,Z1235⟩,⟨(R Z2131 u107 107),(R Z6907 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3517,Z7605,Z3517,Z3517⟩⟩,⟨⟨(R u94 Z686 94),Z5225,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u84 Z1435 84),Z5761,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u43 Z2412 43),Z7035,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z4194,(R Z7742 u28 28),Z4194,Z4194⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4431,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,Z5394,Z909,Z909⟩,⟨Z1713,Z6757,Z1713,Z1713⟩,⟨Z2735,Z7298,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z340 7),Z4656,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u94 Z1104 94),Z5511,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6842 u28 28),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3322,(R Z7466 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z585 76),(R Z4992 u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u121 Z1280 121),(R Z5647 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6938,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3645,Z7639,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z736 71),Z5262,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1487,Z5817,Z1487,Z1487⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z7073,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4256,(R Z7767 u28 28),Z4256,Z4256⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4307,Z7797,(R u1 Z18 1)⟩,⟨(R Z784 u12 12),Z5304,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u63 Z1566 63),(R Z5853 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2563,Z7137,Z2563,Z2563⟩⟩,⟨⟨Z261,(R Z4494 u100 100),Z261,Z261⟩,⟨(R u84 Z997 84),Z5426,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1763,(R Z6783 u28 28),Z1763,Z1763⟩,⟨(R Z2876 u127 127),(R Z7353 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4715 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),Z5564,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),Z6866,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3390,(R (R Z7529 u28 28) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z623,Z5034,Z623,Z623⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z5688 u100 100),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨Z2259,Z6976,Z2259,Z2259⟩,⟨Z3955,(R Z7671 u116 116),Z3955,Z3955⟩⟩⟩,⟨⟨⟨Z35,Z4350,(R Z7832 u116 116),Z35⟩,⟨(R u65 Z840 65),Z5345,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1614,Z6720,Z1614,Z1614⟩,⟨Z2623,Z7185,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z304 7),Z4560,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1023,(R (R Z5450 u100 100) u117 117),Z1023,Z1023⟩,⟨Z1821,Z6807,Z1821,Z1821⟩,⟨(R u121 Z2957 121),Z7382,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z473,Z4941,Z473,Z473⟩,⟨(R Z1207 u20 20),(R Z5593 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6889,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z3470,(R Z7589 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z653,Z5198,Z653,Z653⟩,⟨Z1392,(R Z5713 u117 117),Z1392,Z1392⟩,⟨Z2334,Z7003,Z2334,Z2334⟩,⟨Z4100,Z7717,Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4402,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z887 u20 20),Z5367,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1666 1),Z6744,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2667,(R Z7263 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z327 71),Z4632,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1074 u117 117),Z5488,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1895,Z6826,Z1895,Z1895⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7437,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z545 u107 107),Z4964,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u57 Z1245 57),Z5629,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2151,Z6919,Z2151,Z2151⟩,⟨Z3524,Z7615,Z3524,Z3524⟩⟩,⟨⟨Z705,(R Z5243 u117 117),Z705,Z705⟩,⟨(R u76 Z1439 76),(R Z5770 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2429,(R Z7051 u116 116),Z2429,Z2429⟩,⟨(R Z4208 u100 100),(R Z7748 u28 28),(R Z4208 u100 100),(R Z4208 u100 100)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4450,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z928,(R Z5399 u117 117),Z928,Z928⟩,⟨Z1726,(R Z6762 u116 116),Z1726,Z1726⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7303,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z363 71),Z4674,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1114,Z5516,Z1114,Z1114⟩,⟨(R u104 Z1951 104),(R Z6847 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3351,(R Z7491 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4998 u100 100) u117 117),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5658 u100 100),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2202 43),Z6943,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3663,(R Z7646 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z745 71),Z5270,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5823,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u104 Z2489 104),Z7078,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z4264,Z7772,Z4264,Z4264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4319,(R Z7806 u116 116),(R u65 Z22 65)⟩,⟨Z794,(R Z5315 u100 100),Z794,Z794⟩,⟨Z1582,(R Z5858 u117 117),Z1582,Z1582⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7150 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z268,(R (R Z4500 u100 100) u117 117),Z268,Z268⟩,⟨(R u84 Z1002 84),Z5435,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u43 Z1770 43),Z6787,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z7358 u28 28),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z440,Z4921,Z440,Z440⟩,⟨(R u71 Z1169 71),Z5570,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2023 71),Z6871,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3422,Z7538,Z3422,Z3422⟩⟩,⟨⟨Z632,Z5039,Z632,Z632⟩,⟨Z1373,(R Z5693 u100 100),Z1373,Z1373⟩,⟨(R u76 Z2284 76),Z6983,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z4060,(R Z7690 u28 28),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4360,(R Z7851 u116 116),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),Z5350,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6724,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2652,(R Z7205 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z314 7),Z4571,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1030,(R Z5460 u117 117),Z1030,Z1030⟩,⟨Z1828,Z6811,Z1828,Z1828⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7396,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 Z480 76),Z4946,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1217,Z5606,Z1217,Z1217⟩,⟨(R u57 Z2089 57),Z6893,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3491,(R Z7594 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5206,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1424,Z5736,Z1424,Z1424⟩,⟨(R (R Z2344 u110 110) u125 125),Z7016,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R Z4107 u117 117),(R Z7733 u28 28),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨Z87,(R Z4408 u117 117),Z87,Z87⟩,⟨Z897,Z5375,Z897,Z897⟩,⟨(R u65 Z1694 65),Z6749,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2672,Z7275,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z331 71),Z4643,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1079,(R Z5495 u117 117),Z1079,Z1079⟩,⟨Z1908,Z6831,Z1908,Z1908⟩,⟨(R u63 Z3231 63),(R Z7449 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u76 Z577 76),Z4972,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u57 Z1254 57),(R Z5634 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6924,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3548,Z7622,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z714 7),(R Z5250 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5775 u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2450 u107 107) u127 127),Z7059,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z4234,(R Z7753 u28 28),Z4234,Z4234⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4463,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z942 u20 20),(R Z5404 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1738,Z6767,Z1738,Z1738⟩,⟨(R u63 Z2827 63),(R Z7322 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4684,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1129,(R Z5525 u100 100),Z1129,Z1129⟩,⟨Z1977,Z6852,Z1977,Z1977⟩,⟨Z3357,Z7503,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z593 76),Z5007,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1316,(R Z5666 u100 100),Z1316,Z1316⟩,⟨(R (R (R u43 Z2212 43) u59 59) u171 171),Z6952,(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R (R u43 Z2212 43) u59 59) u171 171)⟩,⟨Z3670,(R Z7651 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u71 Z751 71),Z5274,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z5833 u117 117),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R u57 Z2509 57),Z7100,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4276,Z7778,Z4276,Z4276⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4292,(R Z7785 u116 116),(R u1 Z6 1)⟩,⟨Z773,Z5293,Z773,Z773⟩,⟨Z1553,Z5841,Z1553,Z1553⟩,⟨(R u121 Z2535 121),Z7121,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4483 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z948 84),(R Z5413 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1756,Z6773,Z1756,Z1756⟩,⟨Z2848,(R Z7330 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u1 Z398 1),(R Z4696 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),Z5540,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),Z6857,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3376,Z7515,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z598 76),Z5016,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u94 Z1326 94),(R Z5680 u100 100),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u43 Z2245 43),Z6964,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3823,Z7657,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4324 u100 100),(R Z7821 u116 116),(R u65 Z28 65)⟩,⟨(R u76 Z802 76),(R Z5328 u100 100),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1600,Z6713,Z1600,Z1600⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7168 u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z292,Z4524,Z292,Z292⟩,⟨(R u84 Z1013 84),Z5441,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1803,Z6794,Z1803,Z1803⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7364,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z459,Z4930,Z459,Z459⟩,⟨Z1182,(R Z5582 u117 117),Z1182,Z1182⟩,⟨(R u104 Z2071 104),(R Z6881 u116 116),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3441,(R Z7568 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z644,Z5045,Z644,Z644⟩,⟨Z1384,(R Z5699 u100 100),Z1384,Z1384⟩,⟨Z2310,(R Z6994 u28 28),Z2310,Z2310⟩,⟨Z4071,Z7698,Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4376 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z859,(R Z5357 u100 100),Z859,Z859⟩,⟨(R u94 Z1643 94),Z6730,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2659,Z7247,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z319 71),Z4584,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1046,(R Z5469 u117 117),Z1046,Z1046⟩,⟨Z1871,Z6817,Z1871,Z1871⟩,⟨Z3071,(R Z7409 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z491,Z4953,Z491,Z491⟩,⟨(R u84 Z1227 84),(R Z5613 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2119 121),(R Z6899 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3503,Z7602,Z3503,Z3503⟩⟩,⟨⟨Z680,(R Z5218 u117 117),Z680,Z680⟩,⟨(R u84 Z1429 84),Z5745,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u43 Z2402 43),(R Z7025 u116 116),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z4115,(R (R Z7739 u28 28) u116 116),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4416,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z904 84),Z5390,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1703 65),(R Z6754 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2683,Z7294,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z336 7),Z4652,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5504 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R Z1923 u117 117),(R Z6839 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3318,Z7458,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z582 76),Z4984,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u121 Z1276 121),(R Z5643 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6935,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3635,(R Z7633 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z723 7),(R Z5256 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u94 Z1476 94),(R Z5783 u117 117),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2461,Z7067,Z2461,Z2461⟩,⟨Z4246,(R (R Z7764 u28 28) u116 116),Z4246,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4300 u117 117),(R Z7794 u116 116),(R u1 Z14 1)⟩,⟨(R Z780 u12 12),(R Z5299 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u63 Z1560 63),(R Z5847 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2548 121),(R Z7130 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4489 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z958,Z5423,Z958,Z958⟩,⟨(R Z1760 u100 100),Z6780,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7343 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4703,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),Z5548,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6862,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3385,(R Z7525 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z615,Z5030,Z615,Z615⟩,⟨Z1353,(R Z5684 u100 100),Z1353,Z1353⟩,⟨Z2253,(R Z6972 u28 28),Z2253,Z2253⟩,⟨Z3866,(R Z7665 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4343,Z7829,(R u65 Z32 65)⟩,⟨(R u1 Z814 1),(R Z5340 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1604 u127 127),Z6717,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2613,(R Z7178 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z296,Z4547,Z296,Z296⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5447 u100 100),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6802,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z7377,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨(R u76 Z467 76),Z4935,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1202,(R Z5590 u100 100),Z1202,Z1202⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6886,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z3447,(R Z7578 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z650,(R Z5052 u117 117),Z650,Z650⟩,⟨Z1389,(R Z5705 u100 100),Z1389,Z1389⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z6999 u28 28) u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z4084,(R Z7710 u116 116),Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4396,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z882,(R Z5361 u100 100),Z882,Z882⟩,⟨(R Z1657 u128 128),(R Z6738 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2663 u116 116),(R Z7256 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4626,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1070,Z5482,Z1070,Z1070⟩,⟨Z1888,Z6822,Z1888,Z1888⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7424 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z522 76),Z4959,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u57 Z1239 57),Z5626,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,Z6910,Z2136,Z2136⟩,⟨Z3519,(R Z7610 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u94 Z692 94),Z5233,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u76 Z1436 76),Z5766,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u63 (R u43 Z2413 43) 63),(R Z7036 u116 116),(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,⟨Z4196,(R Z7745 u28 28),Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4432,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z910,Z5395,Z910,Z910⟩,⟨Z1717,Z6758,Z1717,Z1717⟩,⟨Z2738,Z7299,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z342 7),Z4666,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1105,Z5513,Z1105,Z1105⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6844 u28 28),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3323,Z7470,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z586 76),(R Z4995 u100 100),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1282,(R Z5648 u117 117),Z1282,Z1282⟩,⟨(R u43 Z2194 43),Z6939,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3649,Z7642,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z739 71),Z5263,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1499 u125 125),Z5818,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z7074,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4259,(R (R Z7768 u28 28) u116 116),Z4259,Z4259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4308,Z7799,(R u65 Z19 65)⟩,⟨(R u76 Z785 76),Z5305,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1574,Z5854,Z1574,Z1574⟩,⟨Z2564,Z7138,Z2564,Z2564⟩⟩,⟨⟨Z264,(R Z4495 u100 100),Z264,Z264⟩,⟨(R u84 Z998 84),Z5429,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1764 u100 100),Z6784,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7354 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4716 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),Z5566,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),(R Z6867 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3412,(R Z7530 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z625,Z5036,Z625,Z625⟩,⟨Z1369,(R (R Z5689 u100 100) u117 117),Z1369,Z1369⟩,⟨(R Z2268 u12 12),Z6978,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3966,Z7672,Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4352,(R Z7838 u116 116),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),Z5346,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6721 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2632,Z7193,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z305 7),Z4562,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1025,(R Z5451 u100 100),Z1025,Z1025⟩,⟨Z1822,(R Z6808 u28 28),Z1822,Z1822⟩,⟨(R u121 Z2961 121),Z7387,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z476,Z4942,Z476,Z476⟩,⟨(R u84 Z1209 84),(R (R Z5594 u100 100) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u104 (R Z2082 u100 100) 104),Z6890,(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨Z3471,(R Z7590 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z654,Z5201,Z654,Z654⟩,⟨Z1393,Z5715,Z1393,Z1393⟩,⟨Z2336,Z7006,Z2336,Z2336⟩,⟨Z4102,Z7722,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4403,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z891 84),Z5368,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1672 1),Z6745,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,Z7265,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z328 71),(R Z4636 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1075 u117 117),Z5491,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1897,Z6828,Z1897,Z1897⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7442 u116 116),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u76 Z573 76),Z4966,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1248 57),Z5630,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6920,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3545,(R Z7616 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z707 7),Z5245,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5771,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2431,Z7055,Z2431,Z2431⟩,⟨Z4216,(R Z7750 u28 28),Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4452,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z938 u20 20),Z5400,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1729,Z6763,Z1729,Z1729⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7305 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4675,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u94 Z1116 94),Z5519,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u104 Z1954 104),Z6848,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3352,Z7492,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z590 76),(R Z4999 u100 100),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5661 u100 100),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u43 Z2204 43),(R Z6944 u116 116),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3665,(R Z7648 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z746 71),Z5271,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5824 u117 117),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u104 Z2498 104),Z7081,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R Z4266 u100 100),Z7773,(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4320,(R Z7813 u116 116),(R u65 Z23 65)⟩,⟨(R u76 Z795 76),Z5319,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1584,Z5860,Z1584,Z1584⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7152,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z269,(R Z4504 u100 100),Z269,Z269⟩,⟨(R u84 Z1004 84),Z5436,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u43 Z1773 43),Z6789,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7359 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z446,Z4924,Z446,Z446⟩,⟨(R u71 Z1171 71),Z5574,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z2058 104),(R Z6872 u116 116),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3424,Z7542,Z3424,Z3424⟩⟩,⟨⟨Z635,Z5040,Z635,Z635⟩,⟨Z1375,(R (R Z5694 u100 100) u117 117),Z1375,Z1375⟩,⟨(R u76 Z2287 76),Z6985,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z4063,(R Z7691 u28 28),Z4063,Z4063⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4362,(R Z7852 u116 116),(R u1 Z40 1)⟩,⟨(R u65 Z851 65),(R Z5352 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u94 Z1633 94),Z6725,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2655,(R Z7213 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z315 7),Z4572,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1032,Z5462,Z1032,Z1032⟩,⟨Z1832,Z6812,Z1832,Z1832⟩,⟨(R u121 Z3046 121),(R Z7397 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4947,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u84 Z1219 84),Z5609,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6894,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3495,(R (R Z7595 u28 28) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5210 u100 100),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1425 84),Z5738,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7018,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R Z4108 u117 117),(R Z7734 u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨Z88,Z4411,Z88,Z88⟩,⟨Z899,Z5376,Z899,Z899⟩,⟨(R u65 Z1695 65),Z6750,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2674,(R Z7276 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z332 71),Z4644,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1082,Z5496,Z1082,Z1082⟩,⟨Z1919,Z6832,Z1919,Z1919⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z7450 u28 28),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z578 76),Z4977,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 Z1265 121),Z5636,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2164,Z6925,Z2164,Z2164⟩,⟨Z3550,Z7627,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z716 7),(R Z5251 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5777,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2451 u127 127),Z7060,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z4235,(R Z7755 u28 28),Z4235,Z4235⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4464,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z943,Z5405,Z943,Z943⟩,⟨Z1743,(R Z6769 u28 28),Z1743,Z1743⟩,⟨Z2829,Z7323,Z2829,Z2829⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4685,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1132 7),(R Z5526 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),Z6853,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3359,Z7505,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z594 76),(R Z5008 u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u94 Z1319 94),(R Z5667 u100 100),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R (R (R u43 Z2215 43) u59 59) u171 171),Z6953,(R (R (R u43 Z2215 43) u59 59) u171 171),(R (R (R u43 Z2215 43) u59 59) u171 171)⟩,⟨Z3729,Z7652,Z3729,Z3729⟩⟩,⟨⟨Z754,Z5275,Z754,Z754⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5835,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u57 Z2512 57),Z7107,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4284,Z7779,Z4284,Z4284⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4294,Z7791,(R u1 Z7 1)⟩,⟨Z774,(R Z5294 u117 117),Z774,Z774⟩,⟨Z1554,(R Z5843 u117 117),Z1554,Z1554⟩,⟨(R u121 Z2541 121),Z7122,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4484 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z950 84),Z5415,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1757,Z6775,Z1757,Z1757⟩,⟨Z2857,(R Z7333 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z415 65),Z4698,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),Z5544,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),Z6859,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3378,Z7518,Z3378,Z3378⟩⟩,⟨⟨Z599,(R Z5017 u117 117),Z599,Z599⟩,⟨(R u94 Z1331 94),(R Z5681 u100 100),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u43 Z2247 43),Z6968,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3824,(R Z7658 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4328,Z7822,(R u65 Z29 65)⟩,⟨(R u76 Z803 76),Z5332,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1601 u127 127),Z6714,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7170 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z293,Z4534,Z293,Z293⟩,⟨(R u84 Z1017 84),(R Z5443 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6795,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z2945 57),Z7367,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z460,Z4931,Z460,Z460⟩,⟨Z1196,Z5584,Z1196,Z1196⟩,⟨(R u104 Z2072 104),(R Z6883 u116 116),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3443,Z7571,Z3443,Z3443⟩⟩,⟨⟨Z646,(R Z5047 u117 117),Z646,Z646⟩,⟨Z1386,(R Z5700 u100 100),Z1386,Z1386⟩,⟨Z2313,(R Z6995 u28 28),Z2313,Z2313⟩,⟨(R Z4076 u100 100),Z7702,(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4380,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z864,(R Z5358 u100 100),Z864,Z864⟩,⟨(R u94 Z1644 94),Z6731,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2660 u116 116),(R Z7251 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4622,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1049,Z5470,Z1049,Z1049⟩,⟨Z1874,Z6818,Z1874,Z1874⟩,⟨(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R Z7413 u28 28),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨Z493,(R Z4954 u100 100),Z493,Z493⟩,⟨Z1228,Z5614,Z1228,Z1228⟩,⟨(R u121 Z2126 121),Z6900,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3505,(R Z7603 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u94 Z681 94),Z5220,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u76 Z1430 76),(R Z5748 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 Z2404 63),(R Z7032 u116 116),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z4116,(R Z7740 u28 28),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4422 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z905 84),Z5391,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1704 65),Z6755,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2692 u20 20),Z7295,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u7 Z337 7),Z4654,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5506,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1924,(R Z6840 u28 28),Z1924,Z1924⟩,⟨Z3319,(R Z7459 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z583 76),Z4985,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u121 Z1277 121),Z5644,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2186 u122 122),(R Z6936 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3642,Z7634,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z725 7),Z5258,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u94 Z1479 94),(R Z5784 u117 117),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z7070,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z4247,(R Z7765 u28 28),Z4247,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4304,Z7795,(R u1 Z15 1)⟩,⟨Z782,Z5300,Z782,Z782⟩,⟨(R u63 Z1562 63),(R Z5848 u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2556 u117 117),(R Z7131 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4491 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z961,Z5424,Z961,Z961⟩,⟨(R Z1761 u100 100),Z6781,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2874 u117 117),Z7344,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4704,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),Z5549,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6863,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3386,(R Z7527 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z620,(R Z5032 u117 117),Z620,Z620⟩,⟨Z1358,(R Z5685 u100 100),Z1358,Z1358⟩,⟨Z2254,Z6973,Z2254,Z2254⟩,⟨Z3868,Z7667,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4344,(R Z7830 u116 116),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),Z5342,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1605 u127 127),Z6718,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2619,Z7179,Z2619,Z2619⟩⟩,⟨⟨Z297,Z4548,Z297,Z297⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5448 u100 100),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1817 u107 107),(R Z6804 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2955 121),Z7380,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z469 76),Z4939,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1203 u20 20),(R Z5591 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u104 (R Z2079 u100 100) 104),Z6887,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z3449,Z7587,Z3449,Z3449⟩⟩,⟨⟨Z651,Z5054,Z651,Z651⟩,⟨Z1390,Z5711,Z1390,Z1390⟩,⟨(R (R Z2321 u61 61) u173 173),Z7001,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z4092,Z7714,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4399,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z884,Z5363,Z884,Z884⟩,⟨Z1659,Z6740,Z1659,Z1659⟩,⟨(R Z2664 u116 116),Z7258,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4628,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1072 u117 117),Z5485,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1893,Z6823,Z1893,Z1893⟩,⟨Z3107,Z7427,Z3107,Z3107⟩⟩,⟨⟨(R u76 Z525 76),Z4960,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u57 Z1242 57),Z5627,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2140,(R Z6915 u116 116),Z2140,Z2140⟩,⟨Z3521,Z7612,Z3521,Z3521⟩⟩,⟨⟨(R u94 Z695 94),(R Z5235 u100 100),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5768,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u63 (R u43 Z2418 43) 63),Z7037,(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,⟨Z4200,(R (R Z7746 u28 28) u116 116),Z4200,Z4200⟩⟩⟩,⟨⟨⟨Z141,Z4440,Z141,Z141⟩,⟨Z915,Z5397,Z915,Z915⟩,⟨Z1723,Z6760,Z1723,Z1723⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7300,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z361 71),Z4667,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u94 Z1107 94),Z5514,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6845 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z3325,(R Z7472 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z587 76),(R Z4996 u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1288,Z5650,Z1288,Z1288⟩,⟨(R u43 Z2196 43),Z6940,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3651,(R Z7643 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z740 71),(R Z5264 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5820,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R u104 Z2485 104),Z7075,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z4260,Z7769,Z4260,Z4260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4315,(R Z7801 u116 116),(R u65 Z20 65)⟩,⟨(R u76 Z790 76),(R Z5308 u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1580,Z5855,Z1580,Z1580⟩,⟨Z2576,Z7142,Z2576,Z2576⟩⟩,⟨⟨Z265,(R Z4496 u100 100),Z265,Z265⟩,⟨(R u84 Z999 84),(R Z5431 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1765,Z6785,Z1765,Z1765⟩,⟨Z2878,(R Z7355 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z431 65),Z4723,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),Z5567,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2021 71),Z6868,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3413,Z7531,Z3413,Z3413⟩⟩,⟨⟨Z626,Z5037,Z626,Z626⟩,⟨Z1370,(R Z5690 u100 100),Z1370,Z1370⟩,⟨Z2280,Z6981,Z2280,Z2280⟩,⟨Z4055,Z7682,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4356 u117 117),(R Z7842 u116 116),(R u1 Z37 1)⟩,⟨(R u65 Z845 65),Z5347,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6722,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2634 u59 59) u179 179),Z7195,(R (R Z2634 u59 59) u179 179),(R (R Z2634 u59 59) u179 179)⟩⟩,⟨⟨(R u7 Z306 7),Z4564,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1027,(R Z5452 u100 100),Z1027,Z1027⟩,⟨Z1826,Z6809,Z1826,Z1826⟩,⟨(R u121 Z2962 121),Z7392,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4944,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u84 Z1213 84),(R Z5595 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2083,(R Z6891 u28 28),Z2083,Z2083⟩,⟨Z3472,(R Z7591 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z657,Z5202,Z657,Z657⟩,⟨(R u84 Z1422 84),Z5730,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2339,(R Z7007 u116 116),Z2339,Z2339⟩,⟨Z4103,(R Z7728 u116 116),Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4404,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z892 84),(R Z5369 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1689 65),(R Z6746 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2669,(R Z7270 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z329 71),Z4640,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1076,Z5492,Z1076,Z1076⟩,⟨Z1899,(R Z6829 u28 28),Z1899,Z1899⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7444 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4967 u100 100),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u57 Z1250 57),Z5632,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6922 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3546,Z7617,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z710 7),(R Z5247 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1447,Z5772,Z1447,Z1447⟩,⟨(R (R Z2448 u107 107) u127 127),Z7056,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z4224,(R Z7751 u28 28),Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4455 u117 117),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z940 u20 20),Z5401,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1730,Z6764,Z1730,Z1730⟩,⟨Z2825,(R Z7310 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4676,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u94 Z1119 94),(R Z5522 u100 100),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u104 Z1963 104),Z6849,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3353,Z7494,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z591 76),(R Z5000 u100 100),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5664 u100 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u43 Z2207 43),Z6950,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3666,(R Z7649 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R u71 Z748 71),Z5272,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5826,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7087,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨(R Z4268 u100 100),(R Z7774 u116 116),(R Z4268 u100 100),(R Z4268 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4321 u100 100),(R Z7815 u116 116),(R u65 Z25 65)⟩,⟨(R u76 Z796 76),Z5320,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1585,(R Z5864 u117 117),Z1585,Z1585⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7154,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z270,(R Z4506 u100 100),Z270,Z270⟩,⟨(R u84 Z1007 84),Z5437,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u43 Z1779 43),Z6790,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z7361 u28 28),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z447,(R Z4925 u100 100),Z447,Z447⟩,⟨(R u71 Z1172 71),Z5575,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2059 104),Z6878,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3425,Z7548,Z3425,Z3425⟩⟩,⟨⟨Z637,Z5042,Z637,Z637⟩,⟨Z1377,(R Z5695 u100 100),Z1377,Z1377⟩,⟨(R (R Z2289 u100 100) u107 107),Z6988,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z4064,(R Z7693 u28 28),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4364,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),(R Z5353 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u94 Z1635 94),Z6727,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2656,(R Z7217 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z316 7),(R Z4576 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1038,Z5465,Z1038,Z1038⟩,⟨Z1833,Z6814,Z1833,Z1833⟩,⟨(R u121 Z3048 121),Z7402,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4948 u117 117),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u84 Z1221 84),Z5610,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 (R u43 Z2097 43) 57),Z6895,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3498,(R Z7596 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5212,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1426 76),(R Z5739 u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7019,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z4110,(R Z7735 u28 28),Z4110,Z4110⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4412,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z901 84),Z5377,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1698 65),Z6751,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2677,Z7287,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z333 71),Z4649,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1088,Z5497,Z1088,Z1088⟩,⟨(R Z1920 u117 117),Z6835,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R Z7451 u28 28) u116 116),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4979 u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1270 121),Z5638,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2171,Z6926,Z2171,Z2171⟩,⟨Z3611,(R Z7628 u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z719 7),(R Z5252 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5779 u117 117),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7061,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z4236,(R (R Z7757 u28 28) u116 116),Z4236,Z4236⟩⟩⟩,⟨⟨⟨Z194,(R Z4473 u100 100),Z194,Z194⟩,⟨(R u84 Z944 84),Z5406,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1744,Z6770,Z1744,Z1744⟩,⟨(R u63 Z2830 63),Z7325,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z387,Z4686,Z387,Z387⟩,⟨(R u7 Z1135 7),(R Z5527 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),(R Z6854 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3372,Z7508,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z595 76),Z5010,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u94 Z1320 94),(R (R Z5668 u100 100) u117 117),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2242,Z6955,Z2242,Z2242⟩,⟨Z3756,Z7653,Z3756,Z3756⟩⟩,⟨⟨Z758,Z5287,Z758,Z758⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5838,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u57 Z2518 57),(R Z7108 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4286,(R Z7780 u116 116),Z4286,Z4286⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36925 ok36925)
