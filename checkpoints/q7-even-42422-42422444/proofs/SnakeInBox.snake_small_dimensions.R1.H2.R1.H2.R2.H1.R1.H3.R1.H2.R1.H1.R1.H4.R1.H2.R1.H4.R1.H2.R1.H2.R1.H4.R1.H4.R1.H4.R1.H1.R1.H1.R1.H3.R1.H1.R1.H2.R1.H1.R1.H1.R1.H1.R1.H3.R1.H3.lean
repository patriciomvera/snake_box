import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s24934 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855256905078282829868) (lf 155653) (lf 155653)) (node (lf 7449468967) (lf 136353133035596) (lf 7449468967) (lf 7449468967)) (node (lf 4353827965996922093590) (lf 7969624018563054534664) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 3211543)) (node (node (lf 112160656171140) (lf 8486421107193269551156) (lf 112160656171140) (lf 112160656171140)) (node (lf 106115288703129) (lf 131956428636256) (lf 106115288703129) (lf 106115288703129)) (node (lf 15504023779) (lf 909804095509020684) (lf 15504023779) (lf 15504023779)) (lf 918820090991050763)) (node (node (lf 12416393365) (lf 9150593966940080570422) (lf 12416393365) (lf 12416393365)) (node (lf 125908377182341) (lf 1130496974890811412) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175177901) (lf 909834881834975254) (lf 16175177901) (lf 16175177901)) (lf 810731500642664472)) (node (node (lf 1368103) (lf 128655746220096) (lf 1368103) (lf 1368103)) (node (lf 1062963875027697860) (lf 1130500274902138922) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8121147447) (lf 107764488110142) (lf 8121147447) (lf 8121147447)) (lf 8486276978811053899804))) (node (node (node (lf 872488965) (lf 9150503889449974857772) (lf 872488965) (lf 872488965)) (node (lf 3691421747) (lf 9150611997831264501844) (lf 3691421747) (lf 3691421747)) (node (lf 48933972287513) (lf 6494019600652427411464) (lf 48933972287513) (lf 48933972287513)) (lf 3309863)) (node (node (lf 12013707411) (lf 8634058110177997701172) (lf 12013707411) (lf 12013707411)) (node (lf 16778748082) (lf 131957099724906) (lf 16778748082) (lf 16778748082)) (node (lf 15906676933) (lf 882782497342472204) (lf 15906676933) (lf 15906676933)) (lf 12214255627)) (node (node (lf 15944663597068) (lf 105565599039546) (lf 15944663597068) (lf 15944663597068)) (node (lf 1884359) (lf 138002265882646) (lf 1884359) (lf 1884359)) (node (lf 1974385) (lf 891813892295540772) (lf 1974385) (lf 1974385)) (lf 83568655663128)) (node (node (lf 1368201) (lf 119852807929928) (lf 1368201) (lf 1368201)) (node (lf 62128917192783) (lf 1103500667773452336) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303956054201) (lf 936859785516154954) (lf 141303956054201) (lf 141303956054201)) (lf 100066027552796))) (node (node (node (lf 13221601413) (lf 8486511174787770613804) (lf 13221601413) (lf 13221601413)) (node (lf 3557179428) (lf 1117015860944044118) (lf 3557179428) (lf 3557179428)) (node (lf 136354006204568) (lf 972852292208803848) (lf 136354006204568) (lf 136354006204568)) (lf 3227973)) (node (node (lf 99516339626131) (lf 8633913996089433210934) (lf 99516339626131) (lf 99516339626131)) (node (lf 140750441873584) (lf 137997836599304) (lf 140750441873584) (lf 140750441873584)) (node (lf 9076870067985174806694) (lf 936849887495585812) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 123151745466379)) (node (node (lf 2617548835) (lf 1116994970223034426) (lf 2617548835) (lf 2617548835)) (node (lf 50032947060803) (lf 16845094938) (lf 50032947060803) (lf 50032947060803)) (node (lf 17248952497) (lf 882806693175001126) (lf 17248952497) (lf 17248952497)) (lf 8412670144302153367576)) (node (node (lf 129205167022243) (lf 15301640264) (lf 129205167022243) (lf 129205167022243)) (node (lf 5839167571) (lf 138001863180350) (lf 5839167571) (lf 5839167571)) (node (lf 17248952513) (lf 108857959956542) (lf 17248952513) (lf 17248952513)) (lf 9150539909450900865052))) (node (node (node (lf 10268778629) (lf 8412553066105004310580) (lf 10268778629) (lf 10268778629)) (node (lf 531458844581576726) (lf 125358956118106) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1843297) (lf 6493920523659648335884) (lf 1843297) (lf 1843297)) (lf 3342681)) (node (node (lf 7822230220957683957892) (lf 8855355989767643299894) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1613893) (lf 1103472078054785036) (lf 1613893) (lf 1613893)) (node (lf 60480320978986) (lf 101166478606358) (lf 60480320978986) (lf 60480320978986)) (lf 16643981323)) (node (node (lf 11611185315) (lf 105558888218688) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921869) (lf 1130534359360454692) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023651) (lf 101166479032362) (lf 2023651) (lf 2023651)) (lf 123155503644696)) (node (node (lf 95119232770189) (lf 119860458373196) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530437) (lf 1130517869235929162) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195149) (lf 8781623065464292442182) (lf 3195149) (lf 3195149)) (lf 9150611967044938924060)))) (node (node (node (node (lf 286739) (lf 105564659515436) (lf 286739) (lf 286739)) (node (lf 62126769446957) (lf 1053958868151484500) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426882133) (lf 74770951618568) (lf 66526426882133) (lf 66526426882133)) (lf 3326231)) (node (node (lf 385041) (lf 8412670159695316156468) (lf 385041) (lf 385041)) (node (lf 136901614280857) (lf 9150621013826612281444) (lf 136901614280857) (lf 136901614280857)) (node (lf 15772475619) (lf 7969732107153134878732) (lf 15772475619) (lf 15772475619)) (lf 954857684640038923)) (node (node (lf 12416393353) (lf 8855464076158700388406) (lf 12416393353) (lf 12416393353)) (node (lf 1026937276495052932) (lf 1103496267847827476) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8855504637150434525356) (lf 936859778536783894) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 9150395792063801491480)) (node (node (lf 12282290339) (lf 1035940071326974024) (lf 12282290339) (lf 12282290339)) (node (lf 1062963875027648652) (lf 1130514568553513002) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16712130791) (lf 118759604551742) (lf 16712130791) (lf 16712130791)) (lf 810733699665920028))) (node (node (node (lf 1409392645) (lf 8486457131592242069548) (lf 1409392645) (lf 1409392645)) (node (lf 3959873587) (lf 126458065109076) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769369) (lf 7969786148149640167432) (lf 66526963769369) (lf 66526963769369)) (lf 3244331)) (node (node (lf 29138736029715) (lf 8486511179185817124916) (lf 29138736029715) (lf 29138736029715)) (node (lf 35738356244527) (lf 1130484879457419272) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892455) (lf 1071933684510605324) (lf 1892455) (lf 1892455)) (lf 5771952139)) (node (node (lf 1286297) (lf 1026922976333332538) (lf 1286297) (lf 1286297)) (node (lf 40136939708425) (lf 138004682096662) (lf 40136939708425) (lf 40136939708425)) (node (lf 7583957040) (lf 1071957877390688292) (lf 7583957040) (lf 7583957040)) (lf 1053925882802536472)) (node (node (lf 1515697) (lf 131948912230472) (lf 1515697) (lf 1515697)) (node (lf 62128917192777) (lf 134703329247300) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056411) (lf 114361558089808) (lf 2056411) (lf 2056411)) (lf 954848888547246108))) (node (node (node (lf 7231862348606289805445) (lf 9150611975841031946284) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716973740181) (lf 1117018059967332438) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232909840411) (lf 7969876220142187741192) (lf 52232909840411) (lf 52232909840411)) (lf 3211591)) (node (node (lf 117108525703317) (lf 864791188845625398) (lf 117108525703317) (lf 117108525703317)) (node (lf 5033746499) (lf 1130512367248523272) (lf 5033746499) (lf 5033746499)) (node (lf 1974503) (lf 891794094777942036) (lf 1974503) (lf 1974503)) (lf 14630469643)) (node (node (lf 12013838499) (lf 119859250413626) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 1130496975964553252) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 972878685722574886) (lf 974947) (lf 974947)) (lf 116558433779736)) (node (node (lf 1053944578930204834) (lf 1117024657037197384) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14698586323) (lf 134704670638142) (lf 14698586323) (lf 14698586323)) (node (lf 3187075) (lf 1071971067906097214) (lf 3187075) (lf 3187075)) (lf 1053928081825906716))) (node (node (node (lf 352267) (lf 105565196386356) (lf 352267) (lf 352267)) (node (lf 1107986675685277862) (lf 131956025983066) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6510329936) (lf 7305577262904345001996) (lf 6510329936) (lf 6510329936)) (lf 3244399)) (node (node (lf 10256632912558071889926) (lf 8412670160794827784246) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 55530505183301) (lf 1130496974353940492) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307900334283) (lf 107764488110102) (lf 130307900334283) (lf 130307900334283)) (lf 8412417942723020161048)) (node (node (lf 125906229436579) (lf 9150503900445091135552) (lf 125906229436579) (lf 125906229436579)) (node (lf 43985633099788) (lf 134702523793446) (lf 43985633099788) (lf 43985633099788)) (node (lf 2056371) (lf 1071950177185021994) (lf 2056371) (lf 2056371)) (lf 9150611964845915668504)) (node (node (lf 1062946280693907620) (lf 8486529206778466173004) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1098997070630109380) (lf 1130534361910591562) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3162383) (lf 9150638988642703196188)))) (node (node (node (node (lf 1204357) (lf 1008900880974020652) (lf 1204357) (lf 1204357)) (node (lf 91882494649641645491191824) (lf 8634058127770183745620) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287348761) (lf 101164196773896) (lf 53332287348761) (lf 53332287348761)) (lf 3178789)) (node (node (lf 5435957261) (lf 116560312827956) (lf 5435957261) (lf 5435957261)) (node (lf 16711622809) (lf 9150666049822886068324) (lf 16711622809) (lf 16711622809)) (node (lf 15772442787) (lf 7969786150348663422988) (lf 15772442787) (lf 15772442787)) (lf 11543085067)) (node (node (lf 10404224881745549475850) (lf 126456051843126) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 47834058006599) (lf 134701180551190) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856897071) (lf 118753161887770) (lf 62129856897071) (lf 62129856897071)) (lf 837753099346460696)) (node (node (lf 126456052375714) (lf 13690830920) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449747535) (lf 134702523875376) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 936856486981271620) (lf 2039929) (lf 2039929)) (lf 8486313007608072929308))) (node (node (node (lf 4630683653) (lf 1008900880974135340) (lf 4630683653) (lf 4630683653)) (node (lf 12148170899) (lf 9150666041026793046100) (lf 12148170899) (lf 12148170899)) (node (lf 103972048106303450790821912) (lf 909828288926007304) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3244337)) (node (node (lf 46731190542357) (lf 8486529193584326639668) (lf 46731190542357) (lf 46731190542357)) (node (lf 1432179320012849198) (lf 1103472077786349576) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 16040911075) (lf 101165002047508) (lf 16040911075) (lf 16040911075)) (lf 112155958018059)) (node (node (lf 1843353) (lf 954865381355978810) (lf 1843353) (lf 1843353)) (node (lf 48933703852101) (lf 138000520839194) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175194321) (lf 90166262218788) (lf 16175194321) (lf 16175194321)) (lf 7822338305145354944536)) (node (node (lf 1400875) (lf 1026943867054456904) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461298487312) (lf 134704134553680) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2105589) (lf 130854232637534) (lf 2105589) (lf 2105589)) (lf 1116978477548503068))) (node (node (node (lf 581639) (lf 126455380754476) (lf 581639) (lf 581639)) (node (lf 1098979476296319124) (lf 1117021358502264918) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16779010258) (lf 7674755336560062316552) (lf 16779010258) (lf 16779010258)) (lf 3162443)) (node (node (lf 99516339626117) (lf 1008906378532159542) (lf 99516339626117) (lf 99516339626117)) (node (lf 14161584323) (lf 1130517864806744072) (lf 14161584323) (lf 14161584323)) (node (lf 2040037) (lf 7969930269934786052116) (lf 2040037) (lf 2040037)) (lf 1053967664244621323)) (node (node (lf 15235113123) (lf 125356808634426) (lf 15235113123) (lf 15235113123)) (node (lf 129207314768067) (lf 138001058660388) (lf 129207314768067) (lf 129207314768067)) (node (lf 811059) (lf 972868784883220518) (lf 811059) (lf 811059)) (lf 1053925882802651160)) (node (node (lf 26941055131661) (lf 8486457149184428113996) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 1103490773510832196) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 7674737355146901635140) (lf 3318163) (lf 3318163)) (lf 8634058096983858167836))) (node (node (node (lf 80999653353768227677749252) (lf 1026919677798449204) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416639157) (lf 8855464099248444571744) (lf 12416639157) (lf 12416639157)) (node (lf 17248821465) (lf 666609716973174796) (lf 17248821465) (lf 17248821465)) (lf 3252619)) (node (node (lf 10256777044238822162438) (lf 9150539923744552026166) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 97926681079912863791333380) (lf 137998105034764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9224435015574619766954) (lf 12348801046) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 774702703623634968)) (node (node (lf 12148056197) (lf 12885606464) (lf 12148056197) (lf 12148056197)) (node (lf 130306155323595) (lf 1103490771497566246) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224480056518695862450) (lf 101166881685552) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 8855491081263790243864)) (node (node (lf 3288719403) (lf 125358016593996) (lf 3288719403) (lf 3288719403)) (node (lf 1098997070629994644) (lf 138003205570648) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3293455) (lf 136349911810076)))) (node (node (node (node (lf 1597587) (lf 11543314476) (lf 1597587) (lf 1597587)) (node (lf 132504104607917) (lf 9150593983432754987092) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287332425) (lf 6493992579054663139336) (lf 53332287332425) (lf 53332287332425)) (lf 3162407)) (node (node (lf 1204243) (lf 1080962874132316212) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 128658296356966) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778798116) (lf 936849886958714892) (lf 6778798116) (lf 6778798116)) (lf 981883680853491723)) (node (node (lf 15944730714125) (lf 131953610063926) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 16845832214) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957436268774) (lf 828753601907441700) (lf 131957436268774) (lf 131957436268774)) (lf 9150449835259330035736)) (node (node (lf 11879637129) (lf 1053958868151468104) (lf 11879637129) (lf 11879637129)) (node (lf 6375989319) (lf 1103490772168654896) (lf 6375989319) (lf 6375989319)) (node (lf 991320) (lf 936857586492899398) (lf 991320) (lf 991320)) (lf 819740899860201500))) (node (node (node (lf 11074084997) (lf 11543429164) (lf 11074084997) (lf 11074084997)) (node (lf 12550824099) (lf 1117012562409111638) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930329) (lf 1071957875511640072) (lf 136904298930329) (lf 136904298930329)) (lf 3277119)) (node (node (lf 83418980732527781374738436) (lf 126455917625396) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 532542) (lf 1103478674856214536) (lf 532542) (lf 532542)) (node (lf 16040911015) (lf 828759098391920660) (lf 16040911015) (lf 16040911015)) (lf 981901273039798283)) (node (node (lf 15101075613) (lf 9150539925943575281722) (lf 15101075613) (lf 15101075613)) (node (lf 396360752573235268) (lf 138001997414426) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 16175177937) (lf 7969930278730879074340) (lf 16175177937) (lf 16175177937)) (lf 8855355973274968883224)) (node (node (lf 90068884532267569981440010) (lf 1035953265466703944) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16107839692) (lf 16443179102) (lf 16107839692) (lf 16107839692)) (node (lf 17249018097) (lf 107758448312382) (lf 17249018097) (lf 17249018097)) (lf 8412670146501176623132))) (node (node (node (lf 79791760533807327459983364) (lf 131952938975276) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1499191) (lf 16643981398) (lf 1499191) (lf 1499191)) (node (lf 53332690001999) (lf 666609712141336588) (lf 53332690001999) (lf 53332690001999)) (lf 3244369)) (node (node (lf 6641530511650192507012) (lf 1116992771199664182) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15235342531) (lf 137997836861448) (lf 15235342531) (lf 15235342531)) (node (lf 61030076801099) (lf 101166075904022) (lf 61030076801099) (lf 61030076801099)) (lf 1080992560946429963)) (node (node (lf 55528894341157) (lf 128655343566906) (lf 55528894341157) (lf 55528894341157)) (node (lf 1053962173263995074) (lf 1103496268921569316) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 2007267) (lf 7969786166841337839658) (lf 2007267) (lf 2007267)) (lf 119856968712216)) (node (node (lf 26391299309580) (lf 116561923440716) (lf 26391299309580) (lf 26391299309580)) (node (lf 48384216547396) (lf 1130517868967493702) (lf 48384216547396) (lf 48384216547396)) (node (lf 3260681) (lf 7969903275824812474438) (lf 3260681) (lf 3260681)) (lf 9150593952646429409308))) (node (node (node (lf 112710479093893) (lf 12080185396) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416639129) (lf 126458870415456) (lf 12416639129) (lf 12416639129)) (node (lf 6913040483) (lf 792710503452557324) (lf 6913040483) (lf 6913040483)) (lf 954846689523597323)) (node (node (lf 48929945346057) (lf 12214517814) (lf 48929945346057) (lf 48929945346057)) (node (lf 125908377182403) (lf 1103500665357533196) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906726093) (lf 118753161887766) (lf 15906726093) (lf 15906726093)) (lf 8486276976612030644248)) (node (node (lf 125906229502117) (lf 9150611986836148224064) (lf 125906229502117) (lf 125906229502117)) (node (lf 130306155323589) (lf 1103500667102363686) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007221) (lf 7969876242132420296752) (lf 2007221) (lf 2007221)) (lf 131951596797976)) (node (node (lf 3154468903) (lf 9150639015030982262860) (lf 3154468903) (lf 3154468903)) (node (lf 52232641470487) (lf 6051162634893771505672) (lf 52232641470487) (lf 52232641470487)) (lf 3227925) (lf 98967589650476))))) (node (node (node (node (node (lf 286725) (lf 100067101294636) (lf 286725) (lf 286725)) (node (lf 7449600047) (lf 1008922871206690900) (lf 7449600047) (lf 7449600047)) (node (lf 1777753) (lf 828743704423596040) (lf 1777753) (lf 1777753)) (lf 3227927)) (node (node (lf 112161729912964) (lf 9150503893848021368884) (lf 112161729912964) (lf 112161729912964)) (node (lf 136902151184565) (lf 136354475212896) (lf 136902151184565) (lf 136902151184565)) (node (lf 15772459235) (lf 936825693675896844) (lf 15772459235) (lf 15772459235)) (lf 954848888546885643)) (node (node (lf 14563877013) (lf 123157516910646) (lf 14563877013) (lf 14563877013)) (node (lf 1026937276964839618) (lf 1103478675661520916) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906676941) (lf 936856480001851414) (lf 15906676941) (lf 15906676941)) (lf 810731501582188568)) (node (node (lf 10846928735012479320070) (lf 136352327729216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 936861435992506508) (lf 138001058709546) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986798679) (lf 108863999754302) (lf 7986798679) (lf 7986798679)) (lf 8855211860285916020764))) (node (node (node (lf 1409359877) (lf 954857684774584364) (lf 1409359877) (lf 1409359877)) (node (lf 3959857203) (lf 125358553464916) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865689) (lf 828759097586614280) (lf 66526426865689) (lf 66526426865689)) (lf 3326247)) (node (node (lf 14161191059) (lf 9150566944242804670516) (lf 14161191059) (lf 14161191059)) (node (lf 16778748074) (lf 136355146301546) (lf 16778748074) (lf 16778748074)) (node (lf 15906676901) (lf 936825693676224524) (lf 15906676901) (lf 15906676901)) (lf 981886979388424203)) (node (node (lf 1946320908) (lf 918836583665827898) (lf 1946320908) (lf 1946320908)) (node (lf 15436669122) (lf 134704133701654) (lf 15436669122) (lf 15436669122)) (node (lf 62129856716849) (lf 936849888569327652) (lf 62129856716849) (lf 62129856716849)) (lf 1008889885857742872)) (node (node (lf 1450149) (lf 123151745466440) (lf 1450149) (lf 1450149)) (node (lf 53331750395977) (lf 138000521216048) (lf 53331750395977) (lf 53331750395977)) (node (lf 16711884985) (lf 972888582535184458) (lf 16711884985) (lf 16711884985)) (lf 9150422815860589019164))) (node (node (node (lf 11074183301) (lf 8855446056262632734764) (lf 11074183301) (lf 11074183301)) (node (lf 3557179412) (lf 15033172054) (lf 3557179412) (lf 3557179412)) (node (lf 136354476007576) (lf 74773099429896) (lf 136354476007576) (lf 136354476007576)) (lf 3260741)) (node (node (lf 117108525670547) (lf 8855274924974350483510) (lf 117108525670547) (lf 117108525670547)) (node (lf 1597507) (lf 1103489669972656136) (lf 1597507) (lf 1597507)) (node (lf 16711999717) (lf 972878684514615316) (lf 16711999717) (lf 16711999717)) (lf 125351037157387)) (node (node (lf 2885984291) (lf 12482953274) (lf 2885984291) (lf 2885984291)) (node (lf 58829979623499) (lf 138004682096666) (lf 58829979623499) (lf 58829979623499)) (node (lf 16174948529) (lf 891813892429758502) (lf 16174948529) (lf 16174948529)) (lf 8486457120597125791768)) (node (node (lf 102266125508770) (lf 15435874376) (lf 102266125508770) (lf 102266125508770)) (node (lf 6107603027) (lf 138001997414462) (lf 6107603027) (lf 6107603027)) (node (lf 17248821441) (lf 1071965570347876414) (lf 17248821441) (lf 17248821441)) (lf 116558702215196))) (node (node (node (lf 10201669764) (lf 8633913994989921583156) (lf 10201669764) (lf 10201669764)) (node (lf 101167352135846) (lf 126458467762266) (lf 101167352135846) (lf 101167352135846)) (node (lf 53332690018385) (lf 828743704692031500) (lf 53332690018385) (lf 53332690018385)) (lf 3211615)) (node (node (lf 7822230220957885309060) (lf 9150503894947532996662) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 55530236715075) (lf 1130493675819008012) (lf 55530236715075) (lf 55530236715075)) (node (lf 60480320782378) (lf 93462649454614) (lf 60480320782378) (lf 60480320782378)) (lf 702645109585575960)) (node (node (lf 12148056227) (lf 1008911876090298432) (lf 12148056227) (lf 12148056227)) (node (lf 42336231399437) (lf 1130496976098770982) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 882798990016888874) (lf 2023635) (lf 2023635)) (lf 8486529178191163850776)) (node (node (lf 130304007577741) (lf 8486511192379956658252) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307530389) (lf 1103500669518282826) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244301) (lf 8781587038866296668234) (lf 3244301) (lf 3244301)) (lf 125354795368476)))) (node (node (node (node (lf 548883) (lf 918828887084433452) (lf 548883) (lf 548883)) (node (lf 62126769446929) (lf 1117009263874195540) (lf 62126769446929) (lf 62126769446929)) (node (lf 48934106603545) (lf 882780298318888968) (lf 48934106603545) (lf 48934106603545)) (lf 3162395)) (node (node (lf 9961593105863934033926) (lf 8486457135990288580660) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 12953526425) (lf 126459138850916) (lf 12953526425) (lf 12953526425)) (node (lf 15504007363) (lf 828753600296828940) (lf 15504007363) (lf 15504007363)) (lf 1008900880973791243)) (node (node (lf 14563877001) (lf 9150611981338590085174) (lf 14563877001) (lf 14563877001)) (node (lf 8412670172895966150788) (lf 1130522263658627092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1957999) (lf 101166210138138) (lf 1957999) (lf 1957999)) (lf 98966247473176)) (node (node (lf 15503515811) (lf 1053954470104891464) (lf 15503515811) (lf 15503515811)) (node (lf 5436465227) (lf 1130517867088445482) (lf 5436465227) (lf 5436465227)) (node (lf 16712130743) (lf 130854232637502) (lf 16712130743) (lf 16712130743)) (lf 7527082315773431414812))) (node (node (node (lf 2483134469) (lf 8855392013067104190508) (lf 2483134469) (lf 2483134469)) (node (lf 12282405043) (lf 8855491114249139077204) (lf 12282405043) (lf 12282405043)) (node (lf 66526426767385) (lf 101164197068808) (lf 66526426767385) (lf 66526426767385)) (lf 3309867)) (node (node (lf 29139004465171) (lf 8634085131775761973300) (lf 29139004465171) (lf 29139004465171)) (node (lf 35738356211759) (lf 134699301388296) (lf 35738356211759) (lf 35738356211759)) (node (lf 61029808136231) (lf 7969876222341210996748) (lf 61029808136231) (lf 61029808136231)) (lf 125351037042699)) (node (node (lf 1581213) (lf 12482838586) (lf 1581213) (lf 1581213)) (node (lf 48933703852103) (lf 137999715434522) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175194349) (lf 882795691482005540) (lf 16175194349) (lf 16175194349)) (lf 1080947480969412632)) (node (node (lf 1450121) (lf 136347495612488) (lf 1450121) (lf 1450121)) (node (lf 53331750363153) (lf 134703463465030) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056379) (lf 1071971072872398928) (lf 2056379) (lf 2056379)) (lf 1008892084880998428))) (node (node (node (lf 73735) (lf 125355869110316) (lf 73735) (lf 73735)) (node (lf 99517816152213) (lf 15301640278) (lf 99517816152213) (lf 99517816152213)) (node (lf 51683154083914) (lf 7674737322161552801800) (lf 51683154083914) (lf 51683154083914)) (lf 3227975)) (node (node (lf 99516071190661) (lf 105565330604086) (lf 99516071190661) (lf 99516071190661)) (node (lf 6644392003) (lf 1103492968507588616) (lf 6644392003) (lf 6644392003)) (node (lf 2040039) (lf 972858889278570516) (lf 2040039) (lf 2040039)) (lf 1026943867054456843)) (node (node (lf 15235063971) (lf 8634085135074296856634) (lf 15235063971) (lf 15235063971)) (node (lf 120410282221763) (lf 1103478676735262756) (lf 120410282221763) (lf 120410282221763)) (node (lf 974931) (lf 101166210596902) (lf 974931) (lf 974931)) (lf 1008889885857857560)) (node (node (lf 128655344099490) (lf 16107044936) (lf 128655344099490) (lf 128655344099490)) (node (lf 14295916739) (lf 138003205521470) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 118753564753982) (lf 3195139) (lf 3195139)) (lf 1116978477548617756))) (node (node (node (lf 614411) (lf 918833285130944564) (lf 614411) (lf 614411)) (node (lf 135252279746726) (lf 136354072559706) (lf 135252279746726) (lf 135252279746726)) (node (lf 6510280784) (lf 7453151215494289850380) (lf 6510280784) (lf 6510280784)) (lf 3285391)) (node (node (lf 10256777027746147745798) (lf 8486457137089800208438) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 55531042054213) (lf 1103478675124649996) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407411765419) (lf 108863999754262) (lf 131407411765419) (lf 131407411765419)) (lf 8486204919017992585240)) (node (node (lf 12148121765) (lf 8412670166292385923136) (lf 12148121765) (lf 12148121765)) (node (lf 42336164282380) (lf 138001058676774) (lf 42336164282380) (lf 42336164282380)) (node (lf 1859795) (lf 891813893100847152) (lf 1859795) (lf 1859795)) (lf 125354526933016)) (node (node (lf 1062946280693907596) (lf 8634103159368411021388) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1098997070630109332) (lf 1103500669920936016) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3211535) (lf 128653330300956)))) (node (node (node (node (lf 1335429) (lf 1026915279751938092) (lf 1335429) (lf 1335429)) (node (lf 11216124835161333678096) (lf 119860995244116) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526426882121) (lf 891787497707880456) (lf 66526426882121) (lf 66526426882121)) (lf 3195173)) (node (node (lf 3288473609) (lf 1026919677798563892) (lf 3288473609) (lf 3288473609)) (node (lf 9150449853405433594008) (lf 131956697071716) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 8634112179769926238370) (lf 101164465504268) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 98960878764043)) (node (node (lf 10404368996933625331722) (lf 9150639002936354357302) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 56630687899719) (lf 137999849668630) (lf 56630687899719) (lf 56630687899719)) (node (lf 13503521126143398363182) (lf 6308741146) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 8633913979596758794264)) (node (node (lf 11879637157) (lf 116554004594760) (lf 11879637157) (lf 11879637157)) (node (lf 5302214727) (lf 138001058758704) (lf 5302214727) (lf 5302214727)) (node (lf 8121139288) (lf 972885284000301124) (lf 8121139288) (lf 8121139288)) (lf 8633886960198017777692))) (node (node (node (lf 4630814725) (lf 1026915279752052780) (lf 4630814725) (lf 4630814725)) (node (lf 12550856883) (lf 131955623329876) (lf 12550856883) (lf 12550856883)) (node (lf 136904298930389) (lf 936849886690279432) (lf 136904298930389) (lf 136904298930389)) (lf 3309873)) (node (node (lf 46732801155093) (lf 125356405981236) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581121) (lf 1103473177297993736) (lf 1581121) (lf 1581121)) (node (lf 15504007367) (lf 81368021385236) (lf 15504007367) (lf 15504007367)) (lf 1053954470104891403)) (node (node (lf 1843393) (lf 8412670162993851039802) (lf 1843393) (lf 1843393)) (node (lf 44535120437257) (lf 16845832218) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194289) (lf 1071946878650138660) (lf 16175194289) (lf 16175194289)) (lf 918817892639277080)) (node (node (lf 58827831877675) (lf 1053965465221333064) (lf 58827831877675) (lf 58827831877675)) (node (lf 132506252353741) (lf 138002669437008) (lf 132506252353741) (lf 132506252353741)) (node (lf 2105581) (lf 891820483057057854) (lf 2105581) (lf 2105581)) (lf 10469572636))) (node (node (node (lf 1122313) (lf 9150638997438796218412) (lf 1122313) (lf 1122313)) (node (lf 9002839869819446395028) (lf 15704342614) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16779010250) (lf 7969930263337716285448) (lf 16779010250) (lf 16779010250)) (lf 3195211)) (node (node (lf 117108525670533) (lf 1026920777310076982) (lf 117108525670533) (lf 117108525670533)) (node (lf 15235326147) (lf 1103500665089097736) (lf 15235326147) (lf 15235326147)) (node (lf 2040049) (lf 93461307146262) (lf 2040049) (lf 2040049)) (lf 1080989262411497483)) (node (node (lf 8338730055520019054755) (lf 8855473085556978401338) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119860459299010) (lf 137999715647524) (lf 119860459299010) (lf 119860459299010)) (node (lf 679987) (lf 91265773846566) (lf 679987) (lf 679987)) (lf 1116976278525362200)) (node (node (lf 24741897609229) (lf 8634031101774372962380) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 1103500669115629636) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 7969885260326791331908) (lf 3178761) (lf 3178761)) (lf 119857237147676))) (node (node (node (lf 81000833945388945089052676) (lf 1035926877187407924) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101717107974297) (lf 9150612004428334268512) (lf 101717107974297) (lf 101717107974297)) (node (lf 17248821457) (lf 8781316788803793485836) (lf 17248821457) (lf 17248821457)) (lf 3187075)) (node (node (lf 1253401) (lf 116560447045686) (lf 1253401) (lf 1253401)) (node (lf 97926681115943859833552900) (lf 1103490769752735756) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9224444022773874507946) (lf 130854232637462) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 7822194189957278826520)) (node (node (lf 15369412773) (lf 119859653066816) (lf 15369412773) (lf 15369412773)) (node (lf 114912724082829) (lf 1130512369261789222) (lf 114912724082829) (lf 114912724082829)) (node (lf 2040053) (lf 1071957878195994672) (lf 2040053) (lf 2040053)) (lf 9150638986443679940632)) (node (node (lf 3288719399) (lf 8634112166567665778764) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 1103512765085892696) (lf 52232775721031) (lf 52232775721031)) (lf 3326223) (lf 8412526040109193527340)))) (node (node (node (node (lf 1597603) (lf 7822338316140471222316) (lf 1597603) (lf 1597603)) (node (lf 16174817457) (lf 123159530176596) (lf 16174817457) (lf 16174817457)) (node (lf 66526963769429) (lf 7969732104954111623176) (lf 66526963769429) (lf 66526963769429)) (lf 3211559)) (node (node (lf 1543675923) (lf 1116991671688151092) (lf 1543675923) (lf 1543675923)) (node (lf 34088820293674) (lf 131956831289446) (lf 34088820293674) (lf 34088820293674)) (node (lf 55531914428452) (lf 972878683977744396) (lf 55531914428452) (lf 55531914428452)) (lf 1026919677798285323)) (node (node (lf 15944663597068) (lf 136351656640566) (lf 15944663597068) (lf 15944663597068)) (node (lf 1630402) (lf 16844832790) (lf 1630402) (lf 1630402)) (node (lf 16108085482) (lf 7969759141945038684196) (lf 16108085482) (lf 16108085482)) (lf 105563317338136)) (node (node (lf 1450151) (lf 1080980466318344264) (lf 1450151) (lf 1450151)) (node (lf 7449731143) (lf 1130512369932877872) (lf 7449731143) (lf 7449731143)) (node (lf 16712130777) (lf 972886383511928902) (lf 16712130777) (lf 16712130777)) (lf 8412535038512355262492))) (node (node (node (lf 13221568645) (lf 9150566939844758159404) (lf 13221568645) (lf 13221568645)) (node (lf 12550824083) (lf 14630469718) (lf 12550824083) (lf 12550824083)) (node (lf 136354476007636) (lf 882780298319216648) (lf 136354476007636) (lf 136354476007636)) (lf 3350935)) (node (node (lf 83418980840614172431630340) (lf 128654940913716) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 532528) (lf 134702523547656) (lf 532528) (lf 532528)) (node (lf 16577781959) (lf 101165002375188) (lf 16577781959) (lf 16577781959)) (lf 1026937269984591883)) (node (node (lf 15101075609) (lf 116560715481146) (lf 15101075609) (lf 15101075609)) (node (lf 396360752573218824) (lf 138002265882650) (lf 396360752573218824) (lf 396360752573218824)) (node (lf 16175177905) (lf 828755801064947750) (lf 16175177905) (lf 16175177905)) (lf 9150503878454858579992)) (node (node (lf 102815948431523) (lf 1053967664244621384) (lf 102815948431523) (lf 102815948431523)) (node (lf 131956429430988) (lf 16845832286) (lf 131956429430988) (lf 131956429430988)) (node (lf 17249018081) (lf 1071964470836232254) (lf 17249018081) (lf 17249018081)) (lf 8486457122796149047324))) (node (node (node (lf 9740205138888510980100) (lf 136350985551916) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 34638307680279) (lf 8412724223781565628506) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232909938767) (lf 666609712409772044) (lf 52232909938767) (lf 52232909938767)) (lf 3342673)) (node (node (lf 7822122132367603810436) (lf 12214403126) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 14161633475) (lf 1103512759717183496) (lf 14161633475) (lf 14161633475)) (node (lf 61030076801067) (lf 101166210138134) (lf 61030076801067) (lf 61030076801067)) (lf 15704342539)) (node (node (lf 55528894275589) (lf 9150666026733141884986) (lf 55528894275589) (lf 55528894275589)) (node (lf 128657491845314) (lf 1103500666968145956) (lf 128657491845314) (lf 128657491845314)) (node (lf 2007251) (lf 891813892698193962) (lf 2007251) (lf 2007251)) (lf 8486511163792654336024)) (node (node (lf 24741830492172) (lf 1026932871938097228) (lf 24741830492172) (lf 24741830492172)) (node (lf 48384216547348) (lf 1103500669249847366) (lf 48384216547348) (lf 48384216547348)) (node (lf 3293449) (lf 7969930297422576746566) (lf 3293449) (lf 3293449)) (lf 123155772080156))) (node (node (node (lf 112711552835717) (lf 7822338320538517733428) (lf 112711552835717) (lf 112711552835717)) (node (lf 16711622839) (lf 9150639026026098540640) (lf 16711622839) (lf 16711622839)) (node (lf 7181475939) (lf 101164465176588) (lf 7181475939) (lf 7181475939)) (lf 981868287690473483)) (node (node (lf 48929945329673) (lf 9150566945342316298294) (lf 48929945329673) (lf 48929945329673)) (node (lf 125908377247941) (lf 137998105296908) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906726061) (lf 6308741142) (lf 15906726061) (lf 15906726061)) (lf 8855211858086892765208)) (node (node (lf 125905692565637) (lf 125357211287616) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724033677) (lf 137999850127398) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023543) (lf 7969885249331675054128) (lf 2023543) (lf 2023543)) (lf 136349643374616)) (node (node (lf 4228243499) (lf 128656551526476) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 6272523563778688778248) (lf 52232641372183) (lf 52232641372183)) (lf 3277077) (lf 819749695013699628))))) (node (node (node (node (node (lf 548869) (lf 9150422824656682041388) (lf 548869) (lf 548869)) (node (lf 1450033) (lf 1026937269984608340) (lf 1450033) (lf 1450033)) (node (lf 53332287348821) (lf 666607515802435592) (lf 53332287348821) (lf 53332287348821)) (lf 3277079)) (node (node (lf 112161730035853) (lf 112162266251316) (lf 112161730035853) (lf 112161730035853)) (node (lf 12416622745) (lf 8634112179761805312100) (lf 12416622745) (lf 12416622745)) (node (lf 15369789635) (lf 765688905285713932) (lf 15369789635) (lf 15369789635)) (lf 10469212171)) (node (node (lf 119307280490633) (lf 8486529194683838267446) (lf 119307280490633) (lf 119307280490633)) (node (lf 954875284410613892) (lf 134702523645972) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676909) (lf 936857579513495574) (lf 15906676909) (lf 15906676909)) (lf 8412526029114077249560)) (node (node (lf 10847144907794593103878) (lf 954875276826345544) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1062963875027697804) (lf 138000118300714) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7986798647) (lf 111063023042622) (lf 7986798647) (lf 7986798647)) (lf 9150359765465805717532))) (node (node (node (lf 2483101701) (lf 8265096202707324796972) (lf 2483101701) (lf 2483101701)) (node (lf 3557187619) (lf 8634112170965712289876) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769417) (lf 7231916385199915925512) (lf 66526963769417) (lf 66526963769417)) (lf 3162411)) (node (node (lf 115460667506835) (lf 119858847760436) (lf 115460667506835) (lf 115460667506835)) (node (lf 137451504287914) (lf 136355548954736) (lf 137451504287914) (lf 137451504287914)) (node (lf 15369543845) (lf 972854491232059404) (lf 15369543845) (lf 15369543845)) (lf 12482723851)) (node (node (lf 10537312397) (lf 102260353335354) (lf 10537312397) (lf 10537312397)) (node (lf 44535120453701) (lf 138002668584982) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584202832) (lf 972878685588357156) (lf 7584202832) (lf 7584202832)) (lf 1026904284635660312)) (node (node (lf 1515685) (lf 125351037157448) (lf 1515685) (lf 1515685)) (node (lf 62127843418185) (lf 1103512762401538096) (lf 62127843418185) (lf 62127843418185)) (node (lf 9445854497302812229816) (lf 111063023206474) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 102265050841116))) (node (node (node (lf 13221666949) (lf 9150593961442522431532) (lf 13221666949) (lf 13221666949)) (node (lf 29140413874196) (lf 1053967664244621398) (lf 29140413874196) (lf 29140413874196)) (node (lf 1117015867454554264) (lf 7305793433487435923464) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3342661)) (node (node (lf 117110136283283) (lf 9150422830154240180278) (lf 117110136283283) (lf 117110136283283)) (node (lf 4765294659) (lf 1130511267736879112) (lf 4765294659) (lf 4765294659)) (node (lf 1892581) (lf 101165002637332) (lf 1892581) (lf 1892581)) (lf 704523)) (node (node (lf 2886000675) (lf 8412697184591615311930) (lf 2886000675) (lf 2886000675)) (node (lf 58829979607107) (lf 1103473179177041956) (lf 58829979607107) (lf 58829979607107)) (node (lf 141303419117745) (lf 909828290939273254) (lf 141303419117745) (lf 141303419117745)) (lf 8634031073187070640152)) (node (node (lf 128654404575394) (lf 1117021358502264904) (lf 128654404575394) (lf 128654404575394)) (node (lf 6107619411) (lf 138002265882686) (lf 6107619411) (lf 6107619411)) (node (lf 1157561459784024256) (lf 972888576092618814) (lf 1157561459784024256) (lf 1157561459784024256)) (lf 1026906483659030556))) (node (node (node (lf 106507) (lf 9150422829054728552500) (lf 106507) (lf 106507)) (node (lf 1107986675685277862) (lf 9150639022727563657306) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332622901328) (lf 666609714825691148) (lf 53332622901328) (lf 53332622901328)) (lf 3277151)) (node (node (lf 47830433718291) (lf 954863182332723254) (lf 47830433718291) (lf 47830433718291)) (node (lf 55530505150531) (lf 1103473177566429196) (lf 55530505150531) (lf 55530505150531)) (node (lf 58830449360938) (lf 101166881308694) (lf 58830449360938) (lf 58830449360938)) (lf 7822122132363240767512)) (node (node (lf 15369281699) (lf 12885491776) (lf 15369281699) (lf 15369281699)) (node (lf 44535388872717) (lf 1103478676869480486) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 936842186350641194) (lf 2023603) (lf 2023603)) (lf 8634103130781108699160)) (node (node (lf 130303739076749) (lf 9150593979034708475980) (lf 130303739076749) (lf 130303739076749)) (node (lf 117112149942421) (lf 1130522267282505802) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293453) (lf 972891875030270032) (lf 3293453) (lf 3293453)) (lf 126454307012636)))) (node (node (node (node (lf 548899) (lf 954857684640268332) (lf 548899) (lf 548899)) (node (lf 11215908654132681342992) (lf 14227783764) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287348809) (lf 891787497707847688) (lf 53332287348809) (lf 53332287348809)) (lf 3195163)) (node (node (lf 1140957193) (lf 8634031088580233429044) (lf 1140957193) (lf 1140957193)) (node (lf 16711688377) (lf 9150639028225121796196) (lf 16711688377) (lf 16711688377)) (node (lf 15504007331) (lf 7969759128750899150860) (lf 15504007331) (lf 15504007331)) (lf 1053936877918584843)) (node (node (lf 14564139161) (lf 125356540198966) (lf 14564139161) (lf 14564139161)) (node (lf 1026937276964839556) (lf 137998642167828) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129856929895) (lf 108863999754266) (lf 62129856929895) (lf 62129856929895)) (lf 100065759117336)) (node (node (lf 15503646887) (lf 1080976068271767624) (lf 15503646887) (lf 15503646887)) (node (lf 5436465223) (lf 138000118562858) (lf 5436465223) (lf 5436465223)) (node (lf 16577781943) (lf 891820490707484740) (lf 16577781943) (lf 16577781943)) (lf 810733700605444124))) (node (node (node (lf 4630618117) (lf 9150539918246993887276) (lf 4630618117) (lf 4630618117)) (node (lf 12550840499) (lf 9150639019429028773972) (lf 12550840499) (lf 12550840499)) (node (lf 103971162662587912732344344) (lf 882806691161735176) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3178801)) (node (node (lf 46732801122323) (lf 9150593965840568942644) (lf 46732801122323) (lf 46732801122323)) (node (lf 1432179870104240174) (lf 137997836271624) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 531485236082262086) (lf 7969885229540465754124) (lf 531485236082262086) (lf 531485236082262086)) (lf 128649974579211)) (node (node (lf 1843357) (lf 7822338323837052616762) (lf 1843357) (lf 1843357)) (node (lf 44535120453641) (lf 137999849668634) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192107185) (lf 936838887815757860) (lf 132507192107185) (lf 132507192107185)) (lf 1116976278525247512)) (node (node (lf 1515657) (lf 704584) (lf 1515657) (lf 1515657)) (node (lf 101553310987325458780586000) (lf 138001998348358) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105595) (lf 118759604600920) (lf 2105595) (lf 2105595)) (lf 1053928081825792028))) (node (node (node (lf 188423) (lf 8634112148975479734316) (lf 188423) (lf 188423)) (node (lf 101716973625493) (lf 15435874390) (lf 101716973625493) (lf 101716973625493)) (node (lf 51683154083866) (lf 7969885227341442498568) (lf 51683154083866) (lf 51683154083866)) (lf 3293511)) (node (node (lf 117108257235077) (lf 954863182198407222) (lf 117108257235077) (lf 117108257235077)) (node (lf 13356277955) (lf 1130514566271811592) (lf 13356277955) (lf 13356277955)) (node (lf 16712081637) (lf 81370169196564) (lf 16712081637) (lf 16712081637)) (lf 1053965465221333003)) (node (node (lf 11476983971) (lf 123157785346106) (lf 11476983971) (lf 11476983971)) (node (lf 129206375243971) (lf 1130500274499485732) (lf 129206375243971) (lf 129206375243971)) (node (lf 974899) (lf 1071957877524906022) (lf 974899) (lf 974899)) (lf 1026904284635775000)) (node (node (lf 1417261) (lf 16643981384) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 16845094974) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 1071975465952673854) (lf 3227907) (lf 3227907)) (lf 10469687324))) (node (node (node (lf 1155085) (lf 954862082686779444) (lf 1155085) (lf 1155085)) (node (lf 135252212596902) (lf 8486529217773582450784) (lf 135252212596902) (lf 135252212596902)) (node (lf 141302345441489) (lf 7674512144379207122956) (lf 141302345441489) (lf 141302345441489)) (lf 3309935)) (node (node (lf 84023517546404981246148614) (lf 8634031089679745056822) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 55531042086981) (lf 1130500272888872972) (lf 55531042086981) (lf 55531042086981)) (node (lf 9224444023324234498250) (lf 114361557975062) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 9150287705672744402968)) (node (node (lf 11611185285) (lf 116561118134336) (lf 11611185285) (lf 11611185285)) (node (lf 43985633050636) (lf 137999849865254) (lf 43985633050636) (lf 43985633050636)) (node (lf 1859763) (lf 936849889374634032) (lf 1859763) (lf 1859763)) (lf 9150620972045170425880)) (node (node (lf 1062944631225090188) (lf 8855464088253328293964) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9002984002601856041108) (lf 138002668699728) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244303) (lf 9150666010240467468316)))) (node (node (node (node (lf 1597573) (lf 1035922479140896812) (lf 1597573) (lf 1597573)) (node (lf 12953460909) (lf 8412724220483030745172) (lf 12953460909) (lf 12953460909)) (node (lf 48934106505241) (lf 936823494652674056) (lf 48934106505241) (lf 48934106505241)) (lf 3227941)) (node (node (lf 5435957257) (lf 1035926877187522612) (lf 5435957257) (lf 5435957257)) (node (lf 1531963) (lf 136354743648356) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 882806691430170636) (lf 1876069) (lf 1876069)) (lf 918833285130780683)) (node (node (lf 10404369013426299748362) (lf 128655075131446) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 98530627489893313900199942) (lf 138000118136854) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13503516619794991923246) (lf 936857579513495578) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9150422813661565763608)) (node (node (lf 12416508069) (lf 1008922871206674504) (lf 12416508069) (lf 12416508069)) (node (lf 6375989323) (lf 138000520953904) (lf 6375989323) (lf 6375989323)) (node (lf 991350) (lf 1071964475802632260) (lf 991350) (lf 991350)) (lf 9150395794262824747036))) (node (node (node (lf 9463472261) (lf 1080958476085805100) (lf 9463472261) (lf 9463472261)) (node (lf 12282388643) (lf 136353669906516) (lf 12282388643) (lf 12282388643)) (node (lf 123709622493337) (lf 972878683709308936) (lf 123709622493337) (lf 123709622493337)) (lf 3162431)) (node (node (lf 46732801187861) (lf 8855473082258443518004) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362584112) (lf 1130494775062216712) (lf 4362584112) (lf 4362584112)) (node (lf 16577847527) (lf 828752501322055700) (lf 16577847527) (lf 16577847527)) (lf 13690830859)) (node (node (lf 12953297049) (lf 8486457139288823463994) (lf 12953297049) (lf 12953297049)) (node (lf 48933166948361) (lf 16844832794) (lf 48933166948361) (lf 48933166948361)) (node (lf 141303419363505) (lf 7969876235535350530084) (lf 141303419363505) (lf 141303419363505)) (lf 8265060162915189489688)) (node (node (lf 90067113590792198824411146) (lf 1117015860944044104) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 131956429430988) (lf 134704671424600) (lf 131956429430988) (lf 131956429430988)) (node (lf 2007277) (lf 936856480001851454) (lf 2007277) (lf 2007277)) (lf 7822338307344378200092))) (node (node (node (lf 40133852209157) (lf 128654404042796) (lf 40133852209157) (lf 40133852209157)) (node (lf 1098977826827436180) (lf 1117024657037197398) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 137453652033738) (lf 936823495592640520) (lf 137453652033738) (lf 137453652033738)) (lf 3244363)) (node (node (lf 117110136348821) (lf 1035927976699035702) (lf 117110136348821) (lf 117110136348821)) (node (lf 13624729795) (lf 1130522262853320712) (lf 13624729795) (lf 13624729795)) (node (lf 136355549855972) (lf 765702099425329174) (lf 136355549855972) (lf 136355549855972)) (lf 15301640203)) (node (node (lf 1351717) (lf 126456320278586) (lf 1351717) (lf 1351717)) (node (lf 128656552321218) (lf 1103489671851704356) (lf 128656552321218) (lf 128656552321218)) (node (lf 64877763379250) (lf 7969885243834116915238) (lf 64877763379250) (lf 64877763379250)) (lf 10201251864)) (node (node (lf 26941055082509) (lf 8855392030659290234956) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734814781461) (lf 134703328510020) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211529) (lf 7969930296323065118788) (lf 3211529) (lf 3211529)) (lf 8412724189696705167388))) (node (node (node (lf 81000834017446539126980612) (lf 1080962874132201524) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953526455) (lf 125359358771296) (lf 12953526455) (lf 12953526455)) (node (lf 140752589619408) (lf 738667307118805004) (lf 140752589619408) (lf 140752589619408)) (lf 3219847)) (node (node (lf 13745439023113) (lf 1008906378532274230) (lf 13745439023113) (lf 13745439023113)) (node (lf 117111747289283) (lf 1130512367516958732) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177963) (lf 107756703432726) (lf 16175177963) (lf 16175177963)) (lf 774702704563159064)) (node (node (lf 15369281669) (lf 8412724209487914467392) (lf 15369281669) (lf 15369281669)) (node (lf 130305886871749) (lf 1130514568285077542) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007269) (lf 972874282441359408) (lf 2007269) (lf 2007269)) (lf 128653061865496)) (node (node (lf 4228259887) (lf 9150621000632472748108) (lf 4228259887) (lf 4228259887)) (node (lf 52232775720983) (lf 138004682096734) (lf 52232775720983) (lf 52232775720983)) (lf 3178773) (lf 8855247897879028072492)))) (node (node (node (node (lf 106663500726404) (lf 918828887755554860) (lf 106663500726404) (lf 106663500726404)) (node (lf 131954281685164) (lf 8634103163766457532500) (lf 131954281685164) (lf 131954281685164)) (node (lf 53332287332377) (lf 828753600028393480) (lf 53332287332377) (lf 53332287332377)) (lf 3227943)) (node (node (lf 1812111379) (lf 12080300084) (lf 1812111379) (lf 1812111379)) (node (lf 34088820293658) (lf 136354877866086) (lf 34088820293658) (lf 34088820293658)) (node (lf 6778552356) (lf 101164465766412) (lf 6778552356) (lf 6778552356)) (lf 1053941275965161483)) (node (node (lf 1946370068) (lf 864793387868880954) (lf 1946370068) (lf 1946370068)) (node (lf 15436669122) (lf 138001863180310) (lf 15436669122) (lf 15436669122)) (node (lf 16108085478) (lf 7969786163542802956324) (lf 16108085478) (lf 16108085478)) (lf 918817891968155672)) (node (node (lf 12416508041) (lf 1117009263874179144) (lf 12416508041) (lf 12416508041)) (node (lf 7449862223) (lf 1130514568956166192) (lf 7449862223) (lf 7449862223)) (node (lf 17249018073) (lf 108863999950918) (lf 17249018073) (lf 17249018073)) (lf 8855256896282189807644))) (node (node (node (lf 10000375941) (lf 119858310889516) (lf 10000375941) (lf 10000375941)) (node (lf 6863008549520194945170) (lf 1026943867054456918) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123159866671256) (lf 891787497708175368) (lf 123159866671256) (lf 123159866671256)) (lf 3178821)) (node (node (lf 99516071190675) (lf 131953475846196) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526449) (lf 138001058430984) (lf 12953526449) (lf 12953526449)) (node (lf 15503777959) (lf 882806691967041556) (lf 15503777959) (lf 15503777959)) (lf 1053958868151468043)) (node (node (lf 123158188490904) (lf 1008908577555529786) (lf 123158188490904) (lf 123158188490904)) (node (lf 1663051) (lf 138002668584986) (lf 1663051) (lf 1663051)) (node (lf 132507057660081) (lf 828759099599880230) (lf 132507057660081) (lf 132507057660081)) (lf 954846689658306584)) (node (node (lf 129204227498147) (lf 1080989262411497544) (lf 129204227498147) (lf 129204227498147)) (node (lf 16107962577) (lf 134706147819630) (lf 16107962577) (lf 16107962577)) (node (lf 17249018049) (lf 936857579513495614) (lf 17249018049) (lf 17249018049)) (lf 8634031075386093895708))) (node (node (node (lf 9740205143286557491204) (lf 8855256909476329340980) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 34638307581975) (lf 8634085152666482901082) (lf 34638307581975) (lf 34638307581975)) (node (lf 12913153249393756520526) (lf 6051198665889813790732) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3178841)) (node (node (lf 7822230220957885309074) (lf 7822338321638029361206) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 15235375299) (lf 137998104707084) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 91263626166294) (lf 61030076604459) (lf 61030076604459)) (lf 16107044875)) (node (node (lf 10773132750418740527108) (lf 131953878499386) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1679437) (lf 137999715909668) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 936849888971980842) (lf 2007219) (lf 2007219)) (lf 8855446045267516456984)) (node (node (lf 97318390292645) (lf 1117004865827684428) (lf 97318390292645) (lf 97318390292645)) (node (lf 46734747664404) (lf 138001997611078) (lf 46734747664404) (lf 46734747664404)) (node (lf 3326217) (lf 936857580453101638) (lf 3326217) (lf 3326217)) (lf 8486529180390187106332))) (node (node (node (lf 112711552966797) (lf 918833285802065972) (lf 112711552966797) (lf 112711552966797)) (node (lf 136901614297241) (lf 128657893703776) (lf 136901614297241) (lf 136901614297241)) (node (lf 6778806339) (lf 76969974874124) (lf 6778806339) (lf 6778806339)) (lf 774704900767711243)) (node (node (lf 48380189523988) (lf 119858981978166) (lf 48380189523988) (lf 48380189523988)) (node (lf 117111747289221) (lf 137998641578004) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177957) (lf 130849266188310) (lf 16175177957) (lf 16175177957)) (lf 9150359763266782461976)) (node (node (lf 125906229436549) (lf 9150620994035402981440) (lf 125906229436549) (lf 125906229436549)) (node (lf 130306155323533) (lf 1103512761730449446) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121147495) (lf 7969930285327948841008) (lf 8121147495) (lf 8121147495)) (lf 774704903586414620)) (node (node (lf 7449468971) (lf 9150666036628746534988) (lf 7449468971) (lf 7449468971)) (node (lf 65427317907479) (lf 6493884492663606050824) (lf 65427317907479) (lf 65427317907479)) (lf 3326229) (lf 819749695953223724))))) (node (node (node (node (node (lf 286727) (lf 102266124582956) (lf 286727) (lf 286727)) (node (lf 62126769446959) (lf 1035944469373567060) (lf 62126769446959) (lf 62126769446959)) (node (lf 48934106603593) (lf 101164196741128) (lf 48934106603593) (lf 48934106603593)) (lf 3293463)) (node (node (lf 918828892453707908) (lf 954862082821095476) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16711622837) (lf 8855473108646722584676) (lf 16711622837) (lf 16711622837)) (node (lf 15369789603) (lf 909804095509053452) (lf 15369789603) (lf 15369789603)) (lf 918828887084204043)) (node (node (lf 119309428007061) (lf 8634103147273783115830) (lf 119309428007061) (lf 119309428007061)) (node (lf 1026932878448541828) (lf 138001058529300) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906480301) (lf 972886377069330454) (lf 15906480301) (lf 15906480301)) (lf 8486313005409049673752)) (node (node (lf 10847144912193109417990) (lf 1008918473160097864) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1062962225558880396) (lf 1130512369530224682) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986667575) (lf 114361557975102) (lf 7986667575) (lf 7986667575)) (lf 94568469331996))) (node (node (node (lf 4630585349) (lf 8412670155297269645356) (lf 4630585349) (lf 4630585349)) (node (lf 3557187603) (lf 9150621005030519259220) (lf 3557187603) (lf 3557187603)) (node (lf 53332287234073) (lf 7305703361494888349704) (lf 53332287234073) (lf 53332287234073)) (lf 3195179)) (node (node (lf 1220629) (lf 8412724202890844700724) (lf 1220629) (lf 1220629)) (node (lf 35738356244535) (lf 1103458883646619656) (lf 35738356244535) (lf 35738356244535)) (node (lf 9003074083391570215076) (lf 76972122685452) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 12885426187)) (node (node (lf 10537304204) (lf 981886979388538938) (lf 10537304204) (lf 10537304204)) (node (lf 48933166964805) (lf 16845094934) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584202800) (lf 101166076379172) (lf 7584202800) (lf 7584202800)) (lf 1035911484024619032)) (node (node (lf 1351817) (lf 128649974693960) (lf 1351817) (lf 1351817)) (node (lf 62128917192781) (lf 16845832254) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056427) (lf 972891881070067792) (lf 2056427) (lf 2056427)) (lf 105563585773596))) (node (node (node (lf 13221798021) (lf 123156845821996) (lf 13221798021) (lf 13221798021)) (node (lf 3557064724) (lf 1080989262411497558) (lf 3557064724) (lf 3557064724)) (node (lf 1794139) (lf 7674728314962298044424) (lf 1794139) (lf 1794139)) (lf 3162439)) (node (node (lf 99516339658901) (lf 102266795671606) (lf 99516339658901) (lf 99516339658901)) (node (lf 5033730115) (lf 1103490769484300296) (lf 5033730115) (lf 5033730115)) (node (lf 16712081639) (lf 1071957876316946452) (lf 16712081639) (lf 16712081639)) (lf 1008926169741606923)) (node (node (lf 11476967587) (lf 8634058113476532584506) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 1130494776941264932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9445818464107209818288) (lf 936849888703545382) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 9150539907251877609496)) (node (node (lf 128655344107691) (lf 15704342600) (lf 128655344107691) (lf 128655344107691)) (node (lf 6107586579) (lf 138002668585022) (lf 6107586579) (lf 6107586579)) (node (lf 3162371) (lf 972891874627551294) (lf 3162371) (lf 3162371)) (lf 1035913683047989276))) (node (node (node (lf 221195) (lf 864790089333997620) (lf 221195) (lf 221195)) (node (lf 135252279746738) (lf 128657491050586) (lf 135252279746738) (lf 135252279746738)) (node (lf 6510329944) (lf 7231790286609372577804) (lf 6510329944) (lf 6510329944)) (lf 3318163)) (node (node (lf 47832447000599) (lf 8265096208204882935862) (lf 47832447000599) (lf 47832447000599)) (node (lf 46734412161093) (lf 1130494775330652172) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407546245323) (lf 12348538902) (lf 131407546245323) (lf 131407546245323)) (lf 702645110525100056)) (node (node (lf 125905692565667) (lf 7822338327135587500096) (lf 125905692565667) (lf 125905692565667)) (node (lf 43985633099844) (lf 1130500274633703462) (lf 43985633099844) (lf 43985633099844)) (node (lf 2056403) (lf 972870983906476074) (lf 2056403) (lf 2056403)) (lf 8855464059666025971736)) (node (node (lf 792728653582860428) (lf 123158993305676) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307415701) (lf 138002266046538) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326221) (lf 8781623070961850581072) (lf 3326221) (lf 3326221)) (lf 8855491083462813499420)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94563771940908) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11216124826914795126800) (lf 8412697198885266473044) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526963769431) (lf 936823494652641288) (lf 66526963769431) (lf 66526963769431)) (lf 3293467)) (node (node (lf 3288473613) (lf 9150539922645040398388) (lf 3288473613) (lf 3288473613)) (node (lf 136902151184537) (lf 128658162139236) (lf 136902151184537) (lf 136902151184537)) (node (lf 15772442819) (lf 828759097855049740) (lf 15772442819) (lf 15772442819)) (lf 1080958476085461003)) (node (node (lf 50031738724379) (lf 8855473083357955145782) (lf 50031738724379) (lf 50031738724379)) (node (lf 47833655337027) (lf 16844537878) (lf 47833655337027) (lf 47833655337027)) (node (lf 62129856929871) (lf 114361557975066) (lf 62129856929871) (lf 62129856929871)) (lf 7822257240352062128152)) (node (node (lf 127005875298467) (lf 1117004865827602504) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 1130534359763107882) (lf 6376005711) (lf 6376005711)) (node (lf 136356019617974) (lf 909834889216999492) (lf 136356019617974) (lf 136356019617974)) (lf 8412526031313100505116))) (node (node (node (lf 2483200005) (lf 116559775957036) (lf 2483200005) (lf 2483200005)) (node (lf 12148170915) (lf 128657088397396) (lf 12148170915) (lf 12148170915)) (node (lf 103972048137830297584173080) (lf 891813890416492552) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 3211569)) (node (node (lf 29139004497941) (lf 123157382692916) (lf 29139004497941) (lf 29139004497941)) (node (lf 1432179870104207406) (lf 137997836304392) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 531485236082262054) (lf 7969930265536739541004) (lf 531485236082262054) (lf 531485236082262054)) (lf 136347495497739)) (node (node (lf 1581209) (lf 9150503897146556252218) (lf 1581209) (lf 1581209)) (node (lf 48933166964745) (lf 138000118136858) (lf 48933166964745) (lf 48933166964745)) (node (lf 17248952559) (lf 972867685371592740) (lf 17248952559) (lf 17248952559)) (lf 10201137176)) (node (node (lf 828759099600830600) (lf 14630469704) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 101553901283135817486237712) (lf 138002266783818) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056429) (lf 1071975470918910040) (lf 2056429) (lf 2056429)) (lf 1080949679992668188))) (node (node (node (lf 319495) (lf 8855473077860397006892) (lf 319495) (lf 319495)) (node (lf 1098979476296319140) (lf 1080992560946430038) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 50033282596890) (lf 891787499318853640) (lf 50033282596890) (lf 50033282596890)) (lf 3342663)) (node (node (lf 117110136316053) (lf 100061330079798) (lf 117110136316053) (lf 117110136316053)) (node (lf 13624713411) (lf 1103496267042521096) (lf 13624713411) (lf 13624713411)) (node (lf 1974501) (lf 7969876226739257507860) (lf 1974501) (lf 1974501)) (lf 15033171979)) (node (node (lf 12013887651) (lf 9150611983537613340730) (lf 12013887651) (lf 12013887651)) (node (lf 129207314784459) (lf 134702523777060) (lf 129207314784459) (lf 129207314784459)) (node (lf 811091) (lf 882796790993633318) (lf 811091) (lf 811091)) (lf 1035911484024733720)) (node (node (lf 26941055131685) (lf 8265096220299510841420) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 138004682096702) (lf 14698569923) (lf 14698569923)) (node (lf 3293443) (lf 130849266450494) (lf 3293443) (lf 3293443)) (lf 8412697168098940895260))) (node (node (node (lf 42334217805837) (lf 98961818452020) (lf 42334217805837) (lf 42334217805837)) (node (lf 106115288719541) (lf 8634103170363527299168) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101272273) (lf 7969660049559096819724) (lf 15101272273) (lf 15101272273)) (lf 3342703)) (node (node (lf 10256777044238889312262) (lf 8855392018564662329398) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 97926090784102505085681668) (lf 134702523580428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9224444023324234498218) (lf 118759604551702) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 85772107743256)) (node (node (lf 15369347237) (lf 1008911876090413120) (lf 15369347237) (lf 15369347237)) (node (lf 114912724082885) (lf 1103489671985922086) (lf 114912724082885) (lf 114912724082885)) (node (lf 1728691) (lf 972878686393663536) (lf 1728691) (lf 1728691)) (lf 126454038577176)) (node (node (lf 1062946280693858444) (lf 9150611993433217990732) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1098995421161226388) (lf 134704670687320) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260687) (lf 131951865233436)))) (node (node (node (node (lf 1335443) (lf 1116987273641525292) (lf 1335443) (lf 1335443)) (node (lf 16174686381) (lf 8634085149367948017748) (lf 16174686381) (lf 16174686381)) (node (lf 66526426882073) (lf 6272631650169745866760) (lf 66526426882073) (lf 66526426882073)) (lf 3309861)) (node (node (lf 5436219409) (lf 1053941275965440052) (lf 5436219409) (lf 5436219409)) (node (lf 34638576115739) (lf 9150639029324633423974) (lf 34638576115739) (lf 34638576115739)) (node (lf 6778798148) (lf 909828289194442764) (lf 6778798148) (lf 6778798148)) (lf 954862082686615563)) (node (node (lf 1286173) (lf 9150666024534118629430) (lf 1286173) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 138000520839190) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131957436268774) (lf 972886377069330458) (lf 131957436268774) (lf 131957436268774)) (lf 102264782405656)) (node (node (lf 1368229) (lf 1035944469373550664) (lf 1368229) (lf 1368229)) (node (lf 7449731147) (lf 1103489672657010736) (lf 7449731147) (lf 7449731147)) (node (lf 8121139288) (lf 909835988728627270) (lf 8121139288) (lf 8121139288)) (lf 98966515908636))) (node (node (node (lf 10000343173) (lf 1116987273641639980) (lf 10000343173) (lf 10000343173)) (node (lf 12282388627) (lf 1053962166686400598) (lf 12282388627) (lf 12282388627)) (node (lf 136903762026649) (lf 101164197330952) (lf 136903762026649) (lf 136903762026649)) (lf 3244351)) (node (node (lf 83417800140907063963435012) (lf 9150620987438333214772) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362584112) (lf 1130496974085505032) (lf 4362584112) (lf 4362584112)) (node (lf 16040911047) (lf 828753600833699860) (lf 16040911047) (lf 16040911047)) (lf 116554004594699)) (node (node (lf 15100780697) (lf 8634031091878768312378) (lf 15100780697) (lf 15100780697)) (node (lf 48933703852041) (lf 138001863180314) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507191877809) (lf 7969885242734605287460) (lf 132507191877809) (lf 132507191877809)) (lf 8412634115505134338072)) (node (node (lf 90068884478223274941366282) (lf 15033172040) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15034097868) (lf 138003206307928) (lf 15034097868) (lf 15034097868)) (node (lf 140754267570412) (lf 972885277557686334) (lf 140754267570412) (lf 140754267570412)) (lf 9150503880653881835548))) (node (node (node (lf 9739988966106397196292) (lf 9150666019036560490540) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1098979476296204436) (lf 16107044950) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332690034775) (lf 972852292611670024) (lf 53332690034775) (lf 53332690034775)) (lf 3211601)) (node (node (lf 117110136283269) (lf 1053942375476953142) (lf 117110136283269) (lf 117110136283269)) (node (lf 14161600707) (lf 134699301978120) (lf 14161600707) (lf 14161600707)) (node (lf 1925227) (lf 792723697592205334) (lf 1925227) (lf 1925227)) (lf 15435874315)) (node (node (lf 55528894275619) (lf 9150639005135377612858) (lf 55528894275619) (lf 55528894275619)) (node (lf 128657491853515) (lf 1103490771363348516) (lf 128657491853515) (lf 128657491853515)) (node (lf 2023669) (lf 7969930279830390702118) (lf 2023669) (lf 2023669)) (lf 9150566928849641881624)) (node (node (lf 26391299309604) (lf 9150539935839179931724) (lf 26391299309604) (lf 26391299309604)) (node (lf 48933972254741) (lf 1130534361507938372) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227913) (lf 7674755370644922777670) (lf 3227913) (lf 3227913)) (lf 8634085118581622439964))) (node (node (node (lf 95118293049477) (lf 1116991671688036404) (lf 95118293049477) (lf 95118293049477)) (node (lf 136902151184567) (lf 8634112177562782056544) (lf 136902151184567) (lf 136902151184567)) (node (lf 1859683) (lf 765688905285681164) (lf 1859683) (lf 1859683)) (lf 702645106632753163)) (node (node (lf 48929945346069) (lf 1026920777310191670) (lf 48929945346069) (lf 48929945346069)) (node (lf 125907840311491) (lf 1103496267310956556) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906726117) (lf 108856349278230) (lf 15906726117) (lf 15906726117)) (lf 8264916047727113371672)) (node (node (lf 99517413499013) (lf 123158187999296) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713566560397) (lf 1103496269055787046) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 7305793455477668479024) (lf 2007253) (lf 2007253)) (lf 9150666008041444212760)) (node (node (lf 7449485359) (lf 126457528238156) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 5460866824533992112136) (lf 48934106488855) (lf 48934106488855)) (lf 3195157) (lf 9150395803058917769260)))) (node (node (node (node (lf 1089541) (lf 8486421102795223040044) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 8855464092651374805076) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 7969741112153366380552) (lf 66526426865737) (lf 66526426865737)) (lf 3260711)) (node (node (lf 1812127763) (lf 8412697181293080428596) (lf 1812127763) (lf 1812127763)) (node (lf 32438948806682) (lf 9150666053121420951658) (lf 32438948806682) (lf 32438948806682)) (node (lf 15369789637) (lf 1071957875780075532) (lf 15369789637) (lf 15369789637)) (lf 1080962874132037643)) (node (node (lf 1946370060) (lf 8633941019886220738618) (lf 1946370060) (lf 1946370060)) (node (lf 15436669122) (lf 138001997414422) (lf 15436669122) (lf 15436669122)) (node (lf 16040935654) (lf 882806693040783396) (lf 16040935654) (lf 16040935654)) (lf 954846689523990552)) (node (node (lf 1515687) (lf 14227767368) (lf 1515687) (lf 1515687)) (node (lf 1712209) (lf 1103496269726875696) (lf 1712209) (lf 1712209)) (node (lf 17249018041) (lf 1071965575314260038) (lf 17249018041) (lf 17249018041)) (lf 9150404801462079504412))) (node (node (node (lf 11074117765) (lf 8412724198492798189612) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 1053965465221333078) (lf 1482805) (lf 1482805)) (node (lf 1117015867454554264) (lf 936823494652968968) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3195205)) (node (node (lf 117108257235091) (lf 136351522422836) (lf 117108257235091) (lf 117108257235091)) (node (lf 17248559281) (lf 134699301715976) (lf 17248559281) (lf 17248559281)) (node (lf 131407143297191) (lf 891813891221798932) (lf 131407143297191) (lf 131407143297191)) (lf 119852807929867)) (node (node (lf 1335331) (lf 1053944574500323386) (lf 1335331) (lf 1335331)) (node (lf 50033081294923) (lf 138003205521434) (lf 50033081294923) (lf 50033081294923)) (node (lf 17248952529) (lf 101166210334758) (lf 17248952529) (lf 17248952529)) (lf 8265096191712208519192)) (node (node (lf 129205167038635) (lf 1117018059967332424) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728595) (lf 138004682702958) (lf 1728595) (lf 1728595)) (node (lf 17248952545) (lf 972886377069330494) (lf 17248952545) (lf 17248952545)) (lf 8855392004271011168284))) (node (node (node (lf 9740205143287027277830) (lf 100067638165556) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 65425170161687) (lf 123159932829786) (lf 65425170161687) (lf 65425170161687)) (node (lf 1576312102422495310) (lf 6124985642184786214924) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3277145)) (node (node (lf 7822230218758660702340) (lf 918834385313693750) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8338874188302428700867) (lf 137998104739852) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 60480320979018) (lf 792726996127137814) (lf 60480320979018) (lf 60480320979018)) (lf 16643981319)) (node (node (lf 10773348923200854310916) (lf 136351925076026) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921925) (lf 1103512761596231716) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056439) (lf 972878685991010346) (lf 2056439) (lf 2056439)) (lf 9150593950447406153752)) (node (node (lf 97318390292621) (lf 9150566957436944203852) (lf 97318390292621) (lf 97318390292621)) (node (lf 48384216432660) (lf 1130534361642156102) (lf 48384216432660) (lf 48384216432660)) (node (lf 3178765) (lf 972886377472131142) (lf 3178765) (lf 3178765)) (lf 8855464061865049227292))) (node (node (node (lf 94568470126724) (lf 8412634130898297126964) (lf 94568470126724) (lf 94568470126724)) (node (lf 12953526453) (lf 9150666047623862812768) (lf 12953526453) (lf 12953526453)) (node (lf 7181492323) (lf 882782497342144524) (lf 7181492323) (lf 7181492323)) (lf 810733698323546123)) (node (node (lf 10268876937) (lf 8855446061760190873654) (lf 10268876937) (lf 10268876937)) (node (lf 125907840311429) (lf 1103472078591655956) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177933) (lf 891820483057057814) (lf 16175177933) (lf 16175177933)) (lf 94568200896536)) (node (node (lf 8412526040113556504708) (lf 126456722931776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130305886822541) (lf 1130534359494672422) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147479) (lf 8781623053369664536624) (lf 8121147479) (lf 8121147479)) (lf 8412490002516081475612)) (node (node (lf 4228243495) (lf 131955086458956) (lf 4228243495) (lf 4228243495)) (node (lf 4353854988144777773126) (lf 828739306377019400) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3162391) (lf 8412535047308448284716))))))
set_option maxRecDepth 524288 in
private def p24934 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ce40ef808b0bda19c430e8e4e83bf169c2d48e210126023404a8b3115be2cf40ef846f1d5a0ef429b8b42965b3b4c573810f0f4204b4481845711f12b9e2d588c683f716a42b4855f0b4e16ac596826d16da2dec0fd821108922dd4710835b16e6006c1fd81cb16c60a644a142118b5216ac76982a7129107ee5bd8ea116da2cb4033804b0b52169c2d58edd16fe146c29081fb16c6072c0e3801b039a0d6c5ba8449124208645b3809303ea0842490c5a912e507ee5b68b2d0b560a644908b6d03f6169c76e8b7f0a3614845bd8ea102562b9c5b382bd16d52b9e59680670096024c10881cd03a2073c5738e97168d3b765b685690abe09b459685ab1dba2d8c14c88c7124204bc38b80e712853b765bd8b6d04063a845968067009616a42d385ab0396071c00d81cd06b62dd4224897316d60af45b380931c993b6e0258eda9d0f169c2d5813f028a3a1a02fc04b00bd3b6e01280569db3012c7244ed783f607c45ca44bf897e147a750c5a90b4e3a825a4ce6f170606545a44e6d8b52169c5e28e2106b62f0c00d82c307f639b40c84b6196c206545df4ed5809616a42d38e2106b62c7c00d82c3059e064458e84a906520c5a72ec5a70972147a000c04b0002199c31081830012000c72e40018096176c30380009da716a447e4ed181160abc2f7866b0c713b3e0ef8adc9cc716a42d3839507322c847108b1e9cbf2e5412e8b169703003c0458e5f0b952d362d385ab169a398c5c04ecd9d9a2d0a0eec14703b93b3614c8b8e8c8319c4320464f8c76193a0efc5a70b56077c0e34ecb8a66146a73ace7501153b265c08299172907762d385ab03ba0722763c04b011a01c402c8ec58bae178a761c3c508ae11320dac06903693b0632d863b0bcd2cde1948b368c5718ac00785cf8cce173a75fc10105813af629b851a9d770f0c21183da9d7317c40454eb78446090a75acba71d6306b45604e8783962e1270ec2b31d6a383a312c6251c3a0832595c223053d230659a8eb1165616b475b8b2d11820b0413a8e869d6f39bc2d78eb703d206545994e878b4e2c3c12e89149c9f013c2d385ab1c9e060c7438b2e91832cb459a85690abe169c2d58b0f04da097475a88c09d632cac70785690abe2cd475b82151d6a06a47584eb78b4e215275ac5a71d6a0a9c4c04eb58b4e2452759c19304c92cae59581cd0b4e16ac0e38b2e9d63066c1324b2b965606945994b2b9656073c59881a916653abe0d182c08bef17dc33a85d49d5b2cbc26e8b3a9c17382c5574ea187320e547504eab84460902313c1b70116397c3134ea58ce61892571cea515c62ba2754c5a90b4e2e247108b869d4f19c430e4ea583aa07445a445d78ce2175a751c5a90b4e2b347108ac89d432dd47108b729d3f01340458e7901e13a76167838895eb16a42d38e2106ae2bd41b98bd89d37169c4c04e9987ea28da571c1cf15c5386e01b8e1a8bc319d42f04e4b9c96083a74bc03f00fd3a16034804f028a3a140db861b0cea189a74ac03500c53a4e0278e849d230ba424e4e758bd219cc2ef47dd811e07541074781806a01fa30cc7810f2205643ee45d1806a00dc09345c98c3218842e485d10ba6193473a4e8f8bda022a73ace7500b53a3604583170bda3a2e338864a9d131884333864c9d0f04fc0e54e85828a0612741c5a90b4e395a4a9c1b312a53a0603481d1011e001a5eece2117b939fe1ce8b8c8003015c00080e8842308440454e7d80e20834317c5e10cea18ba73bce77011539ee33886029cf3180c33885ec9cef17bc70c80e8842317c410886338ba218ca73ac005062d001e0fb85a90b4e0834726862d000e013402885c9162a2c7c3128e21036e13745904e7380ce01a45974e71824a391a2ffc6730bfd392602b808b1c92174a737c5ab0b4e05360a681ca9cdb12a418c4e6b9c9a39145fa4e698ce61862733c6750c1939960f78e63828e072a730c6730c8d397e33a85ea8c0b1814335861e9cbb03a402b8e5b8bfe19cc2e94e598cea17da72bc37306ad39562e886209ca711ec26f4e518c42022c2e885f09c9f05140c14e4d841a392e045862d1c9319cc2f44e47807a01fa722c5a90b4e0e641ca8e4397be38845f44e418806164a71fc57d0b2938f62be85929c77043c08e4e358af238d22cbc40f0b2d38e61e083da9c6f160c18983fe9c6b08ac1284e338b1615cc2de82770b4938c61428577045a033c1284e2f8b560a841518239038938b671585708a5714ac2db4e2b802e00642494e29880e389e1e083d89c4b004400c8304995732ac0ea8d78829305240a382a49c470b541a94e2185aa0d6a70fc6191c3b19cc31642a58b560a9231ac6730c69386e07f80629c3319ac302431d863a12cc25d85709c2f08b4127414b8292052c2b84e15821a1112709c38b0761384608580629c1f169c2d589589c1b11cc2db4e0b959a112456c493f8b4e16ac49f4e098b8616da702c2cf1c09381e166831c9c0b0dbc1a94e0382fa05a400e4e018686112a6ffc14d038537f62b3855b1bf7141c2db4df98686113a6fbc57f082e165a6fac5810b2d37ce1e583cd003937c62cb854d048137be10485289bdb08a4153829a9bd705340c8496f88ae258e1e2844a92c32584207841312c525864b0842512dd37a66f488cf084a23d26f4c40f082623420ebc20903ad27961d283a913c9) (q (ReplayFast.packedGroup 6 0x3b220fdc13f011239bc5c381dd897a0c8208ac5a70a3604545cd853717b103c6003808d012a022457a813f1cde16ac14b825f05620a640788be703ba2f941fa894283bb02240038093011a025457a80f117c2064c5ce40f1811204fc0038093011a025407882ad1cde097c14b8299056215a42af85a70b56112426e81dd17e224fc07c8713025e04c448f894b1c3a103c133827d12ad0776003809517da024c5d1819388de0772078c5a70a3604540fd8bd88113001c04a808d027e39bc2d485ab0be20224078819303730a644a441938b52169c5e68b1b179e2f1c57883fb1d06096c51b40f18b522c545c683fb147502260038095011a024c09f8e6f06320ac41fc829901e2064c2248089174503c60788afb1d062fb2078c5ab01e1064e1068be6811304fc7378007011a025418c83f905320ac404f85f1011239cc164844917ea13740dc819316b90fe65e68bc715e2112431b42b185622b747418b2486332e345748b8b08923a0c5c441fb8a6e2bb45d18e8303f506e60258025028618ac0dc42bd8be6022a158cb2708922c82156cbf5089216a42d38e42852f16a42d38bc3179a38842248bc484bf3aa42248b8c84b713745e24007827e066c003420d8b5216ac4a4894308920fec59041df827e39bc4608ead168506562eb8658822b169c25f4007800e04fc0cf8b9281e30fec4a14007827e397409f8e6f1ce6012c2d485a70c3a077c078813f1cde187408a8007072e097a003c13f1cde39cc30e804b011617bc335863901e20ab40038b1505322c3a003c13f1cde39cc30e804b011617bc335863901e20ab42f486730c5a174c08a85af000e2e0c5a48195004a07a4106805715c603d47388b00800f04fc7378e73053223040d98006822b04fc7378e7300962e3c5fa8e45011617a4339862d16c2073c10640f1827e39bc30e8e73009616a42d3831901e22d0c7668b2917ea027c722808b0bd617b433a86710c1a192c08a844917d238841ad8bdf05860b3c1fd831506522f5a078c04b027e39bc30e83191ce616a42d3864d01e2137426d825f011617b4338864b04b62d0459d8e2106b62c3c59c82c3059e0fec59b831484bf16a42d3839d0579096e14c85ab0b52252409f8e6f1ce6012c04585ed0bde19c4335864b0c720ac412c825f04b60f144a1425f827e3b54590425b84be096c2aa40f19ce616ac5978e7f01162c545c685eb0bda17bc04f86750ce219ac30686030cca0a5c75483fb01e20a9c4a14297813e112426c811508be0a5c1fe83f90aa9193673985a90b4e230470e82590c9a39fc58a8b8d013e3a7c1fd8a6708923aa2326c2991c1d0af61cd82bc863339bc73985a90b4e077e59a8bcf170a2f3458d809f03be0c6404585ed0ce2192c2d485a7178a39b4710825917860fec74f46478bd2022a31bce831789187676b81f5170917c672e813e863316a42d3839507322f147108bc2857b2f745f341fb88922e720eec5430779051626e8946827f077402585a70b562c3c5898b2700ce04fc7318145162a072c00d81fb1652080415e82b5012602347678b16857b12a42558323163d07ee0ee8b0f164e169c2d58145162a2c4c0e38e63027e019c025851f0a3612a40fd82b503e6085c58b42b59ca206120a2c1dd164e398c589813f161e019c02585a703f20514594851f0a3612a40c286210cce17c404581fb8126025458b8537164905160ee8b1303f22c9c7318b0f0b52169c0a28b2103bf112426e8a66828b04fc5878067009616a42d38e2106ae0d6c58f835d0032005416182cf09562c740138329062e191c324864b0ce619d4338863d0b9617b4177800f01160f4c04e808d15fa2b7458c8101024a036a09fc5a70b5604fc0a281cb162907762b4855f03f6077c18c826d056a097430e81ff009607740a082bd03050ad60fd81df063209742b4855f04da18740ff804b01260ad431b8bf500ce07fc2d5864d171a0a64463464d8b52169c2d581cb038e006c0e6835b1c9a0e5c5f34637809607fc12e8093056a18740338ae70c6e0e7476846378b4e16ac7358ecd039a071a15ac5a70a3e146c2548521056a061a30ec1ff1c9e0af630e86710c6e0aba0eecae705322d340ee82bd119507765c181dd16a10c6659a81fb1d0e15a42af826d179a077c0258b0d174e19343508bcf165a397c0498318965b169c76546a1974e2cd40338e87073a1a840d48e5e8d4308040258093011617a42f686730ce218b430e8213030a143474d464d966a019c743804b0b4e16ac09582bd1cbe024c0f98319179e0e7472681cd038e2e1474081cf15e23a5c5a9431983e6169c28f851b095214840c282b59c3e084a0efc1df166a077c5e681fb0ad2157c2d385ab04da2c3415a81f303f208043508e5e856b3a1c0258b2d030a1884333864d06322f141ca82b4863316a42d38e2106b62f0c16183fb07320c62596c5a70952147c5e784ab06422f0a15ac067009617c4045809305692c36743809f009616a42d38b0d03061884333860701e20fec5e18e21178a112447e4b0d8b4e16ac0f981f904022e54350cb85179e071c10b851a83bf07ec2b4855f0b5e169c2d581ff04ba09b476981df16821a845d18093000203d458688c70532043c5c687a10396071c092814703dd1a860d48bba83bf387412e8ed303fe2cb402586a111f20fd41fd845b167e) (ReplayFast.packedGroup 6 0x390e03481f11d71387e03583950c8d38760a0815c9c2f032c12b4e0f9b260ccc6d34e0b8a860ee2700c03900c531be23d849a958b011c5624bf584120ada5f8cc6f01f231625f6c02106c201ca5f4c449068d2f9e02180de9197232c2f14be59d8a01c2556c03115592f8604980568bef0cd41eb80590bee02e20fdc04d03f52f7e2458bdd8b1a15c25ecc4a70a06141404341b783e2050c0e781b697af01bc1b64bcd83620a920f1c1e301052f1e1e0840507b52f1623c8554978711e424c428985122eee0638250975f05ac1274ba7819e0a0412840e38b7a16da06ec0e3002203725d1c3c907d12e7627a85b6851f16f414785a497370b541914b958b5216da5c9c5b90b6d2e3e0328069061b05640ed4303860600541864b8d875214a25c5c56d094d2e261e483ea970f0b841b54b8587920fba5c1c17904a92dfe116825496f70a0412b4b7580fa049a5b9c17304a52db62df85b696cf08ac1294b6385f6129a5b0c40907b52d761a7845496a7087c1214b5180ce01ac58b4b4d8aa60a7a32bc6130cad2d262e085b6968f0b8424b4b4381a60fba5a0c487090a007259fc3c908a92cf606a8254967303241f54b378412076259ac0b502412cce2048592966305cc1274b2d837e13ba594c57f0b252c9e2bb85b6964b06fc1524b21828e071258dc06b00ca2c6a58fc06b00d22c6258ec21505812c6e1d38368823f019c032811e963311ec2724b178786113a58ac04101012c4e1ab8e9d06b52c3e2f08648862f0c5c12f805a961b12242764b01806a020257ec507070d14ce299821c958313dc5604afb804a016a305c4910c152bd616c82d70ae12bc615f85b69297078c4a54aed8456093a574c4b706452b9e010833306ca0164571cec500e5151627c84f08a7b151429e85b695bf11e424d4add811a008402b4ad9876e0ee429e8e0c95ab13fc2db4ad184660a92566c0db01c602841274ac9858a0c52562c8c106112b0624184f0957b0d94039453f860a0c24281838484d709ac29cc53f0a7216da0f2c1e50b6d2ade166831a956b006c1834aaf802e05fa556c3d70171052e0a5817e9553175c02d4a37858a0c5a4a5c37d010524fe27d81e8924313e42db491f8bae017a465c5d700ad231e16683088c3b01a40e781430c39230616982d10ae119d601f81e506fe020a339c221048119b6047802b03aa19b2338c2e90bf70e941b3426b877a17ec1dc426384c61594135466f9d120c5a30ec1f10c3919b60328e7c8563019415842b5809e0ad22e4c0510b91064e04a8192828b07fc0a2466b80ca3b1a08ac38d022904fe032813e8ccf07e4742405b8096016a02bc04b00ad0176025805c80b3012c02c411180ce04420c1c04f030501d60328074836f01a40db411380ce044a18bc051062d01c60328070869301ac1a4431580a20c520c3c04f030d03ae02680ea81db013407640ef809a03ba1a3c06b068d01ce0328072801f19c400746158ce218522fcc6710bf1191e33986468b8f19cc2e346518ce6194231dc63b0cdd198631d86608cb718ec32d46458c76191232fc6670cd9185e33386168c7f19ac32f45cb8cea172a309c6750c7d173633a8612801f173400745cb8b96003a2e3c5c7001d1c4e04f80e9809a03a2129c57904a509562bc825489df169c27742a18b560a821f5c57707d511462d4845089e3169c27844538b52114a253c575094d0fc62bb83f087db15dc1f643e98aee0fa21f7c57707dd13ce2d384f289db169c27642518af2094212bc57904ad093e2bc824e8b4b15cc2d242a38b560a8a22ac5a908a91a860038ea28ccb15e470b465385aa0c6a326c03b1c21192e0038ad48c73001c5684637800e2b22315c007158918960038aa88c43001c560461d8c4a06da306c48505bd182e247801c8c0717142db45fb86fa38322f9c50703d117c62e18dfa8bdf141c1c045ed8a6217ae23783bc8bd307540ae45cf8ce6182a26dc065011e075401580708423003c2e786208373001c55e419d800e08440dc8aaf033a2cca1fcc2230aa906e6108800707f208440d082111cde06e226cc0071c15117e00d830a87f32b040ce8ba6842308445998007035a2aba136c03b00c50846108826c855b001c758426d800e3ad2108c00708be0ab4003821115b206b45dd42118ad2157c10841b9800e2adc70581b8842311241368210855b16b415682c1035a09d41fc4185809e061225fc5af0b4e16ac73281c688bf2b340d68bae87fb0fd447c42ad855a15a42af826d03560fe600385a9156a2ab4705825d11f90ab600382ac86330f1470042b19cea01d2156c1ab15810a6633585fa852f148c1d7425f9cc2174a108c2111241096e13c8264837316a42d581b8841b19d4329408b8096022c2f486730ba6016c00182b483f7022c73c80ea83bf16a42d3835a83270ccc1d6414580ce0512000c25d0001051604f825d1d3d04fe010807481e30e2c02582c901e1045602580f1865a0c5a044c5ab0b4e072c00d85a906b5001e2d380070126023404a808916622b7c59e8e831d7a077a044c007012a0234049813f0b52169c2d5808915ea03c408a81fb03262f345f38bf5053205120c9c0f10b5216ac4a481fb027e001c049809501120454078808d15ea16a42d3829916362f3c5e284dd03263a645e54193827e001c049809503f60a645e38e6f0326))) (q (ReplayFast.packedGroup 6 0x3d4c0a6845107a215ac2b1855b077e0d2c0d8833d1eae21d42a0851b1e86072c0a384a705c20c6c2608abd07ba38a405a87b2957b295c55e8a4c9e8706c47ae8ed396322a4c5458abd8a1a138a2a0c5a9157a072c0a384a706ee15042db4abd83620cf45ca8b190b7216fc55e8a9516c21f8a55ec7c514923d0c51e4875829a0d2c0d8833d1ec2146c76981cb10ea051c253487585c20c6c2608abd113238a443a4f638afe22727b0c34b172a06c419e8ed305fe00747afc147094e0ddc2a04f5985d638a27abc451077e22ec7ac8f570b763d2a7abcf5711753d7618d84c09eb708540f74f598ab62e527abca5314fa1fac7aac0b5178d3d4e2288f518ade0a827a7cf4916663d3658c8a9496c302d45b04f4b9e9602d43f54f4b94a62d845514f499632292a7a3c419080a269a7a2c0b51ce93d0e20d80b507b53b4e58c88b285ff0bfc75ec17b094d333e3f680b514612e3e0aa824694df1f5c53789b3147e02d41758407199d2cee05a8246965f05bc2534ae7917a2af675088b895532c64511488d85d631ba437c1ab03dd15062a084a503dd1b661d4846a8da7103450446d18832101443746cd8832106c20289aa8d97106420287208d7b222458c888c8d770f6c357c55304850a7e272855108f60a7c43046ad9bea217a355c09515511aa60328ed28d3f0ba47564075805601d234dc09115791a3e0488ae68cd70084335434787160d1a09fc08d027d0226033806b167601a40448b2e89fb08b415241db818e3af20ecc4fd09ea076427b86d30d2613ec347815900ca01a40ed868e86ab0d5c1aa83c9059e0fba001c4ab00051a562a7844e8d1b1144344c56f05491a1e0338069165513f60ec869300ca01a434386d90d1213f418686d08d0f1a4c0ec868700d601a426486d70d1711fc27246878d0e1a2c1ae850900d601a4272847f1e891a2e2828501163e1b4a344c6d90a021a321b4c1591d69076634981d90d0e0da458d868a86d31a4c34385b300d601943448475073e0da2344c1d90d0e1a54344869f0d3613dc7a186ac8d3701ac032869b0d551a7e343806b00ca0bb41b5468980ca01a435e84fb09ee1a2418686ba8d2b100c343806b00ca10cc34d86af16521aa2345c06500d21b3427d84f70d160c3436541d98d0e076458f86910a0a1b520ecc06b00d2138c035806500d2076429183688d0f1a1c28186b48d0f1b545c7868709f6141c34a46878d0e13e434f46b3816639aa34fcb1f0d191a5658f86b28d271a4c34a469d88661692349c06b00ca1a4c34e869b0d3d3d1626286d69e8701ac032869b874a0da234ac6950a0613e434d469d89ea13f434dc69d163e1a6a7a0c56f04d1172611682a08007000c2e44f3f85da31ba79ecbc3093211ec4f94f3b938614344e34f3993860ba44fb49f5944e0bb44fa4be580422f92302c60501dd3cde0a081ff03053cd61e484509e6715c44608f31891a00721a3c2c706be0d1a5f2c08d17ca015a797c4f9091e0d342764be180462f82796c04100fd195e1988365005a02441c682c50cae3b8c3248e8b0c261964177841d0759195e1988365005a0244205841105de195c1d64f2b8816104420b8a189e5308842aa4edf89563b7a793c5bb0b6d3c9630d81829c3b2db41dc4da59b62369426e8d608cdb0fec075461586de3814149cb89060901c60ea814103e619b403882b30bc618547538e1d030608fc12c829280e307540384f2388061662790c20905753c7e17584071ba53c7627f8b6c9e3715ac1f74c0f864a303a03ac1d500e93c660a081829e2f06cc6f64f1588da16da789c3291b253c4619b8d989e1f05641234e9383f23a4a786c54d048500060ff80009e1717047674e4980423922784c4250b313c1e1948d909e0b232c0394f038a0e01f41c442b582820ad2780c10707ce111277fc2c9068d3bf61e183d89df706a42a34ef982b2127218bcef3185d000e0068003062d3bde17583de9deb3abc12b4ef3865a0ccc6c64b0f961e01ca778c5050b6d3bbe05983de9ddb184c1774eeb8a720ef2662cc3719e203d46624ee98a0a05e4773cb8b049d0ad60f982b48b9317240c24ee584660a82771c2c5064e0c52770c1411dbf08040c24aa9875a2aa432c4edd802a006c6f983ec9daf0ddc76ac2cf06a53b4e0fb808f1d1d1c1616e85708dd31c1476986e901661ee2769c0af016a1d02382c7050f1e02c4444444d821e1132768c06f02453b3e2d585b69d9b162c13d85a49d970bac764c47b092d3b1e2a583da9d7b09cc71a4eb985d2125a75ac4991d6315242ca4ead88f2125a754c5b3071211b41f44ea38462031412a4ea18a1a11fc26f4e9f8a0e01f40f54e9d8082021a74dcd9518720ca46cf4e99983a35041948d429d2f05ac0f34e8982d6095a743c0b11cd5320e1d2852498ff3a1c641835f18fd3a1e1b083631a053a161d38464966715fc5994e8385da125a740c4fd0b6d39fe1a1896e9cfb02cc1214e798b021652739c2211ce539d611082429ce702bc121434182b23aaa19fc33f06822e02737c34309bd39b620e8e4e9cd70f0420583da9ccb02d41214e63814e090a72fc47b03660d0c2724e5d82aa3aaa258c4b10ae10a76114829c9cb711ec24c4e518af216da14ec10f0539393e1e183da9c9b396c0744e458082020a1ffc5490a9e0ffa0a8c1b30535053e0a781510ae1) (q (ReplayFast.packedGroup 6 0x3d4c05684ff06ad0a7e1768efc815b134c056411185da0bac4c540ad9ea6138c056811114ce22ec55187eb026e1a52088c0ad0222133c54788bb10aa2a8c6f88a7c8223133c7a980ad151e0a7c5338aa314fa27ec1e1841b15cd02b626984cf1ea602b47a58f6906d616fc23a8403099204447b58a9486d702b42df8f5306d60ecc23a8403116622941e183d905d621e21b5cf69067a0daa088c33d0b2615242be858109ca3db448840ad899e3da42718f53067a1ab47b780ad152a216c7a68159036219cc568891a815b0f0c29082951ee2394c58c8a5b03fa02b42258b17073a0444307865f1c7e144a7b8ca750836164c2a4858109ca3db44864f6f94be29ac530883d1be3106c0ac8df08d5b22cc45f8b190d5a3db60d88ad086d70dac3fc4f699ea60a7c1ab4f4f842e3a7a271c4cf09c53d2e1d9835689c7138c7a588bb016a2a3c78788549e97133c7a9829f09c6299c54788bb13f60f0c05a82ed07b9138e2678f4f1ed20a7c7a584e31cb63b2c0ac88189ed73cfc42d4f4f9e9e3d2a7b4cf5306ad3d9e058870a9e973d2c26788b29ecb162c13b826486d722141b588b29ec3086c1604f5f8b1a09a27aec4191eaf10144d64f558812107c4d146e381661b8a7a7c0b514b51ab6457841b0d593d2e765887895bf056456f4f49807e021a79fc1591cb53c9e0ac867286d70bb458c836b03a63cfa382c2db0e093b4e10281e89d7707a40f5803f01013aa605a86ae9bef11ec741449385ba124a5ecc5bf1d9d2d861e884509687055424e46af8d5e0f72345c68b14e52cbe1e08ae785da0f6255ec2cf165d2aa61e28554853f0a7c15148ab915622ba507c5ab141d284610b81ea941f0dcc29e81ea92b30dbc1f483cb07920d6a49bc773082a27123ebc4c109a91dd66f983e907d60b3c061801c8c070f9c09341e183763cd44a38df30aee16ac2db81b1067a24dc17d83e9141e180c754843503c22d8c23b84e51546294c6fb87748c073cd449b8a0f0fae25643014a0f8376251c6f982fb15520fa24acc5ab01c63cd449b81bb128e37cc17d895907d125162c088f88faf06ec4a38df305f60fbc1f485770b562e4c22180bf0fad24de2d581bb1e6a06c419e8a11126e1e4c5078403128924de5088f35036224da301c5770b56180a508c1bb1e6a16ac5088793141e100c2cc8aa294232af450881bb1e6a251c4acc4431be6256255eca11155315dc2d58a6f8b3a16da508c1bb1e6a283e4a38df307d20b3c1ad495982060fbc167801d047602924a3c01506b525167a68b291e9124de19e8b19114f29d4525896f14c11f5e00e82dd0fad228617e8b42913f09d413148638aee2e523eac425082628fa3e7c01703951ef60538eb68a83006400a80de89c7134c54a429f853e150427147b9814e0f6a34ac6950ee9138e03e835b0032005427147938ae63c9a3c7c20505751a560598eba8d1710145244597842e07ba271c597024d130e1708ec8853f15043ea81b1067a0a7c3c9878f0d161ee434a87ef09c613943e1850d0a921f9426187f116c21eca34ac69509ca043c2a88e6512751ee658c8a6f0d2a043c4a8468b83620cf434584e514d6284c2a48593083e26ba345c7b909861a2a3dccb1914c11e3e3ea829f0f1e1fac0d8886112b11e3e2a087d50f1e0a7a3c9c1b1067a133c3c98b190f7a1f3c49988610f711f3e2678793067a06c458c87bd0fc60cf40d88b19114e25423deca0f0f9e1af44a2479383621e3c3c989370f7a21860878b2a8f271e3c3f5833d114e25623c7c9470fa2284435ec0b51d6d1a5634a84e4853f15043ea829f099e0cf445d84c515cd0a7e0d8833d0d7a1e4c58c829f10c2227c087878e8f27218c4508793114f043c58b47d58faa06c419e88a7146a28bc75884e4914f2f642a087d5155206c419e8abd114e13942a485510b26107c73287b2957b06c419e8aa309ca1fc423b854f0aa202d455e4bd991220cf40d887d5117e22ec272854910f22d8620f8592957b09141ee815505c2129a554c7d50a8206c419e8abd1e9e2aa255ec8bb114e28ba537cb190fc5296e78685948d171a2c53147d58a821f5455e85bb077a0d6c00c801501c20b3c16e833d071207845ec85bb0362167452d84cb1da5296e45d8a6f14b52af62b98ece94df1fac5178f5514a5297666385231981296e53788ba8d9702d405986ee883b10743654a15881e10944c948ab914a25bc44e48a794ce0f0c7a54897808e0c223eac2170a820d6c16782dd0b561f542ba87d7894e078429c83888fab15043ea81e106b60b3c2d583890542157429c47d58a82134c0d8833d03de01b452d88970fae2c6445387d51429229e58c8f5f141e25bc55e47d7945e229c3eb8a5d14f62d8451f48a79eba22aa44bc8a7112d296e2d585bf1eae16da3eaca5b0faa29cc51e8b6187862d827afcb191eba1f3c4b787c49ebb02d409148ab8fa225bc3e44897914222ac4b788969c1f383c61a48a79632227c453896f11252e4e2b98b9294df29bc50b4b498b562d247abc55d054115062a0807d1ea6049c22883d10396004c2cbc12901bd038e2b980e28a8311442ad85630ad63d4c2a08597145e146c0a6834b03620cf418d84c11466138c7a1c50d1451165e0d8833d145e2e542df85b90b2e3d7c0e5459796322af45108a150afe165a55ecb19140921d618984ac8a83) (ReplayFast.packedGroup 6 0x3d2a596c4fb165908460a082111e6d2bf603e8afc85ff141c17f4b638a062d8a03ac08f00e9403e2c585bb04fa403a038c08d00e10cfe035833e9cef013473b466f895619bc76f50158666009c02c42899fde0a22809c57708822ed2808c03700c5403e21c85a4a01b0114182500b886a0faa1e1c3c3201302c41ed5007998630d407a8ceea00b13bc6ff84c08ac315b42b08266a00706240a94f2b883e102620489ac814b3dac05248d191a23caa7f5c3011fd502966f980a500393fee02280de91b323644c14d59839607b268ec17d1ff52f7e1158bde9a370d5c0ce4c9186262962646c2f907960fba4d0c3c1134132266448d591922074c68e4c899912073c0ea8c8c991332240e88d1aa003349464d81d51add3ffe77e8a6a8d3700b434d4fc3845a094251cca391f8629427fec2cf00393fde04d80ea83bf077c0ce48d191ce10944684f8b9fee216a46cc95f054e246a052c0c30149234646688d108362362665cf8b19953fee7018fef018209427b7c2cd1fdd10a62148f6e9ff335bc69281cf1abd3fde55181b312bd3fd60e184f09fe7030400e4ff19022106c4064fef845e08c400e4feb85f23faa7f6c817108a10644164feb81aa3fa675182551fcf08bc00e488781aa095a368c6d1110e10344364fe59be6007406183ea9fc701f41c240c7818e095a795cf2b11e13e2e7c58cf88e2f0a9c38b4f8b81ea310220ec41d1f153f863ac84570ea93f7e4e583a313fd3f7605080a30ae13f6e2d18d909fb30e8c7ed4abd9e9a1652346c1bf0d1a3f6455e4fdb85ce10646ea4fd989f606fc03e816f03d92af60df848309f613c455e83529fab3f647ea8421080e1d527ecca0d0e9210544cf4fd5935a102c3974937926e29427e5c1e114193f267e58fc88e433f543908fd7883e10ac39e47219faa267c21187209fab1024209899e9fa73f4c20484230de93f4e41184170de53f460f08e7911c93f3e0aa82e109393f362b783e89f973f2c3a884070e51340e6818cff9f8e33fa7e5c4210816269a7e4ca090e8a10544cc4fc78842102c4d64d0394161d1c20a899c99ff1cb420387529817340c605832d19fd2f960ea8be49f8b16ec7664c6f82aa31ba7e1c34313b93efe7db824e9a6b0bb47df48758a1a21d2655ccab1a693f065288b2f13f13e5e7cb87929f7f0bac4c7497d978625f2794c47b1e5137d62868fb4922b37d448a4fbd82b231ba798c48b1e612f661708bd89f770bd41f74fb98b823d827d3c159048e090405385511f4e0fba7dbc16302e200727dace5b0a4e073c7cc498d85da0bac4c6498785da0bac4c34e299c522a02557c043155d3ece2028b2e9f630bac4ec4faf832e09a27d6c4d314d13eae22b844a9f5302cc35d4fa785c2126a7d2c0c91f4710dc1f54fa189fe2e4a7cfc27d0b493e760ac8f9b8482154424c4f9988f613827cbc4d30a113e561758efc9f2702cc73a4f918a1216da7c7caf506453e3601e80de9f173e2c4c984110e3d268e7c689a308161c8a324ce590c913e3620384210e953e2e20684270e793e261d383a313353e1e7c08f858082049a714c50d14f137be1738e288c530e946f741b58286003c31481b49f0702cc3964f818106049a7bfc01300360c125eec57509022f727aac2f7094d3cae480841911b1239e473841f11a11b367aa86cd08521d1c7958a0a942b3d543668a1514693d567bf8f5515053dfe5018a19082626527bec5931ef716042be89109ef301e47b84f77890e05942534f7588fe143427048a7914e0fa27b9c8a508ae2272214c429081e10943904f719ed60a827b7cf6f082e10ac4d14f6f8e46104c3a54f6d874a0db27b5c239047600727b4c35b070d23d62bf858111e93d4e16f801c9e9f10442354f3389a229aa791c40f084a26b2786c40307e13c26286852497b30efc1f44a11839e149a451c4371145283e1eb859893f708242934959874e14a24a3c159178522b62d5801d04723cca455c3a708d5180e79183f083c315fc2ca40ad815a3c3430181e0914703241f841e189a60782344c5011d9d07860f0868914f91a561d18bd68d132a8c78489c683c3134c0568f0d03c2180e5ec835683c33c341ab869503c222b478688a3067a25bc44d41e1815a3c340f08689128e180c7a78df28c070784344807d015a3c344a388ab0c063c0a455c0ad1c0a2564453c3ef0192110a344c0ad0d2a229c455856f067a1a22455c695099e2a52453c8a7099e2a5423d88ab0cbe056442d48ab8442246a453c33d0466133c54a8689979a2c620f0c0ad09fe1a542bb88a71ed60784507868914220fbc1c480a700da048c3f8469591561a5426789fb11652d1e17e838891571a54786833d015a2f6445546959e1a2d1c0568359059e0b6c34a4b479ea602b423d833d163206c43448b470d29180e3018f4f83763d3a2a9c5530cbd3d4e05688a717b313fc2bb8bd8914f3c3419e84cf114d3d362be857f1499180e30187748d2b0fa41f78403014e1a52508c4ff06ee28427a5c56d05493c3679a80ac8cbf091432f849a9c7f0b841f74df1815e04824fdc88508f63ae443c485587920fa45c487eb859e011418346ad814e39d234acf0d0b250476057811c8cbf0b8405383ee8c1f011c02183ee815b134c05644e38ae616ac119858b0ae102b60568a35015a132471f8a2886d70f0c1e08a38815b)))) (q (q (ReplayFast.packedGroup 6 0x222a4b2c2a712c917de04e85f6872b0e545f450c183663dd285fc285217b033c129c3eb0ade0f2c1e68252a17713ec07148638a02218a85ccb4102f2319a85bc03d010103f605780fca16b16fc5ce4ed789e23b5c0f650b389ea13ec10e50b18036070a857c105202142b614280c6a15713ec0df81ec8b2f14040b68596973b169c5ce50a99fde0952853c2fd07dd42860b58f40a00f141c0f74eb3845640cc1378eb305813f8e00c801501b13d962d982c09e6f33b466080f518653a9622b8a569ab7401c6ad8cb101f6301a6adc0f901ee300a66bc1b30626356a10cc219058131ce6248333189931c67dc84d498df122424184d498db16f48428f6498d3140428383b898cf14142534c658b823942630c44307d5317e0f782e118dd317627d81bf09e1316e1a7854482ef05dc06b825498b300746f98fba98a7141c7f146478136097410845378a6e0872295c02706664282287c4b70641073e297852a836f01a4025802500b6174c2ed8ea50c6606dc0e7850f0c8d2fde0e6820e839f07c40e745f1877217c41de4bf186de0ee251bc32d2141185e0a080252142057c30b85da8c770e341928a368a33120c25342d9896e381c574851909aa0b6427b84a68c0b0b34574418789f607ba0c1c25d030505161c882031d1d022e12e8605030d000631d808b000231b40a28c690666319a045c00118da022c1c78c708e27196c1d6408b800231b45f8871319ae317c6298bf718b6319403381ff01152fc604a863a8e2712a40a2832118d105160a28c58857b0c945644145800231b41c68cd718be314c5fb8c5b18e2319404a83fb0289000631d8c6518b2000415e8bf10bda31ca000ccd718be097438986071caa335c62f825d00023cdc0498c5d03463182635c5370779318e0a781ca8e2731643898c5a8c77314c5fb42bd97e231ac0258c5918b631c46328cd718c6317c85481a9214e0af2289c2d707dd0af61018067057a051431d83fb0a2631a4254832098d70e6c1cb8c690ca631aa854c5210352318429185eb18d9429e0498c6098cf2adc63350a587160b1c1a450a38a46083a850c09500b5147e275851e839f073c1074003812e0804196800299af067c6314c53835a318a258c4b5096131266298c49065a3752629c3250652314a63cc24f1c6a010c06d49558a02085c84a480992fe25541538910900f24344bd82a712a11c6e4048803054e201a38bc70d0e2e1c6a63acc7503a6073c63c4c7598ea074466b508d8d961d22544c0b310fd27d64fa8a889cef026c73b4beba11a2faa83cc03d01c122de02085750aee22da760c04501c122de16790788f773b041d74797808222da3c8c00b06291bae37587bb01661e42365c6cb1ece1e5a5ebc2e917ad39be479893b054e25b24a1c94311f20a9c4b842539f6e094a610c0131833006c1844b6788fe39ba139c27316cd2ff60d98f9897f703d465d4bf997f630645fc81cf17f930660e881d31831305e1f3830897f72fec60b81d5184108f600d80190479427e0b580c6972714045c94f1b85f63c6c5b1509d879e115275ec50506023af284dc1bf213302040f65097890e059c5b1509582d607a2113c2270156090a849c5750ab2155c2b984d503361302762cec5027d42461968b56a11f04ec21d508d865a2f6a845c09501262e7a076c09b01d942262a88240a05f398432e4eb19d62125a12fc25f205d421e1b983b895a306fc568508583360b02841c20103e62e92840c14120ff07cc0c2507d834a2aea1ddc461077541ee730863ca0f30ddc185507786f62c52587c091205e0d845875075832206ba80ac09520293cae2b9857714b23cac5065073a0e62f445d4832f035a2b0a839c327066a2eac0d68ac6a0e315cc2bb8a148d171a2c51048b78aea15dc463476d8f8202cc3ca473d913602cc3a947038eda02cc45b46e78e061b9c05a873ca05b00c48164fe19fc21d82837c27f1f713b4e1468b1c856f0a9c6f682b703623b4a80fc205203d075e0d981d69fb73f6c6ea506d83760a9255ac013156941ae0498edaa0d30bec1f45067869e114a832c04b20c908961128242a0cb01340288c0ca0c7168c7805061886a0fc282fc035010511f60ef82cf03390b9602283e8801b075400680050c3617842e6807502be11f417284969e8309c4576418783fe061a493c5631e81000e1cd8002924706cc4918343124d4176046805aa0b7027c0755059829e070a82bc5b706f22b6282ac02100b1414e2c0857f119d413e008904ea0a301a40338c84a09f0064183504d895205040c246458c8a179a825c4fb0f2541262d981e8a08f3a540d75045819e095a22fc04708be05fa821c04702fd41067f7801d017a094281fc0b107bd2f7e06a8e348cc715e45ef445d88ba044c7338662a07b169c27c80e2a07737cc1f4503982e640ca81bc35108a940d61378e34a06709bc576501f88f6407c24c5031808e3ff2785c5011e15378e1ca838f073a378a14bc097052d3fde1fa8ff69dc70e64771502f87260b2418a45f7804617da816c2c5064e0f5c177502b89d6146a814cd4904ba3622130c22904c1409e15482b6965b1224596427984f2098a337c39b028219ba812c33d09d93b0e0878ec2a04705545e15021983a12ac617501f9f3205540d881e8a03b15dc2b883e304a9406e2828f1b094d40665969017837e) (q (ReplayFast.packedGroup 6 0x8b413f8baea1c7035487183eaa21b2dd488650bf84fe3a2248ecd8f13991026204899e919342fc48e88c892cb236c6c4891da17e259448e50bf92560a9c46d414f829e07227c2d0d70aee3e12829c435217d104620880fc97f32fa407c8bf89e1b0b840538f0c8d2b033c34a4d8fa0a6165266ccdf307d509ce067827298f731ec66c81d319c1325e8878c95992e0d841af8c94992f363c1b28c96a21f32646d083631b2144361f583f10796443242ac855167d11a622b8468a21b1f841834817902e21da85dc56b0ade42ea40bc159102d1b8e38086e2a21721c412a510989fe3942380c0b501621c02883c2ed0e391e3e3c78bd6a1ff27244c790e921fe26d2882c5791739440e063843ca203141c07150ff874e3752802c4892009108e2119008a1fb040c74450fb8af237ea0f6c50700fa07b280fd01f0a4d283e5078a5a9f133e244ca50f9942a164a40acead102a3be443950f78ae61352874c99d1a6a26fa870d0e921c143d627d85b69fe70bd41f44f4b81a23fca43ac1bf1e96317223fc47f10e943ce16282ee8cdf0b14337502989f2268a7a6cf4d0b25401e6cd8d49095636ba720c5c1164d38fe71f8254967b0354720483181aa20c459e4f85973a38ba748c83104a9390659e8e3f8ade0fba67dc505164d33e606a83f09903320467d4bd780fa401a5d3d02919dd2dee06a8a7387de15bc12848f5886a0fa246fc47905d6125a467c5890b491ff66408cf88383070415247e1808a3e1234acba716f608c47db828b1d122e9c2b78fbb026a43cc21b84350ffa233c53989ef109226fc3f08e3f0d29233e879843716f62e9c2b78fbb02aa233c7488a00919f43cc21b89cc8ffb0a2c7448ba70ade3eec09a90f3086a38d4720857f0b0223d447b88cf11be1ff43cc83a317ad390672090f3819e2e9c418c56f07d52046418841310211f5e0cb87d69f3f41642784f738b163e7a444cb0110ff17bc3c0486b90d62224173887e9d1b3dcc4574c8f9d1a326404b8c8e9d1b023c0488d6c990f01940358c869a13376c2918d7a928b15fc4a24cdf9be60fba1cdc2c50735320664083fb07ea36fa640cdc107ee372a1cdc05107363a321e8c3d1079e007263fcc7f19be32041b28d08a1ab120c86a4e49888621525fdc4fb092206f427749e997f630aa4e8c0f51c9126261fa905a8f4b26244e882eb13d11db63b687a4a1e3115c4d644df86be137a877c0ad167d43b620f841b102143ae2e182c0a1d310a44da84110e5900166d78d251b4e366c0028d48a1cf275441250e584e238d2871c56f07960f347db8b3ca1c310a43a989ab084e290286fc3f307ea33da86ec3851e5a0e0286ac16f18cd400e0de8491200542ee5f384c0a13f41a42b58b629c6f10341e284571c6d427671d8756a11b0ea4784462f80ea18bc3ee4cb38902319a447cc0501f232ca365c6cb211a1f0c05788908f4f011c25288c682db05840b6801c8edb42743d3411d821e0472384c7090eda02c4057888e8e131d1c37680b50e11427615387a0a0bb0e8c20c846a9cfb088c73e5055833605340f34183828200340c150518aca15742b4856f18c5412e2018b29965225142c94ad58aee2b527fbc58712353fd605f80cd00393bfe68090d4830707fc0c14ee38696427214bc391052d3b7e1c98efe90c717044314dd18b4e42ea15ec38d05793566142909e9a07169c8254c73811a4152625c02120b9312607b8ff697ef0fcc7714a37824a42da390c06520a11b5e11b82688c4713d47fa45138a02356208ac7211a0503c61668512800b03c40028c9a81e3050476f8e690ba600ac51b8c35001a06ac6b7400582823b7c311864f095618ec6c98ea70c6208040aa818101e2368c1bb80051ade06bc04b852317ee417a078c1411dbe188c32784ab0dae186c02882c901e2045461a46d782823b7c311864f0956019403586d71936368c26284c9210e369c31d8d93188f01041678377060d045670d8cc319de00bc04d85ca800b12ac7708e690ba604540028a37188d04562558ee10c46193c08a8c47835630d2157c203055d13ae2758b20988b3114624832f06560c9c6234c4598e6311419a8331189531166e88337188931ce6398dd2862f0c5c6cc50db886643662dd8474a18b16f486245498b26152475c4511840e144429350d78a022c9a130c2a704c143567678e2e9f3f10dc7cf4e818aea3a020c7c18f02a52ce621a8b38a1a7194c2f750d189022d8a44fc18d113d3b3e2838ece9de315d477850cf87824022130c58701ce0982866c507164d432e2bb8b6c98e731cc6ed42198b820862864c3b908e9306660c817e9faf2a74552850d15453926032804b011a3922006c141009e075401580650c3600342f085cd0b96136c113815c9407147427649a38b86394239fc4131fad107620e89a3132a1cfc20a8a0298ef0f9c66a462780d2189a63ac46f076d305e0228c1697d32fa463a8c7681fb039c07e50c78382054a862c2832187093c2b285a49ea711e47414d0189f23b3a28cc4f70a31275640c8419081a208a322c02d05de1914039498d931a266c17489d48a6b034c1f38f528a5b14d429685b699bf31fc6804cd5808a15041844be980da31d466a81d519bd2f9e57a831a90e3004c00b80da90d721c443582ed10d91c1e1268be68dd71bac5f480b1016a1c1a5f4c743015e) (ReplayFast.packedGroup 6 0x1c3c14184cb11da1d0c86086f28ecf1d9c39587af13523a1c4cd476794661d9c2688ecb148d1d9e3f78a331d0e134476587668ee309fc20e87ed0ee21f643d8c7b113551f663f68771087a10741de8da707521d7c3ec8a19219e29023b8c41d087a16f42d290c30aca162412885170ee23cec6d747ed95421ddc3f68a551d0e28c2550c41d087a16f42d290c30aca1624128877113951ec63d8899d219e1cb2147c13b051d29267658a48947f06cc416428f851e28fc4e684c5146a293e7658a94948b0e8c4fe4a3f850210ec50a8904942f28ac6d383b506f2038a4e2cea514d126ce77983251859269e4c088ba920b3f5c48249999c7228b24c0c981126e1a544e2869502761b4e36989a7133210144d946d38da63d1c2038a3e8da71b4c50b49c58502293c1478a45145a29441e0813b138a2a7c53d83a91b4e0ed428183d907b60b840538b1e949f0a3c8474a45851e2a3451689c513ef3d64528428f93ee0a3a515cd93034e0c8450ecc350652366a147c281051e159412890c50b7a068c75f49f78b7a0a040818ef4926f26044fb893708060a0c2de85a51f9228262af87c893ef26043948aa293d7011460b801901b5128e25184a1125b3f3412747299542271c39486d914f905e67748179120f24b412b48ed842a42fc887816b1f9e2b3246bc2eb104b0f642a784968e5316f41418729218a2edc2d285650b1209443e48771138d1f2614185bd0b4a15941288563218a0fa40628e51094a05340b1858105ea14223b8c04301b6006418f8d9b09a2069c18488248e5310cc3948a2b149e1dc471c472989960a0c2198b630e5223b44cc8a09143a289418987b9864233aa394c4cb0a2e13441418b6308de1ca43e489a70ea227dc522472987821ee44f588d701ce1ca47ac876491af235c7ac890693d733cc676852319c91ee60d187b904ad1f464f58a451bde26ea3d6c3c10f5a433c1ec82eb0e511eb63d68f950fa12d8e141903304562d062c58fae93ef0bac81f462993862a6c428862913ed00fe78d82fb0a0632347b4803f19be425c03f47638ece11fc3b147cf97ae3a7c7818c53028e011c16790311ee21f3a289c0810a2502fe78d8b63017e03345a04b1f82e62e2c58f42ff85fe05e4774824f01963fda207ce79081d3d567bd8594881f103c2cc4bd9887635225b9c4970a9e0f721e3cf1b05f6425c0bd8cde85ff05e4283825505fe15b47aa42ff82f20954854856d05fd06d61e381b4963f0a145b941fd850a2f642b48bae836b2c7c7298b1903fa06d2814d097222e41a25ecc5790a023a240b582171e3a032c04081ee970711ec24b8bd90aa90c0617d8b8482ef05e40bb8b83191a0c047f74ff785ee3fba7f8c54b04a1336666c88869fdb034c0618b4098c3029c63047e79e063ff462947718ee202c43f349d3944a274c34f8998920b145c6d74789842e140448247019bd606ba371c7010dc61e225b6c57916d905f60b9817c920b07a40f78deb208d121e5b184871e3505de75190b918ce15b40bb48f792122414483847f11ed3fae18f82d707d1152e2b7854a9f0b16ac7c24fbb81aa2dd2769c57f1fed05f67f5817c990f169c8144c798b7a3b4a636c067190d191e1e58fba8a6b0f8c29a427784ee31b2027c04f0c8d0846027821080e3008403841f1845631e20dbc1f1036d17de07d85f69e2713ec84d4425884a3fb223fc58308fd347668e8f4a904b3c4c61a46898b7e1a22212cff121da1094412469584fe44c434a492d808a2b320a6c27f1d12035c8878215029a24b282ac5012195414e17489d29f9f00f401b9055035d24b610a90bf04fe05ac44380d7125a020482a4fb7839607b20a6c16b0be605344964e318ca606723eac56f04921f52496c16b00c606ba185c04506151cc617582e90e61099613290a111cd0996262826491a339e4468407985d60ba4496404980f2012266ccfcf16f51e860b18171049a3362132c7a10b1a08ac0c6827104c910267db84089bd3063413247a19b1e37a44a28e310f421a548294e319c62414e2c98fb78826107c50647a1928a164c209841f0f42414c5064de99b1e1664209842b0ea925860628fbe927b05c40228256902315bc3eacfbb0a951e864b08de9082610943ea88111e2e24f22c0d1111f6e095a2a5c22f2222429c7f744238b26152c2c0870d11e6108c3d04a1d9412039c3a2441b850a3fbc20d496d84fe15bc1e6893b87963efa473c9450b29054e0c5815291cb28bc49d896d1e2e20ba20dd041002e3efa0bec0d5167a0fbc0be913482a706ec0a9440f91ce106c20788e492d7339c07c8c2a8b2f01dc2cb48e9926623a450e88271e2e25aa590cf4b02e2058c5904f4b849e095c0688fee96433d2c7f78250854b08b43328b210549442e117910aa26b05a46f94e0381aa323441883eb079a380a856c173215944ce17c822f222144c60b99044a25f037400044e183660f642a784e0a25b0b9c4f8512b8856107c3a051299fba036a893c3cd02c92ce659c88a6a24b05cc7a0416582ea059400e4487890a121c888512388ae29e2715ce2b1fb944861e88454a23f1f8c425806f13e144760878df8a23700dc1f7511181ae444288cd11707d60fa417a8ff4a22f0f2c6f98ff505fa0fc288ac56b09160b9418383e885cb0b941f55113885626b2888c0c500393e267c48984a21f))) (q (q (ReplayFast.packedGroup 6 0x7c4469804702d205340f8800311a6011c3f781630fb21bcc28482cf033a268a466c18d11991fbe1f382510ad23fbc3f789a305f21422469c1f111a625b41f448d383e2000c0b9843308de234c539824b0af2135446ac8d5062e2472469c173107713540cb88cc8007000c1278569107631942e088458a760b0241dc1f10006093c117825701ae053433286f3039215a434a857911a60f9c167913305ea431459f8509010e1d4c475883b15e2322241dc83b100a211441b8ec30f09234e00188d3125a07c23d8cc9711c509966078c0c800741bc13280030f61099613288d3119e27340f8869511a6233c3a9826505491d4e3a990e091ab194c0ce884e82d305a417c86f2829b07c434a814c91a707c434a8443000716440f882b300062602379cfef0de51ce61d183a90e71233e2de88ce8ea710a43a942a585660a944c041f184fe07c425181a703e109be1a6841a83e309bc2bc81f103f317045ce41f183f204bc13f826f03e2234c48389610a321352469c1f904fe25840f887b182e61352393c72717861c923b2cc9713211c866a480f919b5036e1818309059e13e400c848f01b613c20f8c1f9025e09fc13781f1049e199412b81af0aca2b3425e84b9007a08047b29004840313ec7ad41f1825e132c08a826f0912169c0f884c504fe05c40b1816b0e4208046c787b08e4312241818309059e151400c80db8386036c7e14201840204bc265844104de07e413f8c450ca612dc388cf65161908064d5826e83f309fc097826f043608540d190332216241c127866504ae14642b681c3159a005401e89a91366064426a90c5087a321c23789310e420c5c40c8991192e139c63d87110eca07e4100825d11a63d4c46a49b38436132c220891d188a26ae1de8c87077126a63298ae909e5269e1818ffd0a89266e64e89999a4e074c6b04993834625862de82c092af27944fe8a311fb229fa4a9cd43065a351a499c4fb20560d3484c49318a3a13ba492c8271b59245630584ee921f306c69c832d1a6d23b6022830884df09fc13788ed0b820b02476c21b04dd1eb650a8e0e8ecb346464581d31a750e6e60f8d55065a355a100cd8b1926360c6158d81011a12ac1cd41f983f208040ff8d688e530c8416f4281945a0b9c4fc426f850223b4819890f1f9209bc48782811f921ca23a8cfc90ea21d143d68764921f04ec476903304fe095c05382810da6040c862890e91db0acc11f828102e623b2137c423154507c613781f0921f24544cc8a508fd31fa44ab829d14c923b647589a687130e241ab428f8032005406d4281851e1644140811511d6099481c8f7c881f140c17b8ee685030a3c476813b05022bb420748ed82e60a3c475c59104ca1352466c22b1ebd230e4168ecb1091213e25d8be683e315e40f84827935e43c44db429f933e27044c8829f135d008601180210001208e19983291a091fee08182568ebf1bf420a8836854b0a3c001827f05491d0e284807f070518de31c862b064a18da331ce0100c6035c12b42a5854a069c251ce1b04ad0a9634a814d0ebe15e40dc874309460c8418d8ab709760f2c33180f115ea208c152824b0ef6296448d885b01ce31ea251c5c30372394423784a3186a366c284832906f2364a3a1c75f0b8606e472887fb094630d46d384d5065a1d0c6cd47fb8ebe170c0dc8e510d2a05343fd83170ca6208c1c18509098a0c82411c96d1ce20fba3fdc4a10fde142218bc31713663c1c61947ef87ce1dc617a8ff08ebf1a543b887538ebe109c20687528ebf1d7c20a8a408fdb36ac6d084dd1ab91f664b683e907d60bd4062854b8a963efa3e4c7c918660cac61747c9865e3c423b8c27f0d2a110c48284a90d2a1d0c6cd8771186a3a540d381a10356326c6928d491ade1ebe0a0800d20fd1dc619683291b4e364c1da82f512da152c4b083ea8e871a540a68bb70ca612dc25d8da31b5e13746af82a58af21d0c4b68571045a053a001c695050616f4001840314121692001c2a500061dc23cdcf3b13951dc6265851713963cec4d6828319e636c419083fb1b3d0a96141869508662edc3e440038b7a0a0c15290c50b4a2edc2c48517034e36bc0cb81a3186a28ac50b8d491ade000c3b3ce071b350a9615284cb0a2e0a0c26585bd05820c842658283034606ac12b83e71d361b64714447f938a2a02152ca570d2a0534265828306420a940e38b6308fe1de23a3c56d05bd1d0e2b6848b091a1bce888825088ff1bcc0738ce119d60c4c23f46f39186243c66b880088ff254c427428f851e3f5423f87b104fe1dc423f84410b861bcc48241f1a06a07c42c68fdc8de71314379858d1d651bce67786f30e86282c07388f08de71bcc3a347438e86039c52447439d96242a378ca1d1b2511fe265847f0ece0a0c5b185171e7633cc79d828309a223b42e486f10e86039c4d2892517fa203a3a1c7fb1f6a234a378c7270de237d439247118e3e2334073899288ff11fc3b346f39d961daa23fc4cb0a2e13441418b6311da172423f86f30e223b2c525471189a20f043888ecb20121e6a388c4d101ce33cc2868ecb15151bce3d7871088ff0a0c2e484cb16c61bcc3ec874301ce11fa3ecc5171e8633ca379c5c90de51c463a786f521821c423d7cecb0ec51d0e4988283099623b450390c110451c3e49981b3104d11fe23f88ea8de7) (ReplayFast.packedGroup 6 0x35c88881c707d23fcc7b7824b123a2c540f38ad907c61c5c2a543e38a9623644a2842b0b25092e2dd90c2838f06cc74480a7175e15a42b7876908660f9c237847108a243ec7288a3709f6239c1ab8c970ee61eda0d9c1b304a606cc3b480030af2031406b824b07d2071c1f1830710aa2ad416982cf033a070c2bd8f9711ce247437e88d91b12105451c8d848af742d427885b32191152e3e484879b8e31041968dbe87c744cc598424b8ade24ea0e3c2f50a9506ce3b48003080610cc0d9825714e605540b982e10b32236439a848683671da421984030006031406b83e307ce11bc73884710712114412588e7038e23640d98e8102e6131410e824f0cea06ba0d9c8e7123a128c32987b1070606cc37e424b8af239c400183890b6e182c5ce84f7043a2474478824b0ae215ec2c788eb0946164c46c48f1923a06bc26a84bd062d23ae2d3884e8e8b235c72d87448e23074c38848d5893a201a469c4d308851dce4978e3b13bd1da6001813c8c2f185c6204757834e311239dcc41065236fa38ace5b17862a5a37ec7730eae1c543b4873b1cbe1bf2461c36b07b52116771801c9077396c24e8f3d17860bb451248319cb62a5240dc9d510811fa60e189308787325c3db89d70786277a3ecc3df146906ce55181b3192e039c4ee47d59e9a1d723d6c34d0a8913ce24784f28ee31434545475d8e7236b23a1c85b0fe23b445004739950629ac22b8a588ddb1bb484e871483cf079c0f784fb18c51cd64f48ce68e57261c4ca471185d20bac40d447d85d20bac4e743898b5216bc2d3819d08fa0e22379c7e912251a566768d8704ba351a33ac22f03210a961528cae8ccb3c0422287d504a9185e6e383331b6d13862d48d1a8947128c0a6c14d06520ccc6de44a39b6a30ec1968db285073f4c41684210df909fe00c830883c738042514003850609fc0f1800304ae04d470042839c36078e0018139000613842de81350506078c21e80d516f6221c12885691ca219d409344e183c6000c09c843b0d2a110a0f1c1e3050616f475790c4899b03543b841e383c6000c13f8617099a129417b8f4a899b185c001813504fe04e43a9864b03c624f417084cd09aa23343ec8b21118e0b4416982cf09c205ac33286f305a60b4400c801b0af23cbc4d384b1045a42c2379c8eb0ef51996266800303c60b8413f813502721d4c30b84d5119a24f43ec88c716420b4416982cf09c2065c32585791ab6029c125845509623cbc4758139174e23ec4788e6d12011386325824f0aca095c332891d1642006c3ec84d5024a1c4428384f9038a23ac3798c89033613045d3850b118a244c27088f08e2315e45788f5b1f3e42c44758c890de7230c4294617800609fc0f184850942129426281e30006380c09a90331efe04e43a9864b0af22bc483a4485a1c60c0a160cc291afa0cb46bd41e38de6000c13f8d1d090a078c2d98173094d078e0018cf90272285432586f30e561bcc001827f1dd2347400a801b19f21c4409c8a15092a1cd40b985191dce0b040e281e3033630d46d38d251abe326c6a481d30c2d1cd6001827f0e2233e409c87ac8e57140c7284711800604e4379827f099a0ed428181731dcd198e6c786628de7000c09c800319f204d408a84cd09aa09fc466891d077a383a331c3b521fd14ee4e4898f074e26d2266c003026a133426986f2899b198c001853b0b820a0c2d284cd0abe15947d0825101aa0c0a29dc6630b82000c267871101aa20c429d83ea8e23000c26786630b8204d408a83030c964422331c663000604d4379828316f604e421e46f3800604e422146638b8209fc0018b7b026a04e420e864b108a3942001c27f000514ee2b383cb008e2b5418344b99dc206140f98d7e83f31cac38e83a70e4507c62b783cb222209520a6cc3d064a30fa001c1f10d2a198c2bc800303f20532243c49d0ed1053600185a703e21a542bc814d127a121c637853b0de63a8c819824f0cca095c2b78565045e44cc7fe84d509723e7c2d98f65123a169c0cd905708ea1d4c5d38b2912021b6448b44b989f6085458684b9035d1bce0f8814d090e14ec4b683eb029a24f40f88003090e05cc0b186f3059e25b426a81a30b4e15e412584b10e2114ee34a844307ce170c77a4487829a07c44c9825707ce4312152c337065a32b20b4c7390eba0e9439a414d83e205340b4824f0ade0fa434a8133088505a60a681f102e620ec26a896d07d207c434a8579088611bc539824b11a9053600185a703e2132c81e8993049e199412b90c50ade15b411780d708660ed437989611ba2038c0f181c306420b7c18b83511032209c4cd400383e2053400185c302d2093c12b8569045e035c4d186f3054a0bd48998f610a110a960018169049e15a44d188d3035e14ec28d8003029a05a40f88257049e234c0d7892d054a194c2b489a30a7639c42b783e9086615b42b284c109aa121c18b879b1322365464f83651b550a9649688d302d206bc00181f1049e15a44d1853b029a095c06b8e710ade0fa42198403045e1bcc33281c90ada1a5415982df0e860b6426282a50b3224da152c3830fda32544c88f4d05491ec61c187b0925b05a400181f1049e15bc23783e891a7000c2e190849047254c60e47ef81ea33aa0d9cc7f0f6e24bc41089df0366043c66942659816208c1324169a0de)) (q (ReplayFast.packedGroup 6 0xf6c6e6447d80f208c400184cb0a2e11f4464879b0e4e055426f4727979e15e412788191a6615bc2b2814f139628446b4447d819e000c118807909961c9c0aa847c8e4f095c05383cf0e230bac5b9417182e2385a0a8c23109a205444e0823109a201e40a88a93099629d4387c3a90a4a0f6e3b88a8e82a301e406d80cf0462000c0a884cb0a2e0f6c0aa816302e21bb423e88c90de7209c3cd8dce88fb2f0c5148ecb15310f6e03c800301b6033c0a8840304ae093c05380bd019608bc42283cf11ae0f6c72789a0879f239447941518462134403c80cf00060c0c0a88155079e134c26583b50a2e0f8c23e8a9314ea23a44f88fd9074e1e6c6e4447d88fa137e72d89c688fb12645e1847b14ee274c82e89f2879f08c42698231080601e40a88f4902aa1344067800308fa1bcc28b83cf152623a454587d10a1a447c65443cf8a2e11f41da8303079e1e6c4e38dc91b7611ec26f899088fb232440383cf893211ec24e88d720a5054611884d1019e0c0c03c800301b615e412b824f019615bc2b4821f0aca021c0a784d3076a1c3c26583e30e4e05445498a75075234b46e38ca31aca074c4ea4151876a1c441e7847d21ce274c5198151211a24d2393c5170f3620646998d6903a632a223ec71108320f3e540847d079e32847568db51d920d844f947119a5e32946b387111b6d1c3e118824f09a615a426880790af216747c843e387c62322379c4cb046101e606d80790ce31cd42a4c5a704ae093c065856f0aca15b42a440798462036c03c84cb0ce20c7c38786f28ce308c403c84cb064219c4387c1550462134c1da84cb09a2033c181868b0eae2702345c49d17863ce2338c48f003608c403c84d30996430c2d987e8879f19c423e8ead13c501e606d80790de6058c0b8904080f308c406d807909a2033c1818579091e1a2c26583210e1e0d441e782de8e1f0ed4201870f0216128a387c9cb136e209c742899080f3033c11884d10006232440384cb00f11bce12b824f017a032c7f3468b8b722e7233acfc1145910964a7890b151a08a433a428186a24482118c42502e205cc0b181550006033c06d891d0e1e236411882810d161bb677190408d171bcc54a888d14690a06212816304620724387800311b2033c0b9891d06061bb450a8db70502359a118c231084a05c40b180db0d1609bc39386228d171c3c00188d9019e08c4212817102c6036c393868a8e1f08c42648f7b019e43e2345c173060613242d3891d02c615e43118b9b0a72069c2514231800610940b9891d019e05c40b1815501b6239c46c868b154a0724387823104a202f442288310de508c646c821f04621d340bc470f86060ed44f28db51aca0a0614087450ec61c3a345c00311ce23642128173123a033c06d873506060ed437689571b8e36d43a2868a8e6b05c40b1826f0a8a1c9e24790408a8b070c2a245939fae145c7c58d68884b1c9c127822f0ada159410f85690ade036c12b80cb017a029c00180cf0e6a133c48e859311b21d440e48179084a21143798675142a3bda212c303010e1d8c6958ca11b6e10946b1476385ce0bac4f747518006236448e80cb017a188c2a48ffd152a1d1450a8db68e8b0ba417589d68b2713247bd88d10b251cd6393824f045e15b42b2821f0ad215bc06d8257019602f406780030af2239c46c87350af62a940e489cd0e8a103c82047358006236448e8735154a07240bc87450e9b211452786f28e8b0ed404389e51a5a371c6518d65084b074c21247358006247446c854906060ed40438a9512ae34b46e38ca31b6a10940ea852913191c9e3fd80da8dfb11541a8841a8ddb033c21d4675929e0544424417982f220b22c0c9e50a7515ee28c84f71ffa3e7a2a4c57904de13e47cf435584a6164c7638a2284a7152446b89d8819f000c06d80cf208a09440b1856f0462094c7d188d90b02191c1aa8f490e72344c6668ca702321fc21aac647206e0d5422a425381b6033c825825289d338f440444dd94b228d486787f0878725ac6c440db83c6036a0d9c79b1b15036e2e480db0ed206cc1288565078611c62dd85a48367036c0d9800308e213440b98907099e131428c88e70a2e23647eb81151b9911c60d9828f0006036c47683c309960c7c2388fd51b1111c64648fd50de10f0e00181b301b6045447388d91b11071e6e28d6709ba37320bcca2d02a224e206dc1b300061da42bc840301b62ebc0b58e8902f215bc2b48565159a241c0538015007a11bc23881e70b6e43ec22890b306b6239c0e384cb063e1d941f184a2838f0f0c37640db880606cc001876908de11c40e3825704a205540b1817302e215bc228807f0882132c26983210a3a13a417080db0cea235439a87510e8a15ea274c4d3099615e412b817302aa000c274854b062e19d6464879b0e5e27a467e44e9862e23244c8872713d23cdc63e836519e9124e47388d8838f06cc0e384d113d621c4001876908e2132c0c884d108de39c41c4857909d23c742a58383043a124c0d781710b3644a2274c76908e2132c2bc846f1ce20e242db84d300061344190831710e2064473883890af2087428481af02e2166c89484e90ec915ee3b1874c8a97169c49043e3900e01e64048479092e1a7c175807911ba0a9c4b341c7888206ce00187690af206cc5d7816b1d1215bc2b48565045e) (ReplayFast.packedGroup 6 0xed403c8b7b00063114464835506d605540a1436b818e10721aacc45104e372a14fc2cf00f22dec14f82ff80f2069c881429f859e05c416c8403076a132c03c8b7b06a2000c1f184a3053d0b6603c82cf02e2053c26a82cf091e08be1da8b7b098a247411787d70982031c0d08445188908be2b2824f087608ba0a7c079029e2c820fec16b1ab21e220a7c14f03fa0a9e265832083fb01e40a782cd16f60b5c0ae800311ce236422a825282e305cc28c415d85aa2c820a7c14f02ba06740fe84ff02e107f60ae814f00f207f415384cb0a2d0a9e26882a7127a1334184801b00320b4c2a2816b0fce31ac5eb42a795fa2c842478289a1621eb20fec003029e15e42e2854b0a3505760a7815d09a601e40a7815d0af207f45dd8569039d07f603c8003029e2c8447382cf16f623640ae84ff088a1b345e581718a5e39420aec07916420d3428d414f83fa134c0fe84d102ba01e40a78171177615bc2b68fa506060b7c144424b929a25dc1538902829f07f4268815d00f2053c5d7816b0496221c181414f83fa134403c814f127a0c0c06a8f80829f07f426884cb03c60ed40ae80790496053c1278c4502aa1a2c4e0424b8ade15b4125422f876a1214117424b85be2c820fec079025201e422181fd04950a06247862283fb438c267830303fa2472137cba707861c32125c00300f2110c87186cd076a25940f180030926121a0aec15d09a6132c28e415d80f205740638b21059e092c1db822e849701e459082cf16f610ea117c7571239057603c8b2102ba0b3c5bd8003083a25940fec1b30a620ed20d9c1e31889057603c8b21059e053e5bd843c829b28cc7a18a2e80f3172403c4143933e270424e8bc305da1e9206dc35105bd033e181866280f3036c0b88079175e15b406784cf098a1414774841b059e280c0b8816b05fe141484c8baf045e072a067c0db00f205ac8228003019e134c0ae81fd0496145c0a781430366000c744814304de03fc0a186d3077a0c840a68ec91446106453a426f81fe0ef4190848684af0bac0cc414f80f22ebc067814f0ad2167487d424b8996033a0fec0db02e201e40a78507175e033c269856d04de132c5014199900e3ab4404414f81b601e40b580cf02ba2ebc1178171029e066486185b3039642620ccc0db21fa01e20aec4390495053e06d817100f205ac27d9099175e15b482280cf0836132c6f584d300060c0c1da8143029e1474276835105aa0574580886e82bb31144138d311b8236e46e7866f1aa5053e27d8baf0ad216747284143900e39bc46488df1011033e06d807902d64114067817108363b8c4738a951d12029c48e8a3505d60daa067c14f00f2036c0fe80791d12029c06d816b208a000c181891d02a2033c47381d309aa2ebc11785650ad215bc744816b02e203cc2bc823f095205740a18d2a82bb42dc0f34143839a02040e58ca11ac600ac0a1815d0c22173473485d51d262b746a781991875033e00180db00f205ac8228e89175e05c427d841b09aa095c27d80a7123a0544181856d0ade033c58682d503560ee42514257a16e07ba067c3031266033a0a7c0791d12029c06d816b208a2ebc1178171029e1bb448e82570006054212bc8e704a710ec50a87391b9505464038e6f04a63bda0a7c0db00f205ac8228baf045e3a240018171029e239c28988d9060624741da815103a71d143b18a2082a336d40818956829f01e40b584fb029e085c4aa81ef09922c04380414f80f213ec5d785690006171472840cf85b20b7a03cc0cf09a6133c06780790006036c2bc814f1e3a0ecc33884ff0b5206744738b1311b21e04310414f8006036c0b8807902a20a0448e8303010e0f6c473825711b21d1465083550e8a2f042bc824f1a5615bc10f8565029e05e46b181d31d96214a1edc079019e15e485a42818992033a12bc8e711b21092067c0db02e2033c12b8173081e106a12bc0db00f2033c33881510006095c14084390496055414e83db137226ec4948813218226f21edc8f712f62a3c4a88f1710950a7672d849d0932271c175847914490a0600188e71fae216c55289fb1305095e265800301b6033c14088e700f22364212815111ce236448e825702aa396c4fb8a2c84af095c12780a7043e1c440bc428182e209bc244854902c61512067c0db000605c42bc80cf09a205cc12b824f017a15bc2b485650ada08bc2bd88e7039223642628592819f036c03c8171019e0f6c21c824b02c60a742dd8579172a0a04284429d8006201c48687e312a20a7453043db819e2a5473c890c86ab055441d42818502106a118c8c31469033e067823100f20d5412581550d150d5626a80cf81b601e40a88003019e132c47388d9123a1d145a18257049e029c10f8b7302f108c606d807902a2100c21c8231019e1352118c91d11ce1d14764867482a310d485e40cf81b6033c85e84cb123a08c40aa815106aa107c69a849c8463000c06784cb123a036c85e817104ae093c053856f0dfa08c41aa841f1a6a0dae1b583dc86ab23cc73c8a3484a7236420f8fd084630c0c48e835511b21d146db40cf81b601e421c891d086a100c067815502a3094c3a2849c819f036c03c8439123a10d42018257014e0d543a287d880f308c4269823109a211f44e080cf0462134403c847d1526000c40381510996145c53a88e90832))))) (q (q (q (ReplayFast.packedGroup 6 0x2c20a8c079050e0a1422080b0829f02c403c81a500060a1c142824908820f9c0a7891d11ce23643108151096612ec80e414f80f20a1403880b1050e069422083e7018a035c12485ab1e62407425d88e7123a11bc0a74151819e33d4604832919ed053e13280cf94b20a743bd40b180f2067c0d281a900060a1c14280cf1d2205445bf891d0162053a0a8cb7f04aa087c0a8815320a217ca0a9c91d0162239c0ae41518ada15942b7891d016212a42bc84f902a607bc03d8fef02d63cbc25b815082d741dc7b7816a82a713e448e80b10c423e7c48e80b102a61cfc14041539aa235d469781f3028206140068ca506e6311c30b40cf80f206940388285050e000c1248199019e247412988e711b205e400d8ab502a505e600180cf00f20a1c1428071034a09240d4819904a605e447388d90c422a8c751891d01ae15e4427815107ca3ff43bd84b1216e071c0e58e96838f07240e38bf90ebd05e688a891d02f2006c55a88e711b2054a0bcc5a70af207c4888817909620b3c16c4253923a035c751857911ce23643108f3104de006c129831b053e0542129c62102a60f942b884bb051e121a0a9c31b02a1033e0018079050e0a140d481a5033e066406b8ea304923cc40a98253156a431c067425391ce16ac2548579047e07c40bc884f096224741dc8252853b039c48d4253962a0a3c1294153800601e4143828500e206a40d2819f0492066447380d71d463cc42d584a90af208fc137801b02a6431c06783e5115a12c425d89cd0b560a7414fc3791c190a761478e7104a50a3e3bd841514b109be0f88ff322210666137891d016206640a8828f06350a06141818b0eee2fd438c426f84920a820c5c421146901c603c81ad00e1033e03c87a116fe15e40bc818b04dd01c603c828700060a140d481a5033e033c14085c90d9a111432585c5123a04f408b8e5111ce23646a88d751a5e31040388ca506fa0dfc30b4281827a2cf433290e284df16ac1f485630a3642ea067c079050e0a141da826f0d9a111418180cf0b32255c0e98dd484df01e4143828504de01e40018285027909be22190e284af33745f4866719c5094e48782c10736050425c861b0b9a094c01585e884a70a94600424f97360c8c117c01b050107f659f8fe083c71c7c8838724836739bc12b880683330a3c476417d91ce216c4738aa312be260c78b891a82f3035c81d415182f2054439d41799b6630ec1978db682d70454243415d95462a54765817882a30cd41938c3c829f0c0c0a7891c81631db473780b102a1053e0a78441022a36da0a7c1d3029e44ac211414f8e620ba42158e790b32238a058c0b10e2d050e1a58454822304940f740c791ce246a03cc0c7025a01e2063c5c900f22c8406384d30992133c473811105c22a547568a9c8223031c0cc84ff00f2006c0a1814f02ba07244738111099e134c48e84c90af22dec54a816b146a0bac5e0853907020b546d984a302fa12ac0d08d4e82d736ec6b482eb02d5066603c80c70286053c0ae88e7099e134c48e84c903320c0c66c8a948333239c5bd8a950e8a3ab40becec9152d057600a8019003613d40e18914828713240fe41118006134c24940c78222053c7978143018e0bdc0ae814f02223cbc03c80c70286133417081991b161e6c0a6849d11ae05541b5416b945a28fc49c40c780f204440a78f2f028605f426880c702bb2a4c53a870f1381031e0cc8d81018e0b5c03c815d029e050c0888f2f16f6066400d816b000611541e782eb0de5031e03c8b7b0332031c14f824f1776069c0cb843d083a09ba063c14f02860444797819906960ef40a780790de62dec25181a7018e10f40d941998286000c47388d909a2078c170819883c7000c03c88e711b22324268880702862dec12b8e6e82d705ac7db41438222131403c8003029e3cbc47384cb123a23640a1815d059a2bf45bd8a15087642c454a81c71b6e0bac5164143800601e40a781111e5e239c26588d9123a17142bc8143099a0b3c0ce8e511bf60de48588aa5142a10ec0e38dc7075229ea0a1c4cb0916005400d8b7b02860b7c1e882528287132c1a58252822301e408882cd16f60c84166800309960ed450a843b123a239c46c89571b8d04460f1819d0286053c03c8579045e05f426881110606121406a859d1d123e42088c14300f2053c117817d09a20ed40f18b7b053e2ebc127811102aa069c622829c853f15bc3a3411180f2053c0a1822f02fa16745bd84d1076a000c00d8579039214245ca83e302220bfc2514111876a1e6c16e8dc91b7635a44cf89c102220d7c491880a82fb000c47388d909aa3f5c0be90ad088a1b346e6422f8996122c11784c506060a7c0cb888685bb23241ed41e3876a053c16e84cb00f20b3c5bd814300060d546ac81e3083a10f462288c90f3637321aac3b5029e0b7426584d100f20b3c5bd833d0286006c0e4835507860f6c25181a7018e06ca1edc79b133e27047298dbb05da262a1e1c07916f6000c38d88c9188a06ac0d3905f06d632221aac2dd09a2050c28485790b3a2e541ab429d853a270216ec2cf05ba01e40a781430006239c46c83b5045e3f5c6e18dc91b760c9429d41438036053c247814305b313b427984fb03850a7e11784c1090a15945dd844282870b6426582cf02e20d4403c829f0286069c06381e28287) (q (ReplayFast.packedGroup 6 0x15ac75e8df289173f8c76e4487860628f450289a51fb2276a242c9b1062629b223ec0c905f64182212cb9b063e0b5c22a42a58b160f8a0bac4c509060bec05f8f7702ea37cc66f82a51fe9108e12a909f224e41a20b2c2cd02c9107e54986d91381106e3f188b3016a288a20bce8d1fc21f8c05787e312a238ec530440f877e029c805440b905a02d43c243e38b761a72078cfe301e10f767c1887687b704ac03883d11e6a04ac63c84d3077a0d6c86e826303363d9213bc23304ed0f467f1864682c308d40b043cf8eaa1cbc7ac874887872e141e488a1018621121cdc1e31d59036e5c280d30186182c06d436b84aa3f9417e80d307e10d563298ab7070d0a1e038836b131a0a1c23c83010e5612641aa839b101e20347d9880a87370564104886686d70ed424a830300e220541908757188a417c0d5836b1d5a206c77c86d111510dae65588d71d5a20a21aac95913210c061158fb0850f12543d282ed050d0bfe2c08a7f148a27220b0c16120050bde0628a9c85bf3b2424e8ead11760564426404985fa01220bfc04302fd0b7644882d991ae21e2160c53d07090ade2d390f4831f01dc0c742ad8356069c5eb42a585ea0d3439442a39cde360a14ec097012630ca124c24917b50a6e1a78874851f071c5254289838e0a240f08a4a84e308e4138428980e20a2414d828f03c221f214dc07105123ac414d829d14b602d44ec429d90f62ccc43e429b8f16283c3da428980e20a247588a5b05c2029c3018eb105da3f2a147ceb114b63c342cc42899ec61652143c2e9132d0a1639b874105ce1c920f1c73103c50a061f582e507d2413c06c42718922431a137c2fb207505f6246817c84cb15dc2a54257891e1eb212ac3cb1fe5052e0618534809f01c40a5402f805e013a129cfa5167106de04981b6849f3b247568a9884930ca45e941999e2603440cc8015170a405c1a98c5c846306fc151422b85da0ba44cf4229847a1c120fccffd2241076e64185fb0a1640920ebc1d7082e104c39741d7a2261d520e4c62912fd071e2628abc82e73c8c0b989b6831f034c093417d846a063a0b9c413148505c66d68d9b1b4e30d4196882682c7319c7f6901a82bb0ea40a8c9b7074a279a0a7c1bf1dad050e7628adc81af250c46483131011034678980412155033e40e83131015032e0e98d9281830ed46d340bd867a2b0201fc301007d01e641b806f13b901c60ae8079119a01c203cc07100f2162c143822880f317240658079017a053c0018071214209c40ed90e5224a3d0405380d1018205540b1817d019e035c3668b2104620f440a140d789fe3d04115827116da065c2af8268819f3f5c067895b10ae2a445fe8a9e819f071c7eb80cf1f162f0c0a840cf929e21240eb8a8c8197092405e40c59922273205ec14f017a05c40aa81730e2a2a5205ec07900e242840a781c9018a033c05e80cb0c160a2420d40c580f201c485080c501ae05f40b18f40838f25f44bc407983f205740a78079045644948728f41014e05545a081c683f307e4124c15d17be01c2116ca0b144e0c4c4ce41f982ba01e40fc858b045308ac134819702e107e60a7815d00f242840fc81c883a7074c87441c7838e2a520fcc0a70e8507c60c487e88393057471a8078838f071c24d854f08f20f7451340db81b600720e3cbc313e906ce41689d700de1f020cccf13007a42aa0c2c16903f1036e1e880da82fb182c144801c82f3104c51d414f80e208ac0a78abd0b1a37a20b8cf4100e105761388070829f09c447340b187663bea038c071099e000c05885c900e201e414388d9050a1c5c264891d085613a2058c0b100e201e40ae8501029d057603880b10b7e000c2e48079050e44140be414f855a2db2058c079050e172405888e700e205740b881b112aa3e2a058c079050e17240a78071016225540d88003130605c64af8ded1235053e03c828508521662058c079050e000c2e48071016224742648f5511b2053c54a869f153902c603c8285050e1d4c00185c900f20a1c48e817101622364038824f0b4e05e400185c900f20a1c48e8071050a15e40d98445035a14e4243417180f20a1c48e80b1050a05c421480710b9202c412780030b4e13a40bcc07100f215e40d281ad0a7205e4408825482f3121c83184a282e31b347be4153a25a27020a7c2b912d102c6264807180f20a1c4738aa5000601e414380b111ce054c038817302fa14140a741538162239c03c828702a62a7455184fd02d706c47ba415d8006239c03c82871305054e2628070816301e4143816b0006054c03c81a9050e057446c895f1306246c1148bf510b602c40d8829a82d72a940aec071098a3d520a9c07102e205cc5bf8045045a070417084c500f20a1c1428f5502ba3ff400e82f905a228d422a815282bb0b8406280a31c4a28d45ae815399fe3ffa0a8cf99152d053e4af8983056e246a067ca590ef628d420584dd0ef501c603c828700e21352058c4fb212901c603c81ad016204b403840b180f206940cf814f02a202c428d8e3f04aa15942b6816a8163000c03c81a5029e2dfc143815311b218840a8891d0162067c0d484a9050a15e426b8e3f05c20f840ae8179096a033c27d81ef00da2a947b68a00819f236474e9059019e095a0bcc1790aca09520bcc48902d72adc260415d8c8e0bf47f44153a096) (ReplayFast.packedGroup 6 0x2dac775402d81ee3074390802d1a8e11bc5b48b6b0a7200b41de8d4681ef00b46a380f301ee051623788d3077903de6a480f3202232dc07b8cda81b3037406c80a307d104fe29c83b4805b00b40798e95028a00b40798e95005a0e7c55b813f196e194c73885ef146d04fe60e80f519b500b60168d41156e04fc0a2ccdb1a960e7c6a1882307f626b209fc02d1a8203cc136403981221eec039402d991602440798365005a0c941998d43183a069c03181ab1a32005469e81d500ea2ba42f28d4d0c6607dc851402d991600b401c8205183a012c1b2809100ca0e3c29585dd0bae196c1d78d3f028a149a01cc02d183a34f4645841f06ca178c32a8659027e01d414b81cd03a234646a68d3b028e13ac0e28d4509ae4292016cc8b08fe005401c8d1906ca00b404880f3035634f403a85e30bce190432d82971a9a2ba46a1838d0cae43cc1d68d4907a6118421e447f81e6018a1c7c38f1a9511c61b28644885301c406e4425888e3b5220fc5d71895102e2d18d7a87bb419c71743db8dc61c7c3d480af10d90f0e19b86aa871304b426784b300fa15d426885c51bf60ef41c440bd836202f4227430991ce1c22159cb01026e3a52143c5171bd624c213fc4a5060505760ae87fc84ef0f9c7fd423787c20c22116c07102760302109c40b0fed053e2ca857f1359034628284830d1a06fc28c814f18b603420fcc27b05490086196802083e316542be89c283cf05ec0b3801c81d3026c0744021804201620e4c05100d60e4c74741c383e63c620dbcc31186e1124608418d91ce1ce20c4c50d203d05fe1c5835f032503ee07d8adc82e317fc73083fb07321e44336415da1be32020a5c5ab033a0cf431080d70d410446665888f01f603dc60440f1938208ac4c840db802209fa069c58b08e1032e078831e8187297465c400d83e60032052c72f0ede0c4c3aa404984c601242c884430852068461a81971a4a00940cd8d6f0126063426a8bb503120acc08b814b014a33542a0831f0de2016c2ea85e109b6326c7c68539014611440b840a581a6030c1b5903b1c0e07e41db81708093012406080a50342134c2218753042e35bc0e6875d0a42063461a809304ee04f42cb84251b1207d410786310bae032c66a8d930de2009c02d40cb83121dd459f40a58342012426980c10ea6110c3ae818d0312029406d83030195036e1e48e4908a902963a98443084a366c09e836b045a0294661817f19aa34943788817137d02961ee870306261cf2024c049014a063426a858b018206840cd8197027a036c0ae843d0b4a16cc088415d818202940d0819b027a036c0c480d31be61144060818d09aa02940d0819b032e04f406d858b0ae6062406180d3003a37cc1da818d146e0c840f3823315a2230418b84a281b7036c21e841d029709dc6b740db9e6a0ed40a58f37198a209c0ae847e814b03040cd819717ae04f2024c0a5076a03040c681a1009210f420e82870606369c2438d931c1e06147c486b310d502960c680c10342066c0cb8049087a10746b7813d064209dc2a08cd50de220647fc90011ef237fa024c18d09aa162c0cb81a10aee0624052856f1be63e3c15980d300920f240a583b51f0e0c5c4138cc48093034c02440a5831a13540c480c101b6138c23b82b31c5e123c05280d305ca0fbc20182e10969052e1da81851fc236a206dc3c31e6a06342bb84d50b16030415980db046e145c1da818903860684251814b014e034c00e81b7062e2e6c57a8b53042506de7038c770f9205c20a5c57709aa142453783ea81b706240c684d50b160c840a580db0ac20b840f885b30b4a100c20f8ead0391052e0c481c3031a0c841da84d50b16065c0cd81a107b6034c061860b03e216cc2d28c7702960c5c2738827186e35c46b08d27036e36c21edcf8707dd0f0e0c481c3031a13542c58197034215dc15988a1097208dc00e8c5905ea0f0c17a8517024a0ef419083da846f08dc71644b9831a13540c4836b0b3a099225ac497083f107c4ba8a711e4220fa159c0c10279084e45d8e8d1b49030610981c704ea084c15989270182134425a8441022a04e406e870919850306268827508861d4c26284cf01821d745ae890485670acc25c812b01b912e625a818d157912d6109813309a209d422187530846133c060c2ff01810ace10984d104ea0acc220811519861664268812b0e1112ce10a816f17ad0ace0cd8275042643ac0c684d104ea110c3a98b890fa900360068f18855f2af47eb427799de30d412c8d5b19862f8404d8e4c842704cc109421b84ea227c638421384ee0abc13a875308863a5464d889f09aa148410d8d6f011e084c0268cee855f09dc3a9844304ea30d4025889f09aa148410d8d6f0126084e6b782b304b236240fa8213064236b431686331b3618d470f8399055e368c7218daf0a3e357a13bc13304ed128e28b879b104e36c224cc06304da446a13bc27504ee105e0d0826284ef12cc13a827704c50f6e18b88190f36209c4cc8c9e84ef09dc13a812b18f238cc21e84d309960acc6ff81970336128c28b83db077a02141908b3f191e1264413831705c20b7c20b44999b4a1262259c27504c609d4719843d09460f6c79a83568947134c2658275033614747b2827718f237fc2b084ee893335c46b0861d1a4d05f60dd817c89270fa417c8ff4891b))) (q (q (ReplayFast.packedGroup 6 0x336a014cd49183a00a41db8019196e008c016835d06e60dbc6458d41066a0c5401bc1191a1500a66a48019196e3074011802d00ae174c73080291a822fdc01e402997e230740148d19005a14842a183b30a6234f46a6809303ee41ac2ed86330fba083c64581cd1c8900a62528047003200a41818ab51be611bc1f5402996d22dac14f4021811a3c12005c019196e032400580391a8e006465b8029005a00846a4803702d200ec60e831518e619ac1ae85d5039a396405c80b707a608fc048817f043a0c0c0e384d105fe04ec3964091894a117a01dc0370ca600ea039c2cf0526388a01dcd470042352401b8169003232dc014802d1a8600ec05c85fd0cc2352c1f98463085900ee039835d001600ec01b82cf07a60c12039cd471a860e340108d49006e05a40488019196e00a401680730bc6179c2fc865b01723d5c1d64169865600f63298d42806f00846a4800b1a8e024400c8cb7005200b46a2836100e6178c2f385f90cb602e401b8c1d007a0cac20c8d431c2606ac3028d3d0a46353201ec00b005a006465b80291a8e35246a28361006e307401d83d3012201cc2f3865b071601b41d68405161e350c166853e806f0cdc18a40219a8e024400c8cb7005200b401b8c1d004235144658bec804300dc60e8d4701220064036802d0ca6350c01085d30bfe352c3368cda806f1934005c0391a8e006465b802900da00b46a0868f0d3630742f185f900160c941988d431a9205c432980b907060f4c01b810b02d1002e6a38d410d36178c2fc802d0d1e307400c8cb7005200f46a4800b07a605c405b81931a8600dc085843c83271a6c2f186411d16177c1b2806500a20b1431d82f10b8e055c5e14171803232dc064c09d1a15002e34d85e30bf202440148471001602e201ec69b0bc617e404883d7155a002c2384039807235242908d470122006465b8029019235141b0838b00e6179c32d803d0761032606484c91735032601c8d470192350a01cc1710a42351c0488019196e00a403680391a86194c6a28361071601cc2ef85e70ca2196c1d8864d0ca635146a3802d1a820e0c1a38d4b08ae042c39940398a42351c00c8cb700520e340c98d4106ca0c9401c41938c9a05c66a38019196e00a40168c1d032631cc18a85d306c235143298d431a9600b40b88cda8327351c0168c1d0d1e350455b882282ff307468c802d17ca34f20b2c36f18e9051e00c8cb7023202742e985cf0225046e00c8cb71a16046460e808d005a350434785f71a8e31d46a440f789920c82070c2cf0076185206fc4471c09028e00c8cb7013a0e6401683f308ba111c7028d4101432fdc3248aac806f2adc01b8d4108c2351c23f8c1d02160a9c2204045a02a06540bf40379a82351c2308037008a04dc6a08d471a920cc400c8cb707ae194c6a2835f052e2612022cd411a8e35241988019196e0f5c016871e806f11fc60e40279a920cc400c8cb707ae00b409b871e8033336c01380a3014200640a380f71a85009e0a38d43023635040228d490902009c19a8c1d006e01c407083e907960c6a013cd4b1a1601146a48481004e118401683f51312182470c86610bb210b41e980df023635042408027005a2dac80a8c731a8e322c2398e47216e43ec83c4147808a107a08dc11b156e350c02281471a91046e55b8d43008a0f0c6a440df983a03fc21440c9875e3522022c16501be03246a0804507ce0b34463900d0a060d52064c027063a05948578c1d01920e2c1c740df804e12045b48b6b1c8e42dc28380df1e2a351a06fc481216e391c0b2839f01be0f9c86940df873e120485b8e4702ca434c24081650236037a0b2c027215e30742308d430326351c411838d012a03246a083e709060d741d681650cb1120e0648d41012a12040138461005a2c548068c8b059e31cc6a285dd06c21c4a0c9c46f004d0326240802708c200b40649015032a064a240c12d004d10c66a681f71a790c762378d46862b31cc0468ae281d739842ff8315001603aa0b2cc1d005a247a064c35d06ca42dc6454027804e05946a58d490192350470d8c1d19b60cd41fa89ac819303246a1831d083f35246a583f3135a0f0e197841e863b009c0b2c10308790326022802716d22dac46380c901be381c2408fdd0b1228545ec411b8146028416680f796d22dac18e40df80e23b02064c0c9004e0114463849f059a2da45b58fdd09760c7a064c027008a231c1668d1d060a037c0818e1b02ca181468c8d4906ba307401284cf098a0ef45cd8d4b1a8e378c23183c2804f029c01683d301ee351c0138d4919b610c470d8c1d09061c8c06487ab090e10b432e863f0bfe176482d8c730235121e1fa8d4a890703dc6a38027007a352223fc02d202a177432d817f071d10c619b841f9c3630721d7c32b028d0a5e43f8382807b118c6a54027804e0d7401e402781ee351c1f38d41052e0f4c01683af020a009a1d7c0f71a8e0f9c6a0829707a600b48088027983a009c80a85d50c2643cc1778d43058e0e3e3298d44852f0ccc8578c1c807b0f9c6a080f71a8e0f4c016803d1a8642bc3298c1d1a8a0ccc013901506be0b1c14b403d87ce350407b8d47064a040c01e42979dda175201ec02d16d61c74221818506ca322c01e8b930105097e817843083a30cbc1fb825f18e507161938147935a0fcc6a540f796d2) (ReplayFast.packedGroup 6 0x15940538251119e032406c888b019a101c26888d711610366064802d119e036409a87e5016a28a206cc0c9005a233c3b780b31451033601685bd0b4a029c2b188cf019a0fac50340cd8b7a16942b280a704a2233c0168895016a02cc3e381350e9d00b62de80cd005a1694053856307d62832066c5bd09a600b405385a50ac6033406c83eb1436267c519908d145e38dc5ae8a1281b3134401680e101b2267a070c0a70b7a233c2d28563019a2e241f68e0701c20c4c413892507ee33c2070cd9b1b3a0fd467540d994461a7c4ec40cd814e16f42d2856307d604e42b2825102761b2a016c0cd016a02cc01687cd026a1d52016c3d3019a02cc05a85bd0b4a1594053825109a2036409a802c81b30f4c3d98f59083503362de85a50aca029c128889d09a221e47ac88b2819316f42d28563014e0faa05dc8e703c2071c05d4027a05211f401340bb8812075c2018a5314963b2472d82e102aa0fc413980a714b62272013c255007e0bec28180cd1746009a05cc071117902de023804e816302cc357409d8b1609ec26880490b5a1692021c2fb007e427c021809c80f313ec03c40a384f602860388048813b03641f8409b85a208da04cc4ff013100960128ed8813316fc05840919382020e2688082811b053c4e64083939a13140f8408184ea2c7203cceb905d211dc0ed40739982168c668405d8b46308a02cc6ad07e1011603c87ca807b1fdc41682130d5d00ee1ed86eb06261b9a01cce6b1dde0b9c4d64035806a0f7201bc1ef209201ec0dd801c806b114c14d8071015900c6038885c805b0f3c3b540298e1244ba013c07f1ed100668108c38801703cc20e4009801600246a5400b806a351c005831b05ae0c840188d410052307400c83351a9211bc1de83ef004d002600c8cb700523074011802d00ba00246a280370062350416385d30ca20e546854037806a351c005831b002a00c46a080091a8a2da45b5835d06c600f46454035801235140188d41005230740168333202a01142e98651068e43c46a54031956e002a014c0351a92002c0188cdb090e006465b809b001235140148d47071601ac01686050356353469e81f7012e07ea018c019196e350401880091a8a0b1c0148d4706be00d46a483d706620bbc3218299005a00dc4c2838319b6026c0408aac806f00d400c83f0806b00a400c8cb702163a5401b8c8a805300ec0058ab719b635246a08b6916d6069c68c802904d6322a014c019196e026c02680091a8a0b1c018806b006a172c3008028806b00246a282c706c6006465b83d7006200e4179809b005a055c05d80350be900e600c8cb70c7a00d62ff80299892352a005c00b001235146a180290c02083476f8d4b0892342a014cd4319b6006465b809b00e5002e00c8cb719b6026c0048d451a860e4c016835d001635041b18c8b006a3a640148d4a806b006465b809b001235141c9802d006a2c0470881171a920c9c1fb8aad01d617d2005ccdb0106351c1ae8d4300b2322c0468c1d0016023c01c400b811a30743268d4907ee006465b809b001235141c9806b005a07ec00583b8811b00246a2802d18ea07446a4405999b6020c6a3835d001235146a18393003232dc0168b6916d6023469e8091183a008c04980591a9211bc09f4059865e0fdc02c80eb0ba50246159813e811b01044a5853d1c1a0ed2041c35d001235141b0835f1916350458a81171a16006465b809b0012351404186011cce044c2248d4a8107006465b809b1a8601ce01680728103045c444403d807a38741db403d86fa31a40414027898e10ea005c5430a6210c2004c0270016322c004837318e900266a380090079015e223835a8013336c0b8802d0012350402b8c1d202a174c2ff80738cda352a02bc00b1916009c01a8e10801700240138019196e342c08c800b0076015c3298e9880af00640138009196e342c08c800b007630746a08031005a0c541ae811a8077042c0a24039835634f2014c66d07f618243278ac88013006465b8009191600dc0b28026801301041bb8e45059e009c5b58305188e33ec0048d4708da0eda004c3771c8a010404082cf060a311c24a83d3003232dc0148c1d0046045c3298d43039a00b4196809500b2175472c85cd0172026400481e702be3462014c64d004f006401d8c8b005200d402b80271a820ddc03940278072045c02b82d51a16352c00c8cb7013a00ec6458d49005a0b841eb8aad07e217d42e78113088e0d4c1b98d4708c6009c50d40398076322c01480351a96352400c8cb7005a02041b983771a8e3504198846307ae00e421683f519b500e600c8cb70072197202bc03b191600a401a8d4b1a92006465b8d4307e6015c040835d06e60ddc6a38d41057a41ec81640579a9635246a183f30052006465b8d0b013a00b408b80a11a8203846a38169135900a66a58d0b0076322c6a4833d16d22dac60e802900ae024c6a38d3d06e6194c6a1832f011a045c051853d077502361f98019196e00b483b82891a820f5c12f8bf68023004411d8b2500fd015e60e8095005100ee6a48019196e00b401d8c1d011a194c6a1832f18e6342c08c85f7028e002c06f8d408077194c00c80571a82038401d40579a8607146a4403b803232dc01bc037001500a66a48d45003232dc60e8023005a00a46a3833700b2174c01cc5ff1892)) (q (ReplayFast.packedGroup 6 0x6262b9818c828b16c42b985770b6a15e40a240f189522aec0048b4f012a0cb476d8bab0ba612dc7348ee117790346547850d152503065428771150d02c60d485750aee16d455d8543176201e4199832d17522eac1818b9b0f2e0e12048cbb1065a2eaa046c071018101e60e080791385020e1da8daa80f3024403c89c7038a02c404684d30312272a03cc1c5038e2b440388879010627040e2892b04463ab412182e1014e03445ba807901e103460388879011a1ecc0688e650e5e267c21b83f0838f236c03888790442161404189c11d5a2f1473a82e107aa0efc05383ef133d071604189c1038a01c443c40b180e221e404880b11f3a2062058c507011a16bc5c980b1076a272c27d8991136e0e9c4d681c71e9e1cba0e3c9cb011a0a4426585171e7636aa058c08d0a0e071c807872f132207e405841c78a0e264404681c7086610e439788db1f26267a0e3c1c708f6236c0e8822b092d074611089ad0b0e2e0a058c99f045602c20e3c4fb138d07164a388188383132c04641678376059c84c41bd84f601220cac2390381064e21d80bf0885063e05d88e682ff0a347dc417d84fa1b5a0b9c3cb0c190586246816702f902ee2cc840900e216542bf889d02fe20e42cc80bb0806075c0b981370512058488c417f8b2a15fc1b4828e823f047c792406580ca39da012c065004900be032802e82f30194108417180ca2e02090c0650569047e03285ca82270194747400f80ca003a071c0651c9503463d980af04863adc10f8b25125502f608780bd16550336246849307d5028e219802c80f3051c1f7405980b226ba02ec05d185101660718a6b01a2038c53584cb00f2038c53580a311fa403c52f811314d2016436c407994c6028c0718a6b052201c445280590442047c4b98079142610dc51d83131b36398c066411f81c629ac051802d086e28ec7ac8a128227038c2698a6a8147028c53580e380b21662051c7591476028c50983c101c625cc01684cb087a298c2c1831300b21004073822d11f9038e509807901a3134453040a38146034452f8a3b00e21d6414684cb1f72298c534908d0752299c06088fd01ce40f41da8cec8147028c7d640d18866044a051c97301c610cc52f80d109a2132c0518a630b4e423453340d18866297c1d489730eb2148451d857311fa039c130894901a23bfc2d083bd19d903460688a5e81c714840388a3b0ae61d6402c8113013a23f407180e704c2252477f859f19dd044e2658fc51476298c189875900b223f4073811281c7297c53480d180b222ac4f0405980b229840bc8f3280b301643ac841514750166068805911f903460bc8a6b201e297c2068a3a80b309640688071114a100c0168973099601e45318a131d5a0b8402c40d191ce29aa03cc07914d62ccc51d407989a601c403c8a6b07a6229406883691d6a20f40aa8eb105da1e3c4f0407980f201c4452407994d226bc175849d02aa056441e811f01c62784765807914cd047e75487d281c72f5c1028b8d14be340c7658a6681a3284c3e988a5016a296c53540898e0e0934557406ba112126a034c0a716e9019603285950afe1b12033c0d102aa090410f8b2480cb047c34286e101c6048403386a70d22019403484d3166e1b72033c067031e05fa033c18f011205c42d58fa100d6019c0328069190a06fc1ad82cf02d101ae1c4887500d505c62d58170831f063c1c4808918da0d3c035c06b00d21b5458c86da831f16a40b8cb9302e105fe364806700d601a42278b4d0d49022604485b900fa05c636786b516361b72044c573011205fc2db4121811201c40c940e382e204e40b886e10006063c04481210d26038a090c089024200b400184390806170c0e29101037a06520e2c06700ca2cd433e41bd8ae607645ca803916a219ea01cc0b3007106560338065166a1a020c7c1710dc200b421c84330006019c0328697031e19e2090c02d000610cc21c806700ca048434b86790272063e6f88682824300b400184390242063c09c867e831f00b421c80030242063c09c8676831f0194034830d031d064e0ec8792831f00b420180b316a215cc2e180391cd61afc36186b10a062e52090c06700ca2cd47b3812082e3063c0b886e100e2064c035896f0d89064e35f8699032a1a640c9867b0d661ae42de85ab03b22c9a0c9c1930d91065634386a2832700b421b806700d62c5c4b786b6831f05c436386c1078a019c035844e82e305c4370417f80e207620b8c07103b216a40714147879a0f241e58147031e00720a2c0dd06120512089c433022505a61de8f0282cb193479b4147803613ec24881bd028d057e00e8f6b20d9053e2e090d6828f0d4c2784145960a2c1c2db411b9da62962016c28d005903862528ac4819b0c7c7038edc805b134c038802d1c66217c016811b0e161344066802d0b7a227443c831301c216942b188cf116604ec457840d0d3e423444288bb16ba3a3409fc3211bbd046e01680cd119e227443c80e706261054089c3211a0d038603888bd005b00b407040eb9bb6379c2558d5681c3134471980e105c20334756890c81c300b42de8e3311f203342d28563119e236c18980d9080e0fa447940d98642366a016c02d1ce9033609988cf09a6293453c8a9b1386032620686d8805b16f42d28565014e094401688cf01b221cc01685bd0b4a) (ReplayFast.packedGroup 6 0x24e2134c18f0f45099e0c787f084bf063c3ca4251831e1e7a126c18f1545032606480788157161c11086730572090c0ab815b0556029c05582bb0416093402c8b8908060922126c3c508d225bc2aa83a1059605c2124c6d900f109060c7885a841f063c45f4083831e0bfc04140d196c20162060c0d1018107b65eb8f03042e0ef20ddc3c900b104862d582330241062e5c28058829f087c0a7416997ae141c2d581ed03760dac1078f03031605d40b4420f85ea083a11cc1ad0c4908de12b816c845b115402c422b9e6a0162103c207204d08a61738078843f087c10a8bd70b52169c68d421f834e16a42d3816f033a388403c821f1cae311c31b421f842a16bc25f81ea8427101c03c421189fe1704099420f85fa3dc20b0c2330b5605845ee41fb8a0e06220fccc4500f107d673a800c83e71f143cc8f270ef900ae0158228816f00ac05b41f1805638aa070c02b01c1073e01581ce83df00ac16041e580560ada0f0c02b0a950776015868883b700ac68041d980563bfa0ebc02b21690746015852c839300ac2f841c7805612c20e2c02b1bf507060158f0a831b00ac7ee418b80563c520c4c02b1c1105d6015853c828b00ac0f2414180563832099c02b0b6d04860158570822b226c3e5811d128104361808078809f00ac307804e81f73e141da40f7862e01e207ac321175903c6213807881770ba403c406980d23ada049ce75081e3ca2048c3a500f1023e1758078811713dc0ba408980563b3a03fc43d005900ae03f802b0ae615dc0988a1480ff01fc015c02b035a04cc01581ad02162ed202fc33100f1012e1958078805700ac2ba85730aee156c02f808900f2022c025808f01220c0c1b783b308aa062405d8738812341cc124408f81ee00aa045c08f0112017c01580790aea15cc2bb808b17de0cd450a83b306062f52047c08900be00ac2b98577011e2854015805f0112023c2b9857708762ed2047c5750aee0ecc18180790aae15742b98ba90652074c5d581dd04d2239a044cad71556012c56983f51e55012e025805e80ff15cc2bb811480bf017c015807f0b6216d42a385730aee01e4287808f012202245f5408f80be15cc2bb8ad315760226086844080bf16c4201847520e1016e3bc80b3146500ae03c805b011e00ac2ba857300be2b3c559809703e602245618093156213540a084a920fe1ebc7538aa70f2e22dc56381c91595024e02f907c8113017c83e802b00be2b3c1928ac70aea15cc26a84b715b60e44254805b012e023c55981211561017e02d808f005601fc2ba85730aee15e4845805f16ee13542548bb1034a2d6459190810f5e39a457b85d31db603cc07a80931611017e02d808f0aea15dc199832d00be2dbc5b883030f2e1e9c302835d15ca2d145be81f70a4618ba02fc32d0666017c0d28ba90aee1e9c5d5405f80b607cc199802b0aea15cc2bb84d500be03c45aa82cd0f2e18144768ae116be2c4457f839113a1017e254832d066e0ccc03f908b0ae615dc8408e690ba63b6c079805f08822f4a02fc0f30ae615dc02f844117b5017e2bb8575060616d407d405b811e00ac03f85750ae615dc5cf8ab916ca422c02d85d31cd201e4199832d172e2e643d3860509aa2d2c841904c80b701fc2ba85770af214ac5cb814515f6312c02d805f16962bac01180f316062e44044854101ba01f4185414580fe14ac5cb85750aee16d41968303173203ee3cb83548127049406e408f831a023c01584bd033e024a078d09116b1024e04880788057012c015408f833e2aea045c5730aee11bc70a404b8ae615dc0a2402b8096063425480f100fe15d42bb8079011600ac5698ba117b60ca45e9830306f62be45da87af033e2de2015c07901e201fc2ba857701262ae455f8ac703ea01441938ac306060dbc1bd835d15962a9c1c9802b011e0754158409380f201fc2ba85730aee16d419a832f17a22e64181837b06ba07bc57981d5028603cc141408b95622d5c1978b5a809703c403c804b15622d6c19a8ab716a9012e0c684bd096e012c1dc8079031a12a403f85750aee022c55c8ba516ca0cd47708b971cd20dec16688ed0ba62bac07d8b02811706342da835500f21e5c0458b6f066a2aca045c4a9028241fc73485d301262afc04584131e55022e2b98577146a1084203808b1555024e2b9857720d610ac0c5404b80fe063425b84bd09522b4c5d08bc917e62de4025809303ea3b843d78ea715f2421c5f18397022506362ba90f681e306940c68ba9157615dc3d380f100f22eac19785ed1769063655d85730aee01e419a8bb5028b11bc21d40f18aea15642ab85730fad02c6194807880ff07040d48079028a0cd405885b501e20d543cb865300fe0e0410b83bd026204ca03fc0b10b6a194c07883550f2e01fc1c04145816216d407883550f2e06a45d440f18aea15dc18181a9175201e470581a906662ec2058c1a9175606a403c832d176201e419481a90162150c1dc835d01e2050c5d4837b15dd04ce2b9901281e303cc0a240b183460734058807f81e20c6c00a85b50a86382c1de835500fe04e410e40f18a86424c0998536816302c40d48bb0816306ac0c680f300f215d42b981a9033603c405884d4831b15cc2bb811508820632099c13318d507060d481ab157506360d48bb4828b155c2ae855b04ce2ee42288145025a)))) (q (q (ReplayFast.packedGroup 6 0xa4c2678f5d104a063a01ec28f023e01c401e82db057900f608f803d1d523adc13380b3026e0ba201ec4cf031e047c01e825f02c201ac1444161899e063c2df81e5023901ae2678160807b047c0388ea900d609a40ac80170079058677c818e82bf133c18b411f851e133c047818e82330ac403c40c782d60b9a05bc27308d502ae17b87ef197d024e32983bd0701019e05681b705ee367468684491b2d011e25280470996019a023c04700e216cc2838f731831019e13e84a5032e06e4033858b124e02da033c067032e05f40b6851d1e5d019e03384a5046a162c13e81b90ade02dc11981cb03d5019e0cb858b04b500d68918a4c806700cc61682f71b1900ce17f82f3185d005e01381dd002e00cc2e48034802f009c00b81bf20322c9411d8067046e140410b8eba80cf06fc2d581d1127d009e118802680230d3400840279dca046c019829f049a031c0388297002e0b2c1538267004e063c1078e7305d2024c0558292806701c4013818f002e083c1478331011e1aba013c189004e0f4c2678066804f005c13384cf004e093408c828f053e096405a8e6516763aa411382250aa215340aa803305c232cc15382cb05ce0abc75084af0a220b1c08f4119847e07041474027847e133c568802680cf0a3c038820f00ce0a7c126823f004e08cc0b082e7179a3dd2013c1c1002e083c133828f018e088414b8067049a0cd433980a7063a05541e382e90536009c0af83c5068611dc6fc8c6702322e1a013c0170b5606ec77880270b89070600b820f0382099a1a3c28b00e50cc6198828e86830884063433b9932343c08c8cc086730b9c28b82af032e0a1400c40f999da369c07c8e1b18650cde628844918a90c4e1898d15059a304a189c04b06250cb640380c11b8637240258dcc8653364461980b11b310c5e1a0818e82ef0efc7d581ba81ab03540bb431385ea30520f3c12b0626079c1538f21053d0c4e267825e85b7084c71342bf826a0ba212fc071065a079e00b824080b33d4402c41298aaa0f1414b4017825a04a400b829b05260a5c02c807d031e0efc0dd828f080a2b9a094c017052608c4094824c82bf0a5c08d8aa882530a6c1a1896f052d005e118801703b2171400b81d9057e0ef43e7407d80fa133c346824d0712131419482e681a30a7c1d38292815b0c4c6d0407d843e034402c856b05b614140af81e70fc2129a00bc5c90462005c056807d07122bf4093812919a9005e04485b904623eec00b4251827601ce12f80730272094417483171dca39cc063431784be01cc19b425f80e60622128c07300e2097c18b833904d23b941284339862e3ada19bc3171d6e0a6219ace75018d0cbe03d824284a339d412842859b2a02c46cf41d383a60a12039c13900e50c9660180b1197d01ce01684030146132c1468071062e03741928cbd065e11bc039432f85fe0c8465f4325814601c406e828d062e132c01684031c0e32fc192807305ee1934601432588de00b218bc139064a0c5c19780710d950cce0478e268663083c05a8266865f10e4016432d831e0cae7ce820e86530abc5b3829a864f3b240c7432581460c5e09c8071041e04ec18b82e8863b083c18bc0af04cd0c5664c8d6d03aa348a189cda90892343a15bc1bb07d50ad61498457052d033603880cd056a3e7415b43118176063a187c0bb06d90c360dd822c8617086410f4079867201e2184c33b00f10c16187807886030c4403c42ff864a01e217ec3ab00f10bde196807885eb0cbc03c42f3866601e202ac05500f10bc619a807885c70b8c03c42ef875201e2176c32700f10b3619b80788567105403c42b1862601e2139c40d00f108e6223835880b3114402c421f88a6016210cc34f00b107ee1a8805883df0d2c02c41e38b5201620b9c2f902e505f62c5817c83a712540f141c19e8a031a0cad00b05d10626038820e82eb01e44a180d71cde3c7c403414f8d3e01e203dc223044209ca008c19500f6004400e412f874601e208ecec90499045672d818e8103020408a81fb027200dc001821902761b2c06e8238822b020401b84cf0a02074c1818219031206b431540818b821404040821f026502060018081006e1b3422285c10a021b2c06e8b0b0265020628085c1006e0a2c50a843b176e04ca01bc5c10102053c4318003006e41540eb813b033a0d5c1e881de806f070409782e9029e218c02c8003006e083c08e8266806f000c158894d04e609a42088114806b0a4c267824d031e005c01b847b00f200d42068466806f43bc16640359d720aca00bc4cf049a063c01a80890b56140416680ad03de01ec26185ef073e05d417680170036052401b42ed9be60fa42018465052507be2d58501070e07bc62f42e58532059e034820e819b3ae403c40278a0a10d401380cd05ca059a175c4c5031f063c54a4115831e04520d9c18f03650ba60c7877a8237063c08d4045831e0112014c18f005100f60c7803c85cf063c54e42d7831e0bda16ac18f199d03160c780c485a3063c17f41d3831e074a166c18f0e710b2e0c786de8583063c21742bd831e226a15bc18f10410ad60c788828567063c4ee42b1831e2192155c18f10590a9e0c78982853f063c552429b831e280214cc18f12bd0a5e0c78a588527063c541428f831e28d2144c18f10090a0e0c7895a84e7063c462426b831e) (q (ReplayFast.packedGroup 6 0x540c7802b09920b9c0a7829a805700a400a818f004e0b4414d80bb06ce0cf41864029804e00a40158015006e138482a4037804e00a401585a720a900ae01481d7048209340c48015031e0a6c05d8fbc80530044014801700ae01aa014c071041e00ac09b82e9002a003c0c7829705360a7c15980bb005100ae00a806b031e009c133822705960a6c14c829f01763aac02c8091040e05840ab815b03760cfc1b34029812201e200ac03d002a0a5c1338011002e00a401582931d860a62015c0710022009c0158017041e06ec01b818e8057062400882a705720a5c014829304e6004414c82cb054e00fc0e6802b0a420aa423382bb08d6116417e80e2807f063c01381bb006f3e9c120402b8022009c0dd81e30052063c2e2802b049a2c9c76482e103160fa42218107020a08b4329837101ed00a60c480510052005401e829f0022005c03581cd007e099c0b08297078a00dc2268298806f063c7cd8157078a116c1658299021e21841548037089e0d143134051807a009c038820f0022005400b81bb0532016413340298766009c2df8029086a11d2014c03d002a009c007807107a200a404c81df039d00a601390551c622eb200ac11f0311003e014825f031200f4007823f05c9003e16b84c90022003c014803d031e17140f2824d052e0a6c1498e7f0029003e014803d00f62dd40138029026e01cc03d82d7031e0a6c1f782e1052e0c1418080c500220a9c174818900de0144264829f01223aac0ab815b1d6e02a4007866905723b2429282a90a2901ee03787bd031101ce0c4806f0f7a009c014803d0ace44341f080730a0e05047814073804e00f4014818f0536051c05d811c80df00a412f829880d700441534059804e088c12180a7015e065202bc16b053d0116188829a805300f4014803f80220ae4153402980220144038820f00520a9c14b82d704ce0c0418284c9006f0aa40c7829f1f36055c0ad8161044e05c2014c011002e0a6200ac0270376130c453401184a20a5c00882b500520a4c14f82ef00e500460088045002a01c40138037007e00ac126820f00f6015c17082fb064d015e013818b014e09140aa90d102cd00fe01f8037002a1314040403f808a009c0dd801100e2083c197813518c100de00a82eb005200dc14d82d101760db424e806d1d920554100824c806f078c01390cd005601c41078011008a01ec01381bb049a11ec32f8155042a41240d884e5067a08b2008c04500520054038802703ce01ac10780370022015c02c824d004e046c01f90d1031e11ec1a08128807f09340f3815502920454013850705f600fc0bd826f0126110c0b98ff480af009c00a802903ce01ac01b801100e2083c0e68295067a194c02b82c3079609541e8864703de029c08282b520ca01bc5c790d080df09340c7806f0896056c0da4057804e005401481e700d600dc008805680df0934013818f08f6154c2254057804e015c11540118a0e16ac24481bf18ba2c9412b8f6b002207245a3403780de01ac00a848918ba0cf414b803700d6009c03781e7033200542448c5d165a0a4c19e829702ee16ac0fd860f1ed6071a037c24d052e0a6c02c82b5063101ae0388029004e01ac0c7806f0526083c14b829f048209cc1778f3f049a119415a802a80df01ac0c781e700dd02060c7806f80520a6c12080d104ce01bc187407384e61192035c4c50029011600a84c5043500f60c7824100e20caa01bc2b512c500a62648015804e005401b82410052133c00a402980e2063c1738947041d00561288015007a00a428b82af076a0b4422187531bcd00a62218028807b0a2c1288015007a135401382fb017e140c04981a7067100f61288015055e145c1458082805301140134015802a13dc0144015804e00542d38e40802b009c00a8251007a110c022c42309a900f600a802701161352015c2190619005600a831f005600f409d802b05a20ed400a831f007a0a2c17382970562366201ec07308861d4c1da82d105ae376a015c4cf031e0b9c23c8027006e033200ac027091e00540158a03006e2d24117402b804e00541908173005313d426a4015804e0f2c2d38071059e00f400a808d0b1e00ac0f384430915005616780150102435426a4015859e009c1e58253051600f41a681fb056a2e6c00a82e7010e00a201ec8f500e500a66ce8c9d05620112013c02704a200a414982ef051e3d742354029804e0a7c040802903ce062401e82ab02be09aa01ec189007a00a401380b3057d00f6038820f007a009c13a802903ce0cba014c03d004e01c4014828b01b900a60388027007a0214013803d051600a4013829f00d610fc3668b0b0421021614586ca8053009c14f8081010a01c401e820f051601c4013829f010201ac36580290d9a1aec0d9406b807a0d1c013403d853e3ee4013c03d018e02e40b6806b007a031c16a8eb7004e0a0a0b3c167031d06de7ae817d811e2092063c2a700d60a3c063818904ce1af414c416184160aea063c03d004e05aa035c06b02c20a9c01e828f053605ac00b829900e2083c73e8eab05d205540be8205018e09340f281370b89031e6fb818f0a0a131406381e882fb0aec153416182c205b603582a702d73c84120411f82c2063c08f816782b2090208fceab023d05860388167023f079c14c406b853e00f608f803d051e) (ReplayFast.packedGroup 6 0xb4c1c9834900f60a1c6f587ec80f7135c09081cb0a2e1fb201dc00f09960c8401d40638182023c0a6403b9b4e366417a8c330342069c69186951b4e0bd461981ab1ada002401081c30c3e386400f80ff19da33041fb80ec804300846d380231b320bd41768c3304da3642011c0290641008600f807100f63304040802100520c8401d8d988043003c268800f0042132c03180f7034e008a031cb9b00c5008e010801f010236440e98f031d2a06ac18a86fe8043020403d8cc10c9a30cc011800f0c9a30cc08b8bb3003e1674268830306ba020c0108c9881070dfc0994081801e00a40408d990866100c00f8083056211ac3ad4083803e11ac3a54081801e194c219801f03fa36a203dc00f00e22ecc03b8d910b3601ec00f84d109962e6c6d48081086607f2040c1d307060e0427c81f11f1901ee0538071003e1c2c5d9807701ee3a540d381ab193206846918d6d03ea002200fc07101e62ecc00f8f3701f2018c329832900ef09dc63b800f0b36127c0c64063815a087a00fc01f04b203cc7008e95034206ac6918c99001200346b6401f81e601dc00f806280ef01dc03cc1a1001101de6c38da919da097403b83fd1b4d01de67680f31b0e343c04f864d1b2201dc7008d2280ef09740bc82c3058a0c6c6cc406985de3f7a003c00f09a601c4457805114ea3e6c03d808305c2014453a8a81115e020403481511df2211c0aa800700ee14a4102818700f1001e04182e100a229d4457807b010201a477c8847156a413c1838ffd05a6001c4a68c5d00f33b2453e4007801e020403d808300a222bc53a8a8100d22ad46f98fa505c20544001800f0ec201e4521897704c20c244818007037901a6170849d02aa0564423816900d22532041c003150225dc0418f21108d020e0078a8100a229d403d8081114601e42658a79204607b41da815113ce02ec7ed408180a2286c53a808f001e132c7568a7880f722bc3ed807b00da02d435d8213148501ee457807b00ff000c09e407d9c0e3faa03dc00f148610dc265829100f629e415880d880f7003c2658a7909a2003c5408a430562160c21b8a751d5a11e44a382e100be12b442383e907e23c2428583cb1fea2fec53e407980f21d54139876080f30acc0788a4280df005c0378029001e000c44e88b9056222f438582b3027a16ec21983210a3a366c6f081a90a1a342445d81e1077101ce001886880df003c265800f00de1344459406f917211e403988af001e10dc24b82e107d2158c148806e80e7005c45e80c9113901be1f1800e80db283402b8a1b00d7003c06484d31465015e02b8a0d001e01c444888f300d613441488a23099628a41588f27105e01b40a789d880db003c00185bb01120c84151406b8e920acc07e4057801e01c4035900f01ba132c13d80d309a628cc44880570e9101ae0078a1b09a628340648a3280af02bc237851d0642330406181ab007900b613d800e8007003c001825100ae286c01684030492000c00b8a3300af003c0168251080601440358e27011e015c53a406b84a2290c0db8a4a80af000c02b807100a2106c5e38a4a80b3023c7564057801e04e409a800300fd013e04783de808b251c3b5403d98060bdc65f4003801e0a34022812b000600f47964003801e16f458e8002807b31e40074003801e000c0518031802e0ef2001c031009e00f4007802d086e000c26986fa8007003c0958003014605fc400883510861fd42088782809f003c01884cb007a1344007804505c200b421b80a30806013c37c86f50dee0ac41778078809f003c016804507ce04ac00180a3009e20fc3f987ff0efe1044419404f85c2013c7568840806300f4018404f85de0592018c00f09a2003c02b817f000601142658e070256028c027805900d600c445a88990562039c675406b80d624243ef8411148d01ae7938f0f015e1e7202cc8af11fe3c9c538404f801e00b402b859b000601142658e0707ce0f8409580a3080601643ed82ef176636640278d230c320ac40f9878c80b301640578cc1197e3c3c17784851485016612488ae80af015c007802d086e011417080030e160bec77c876a80af003c0168437025601141f380a3002e061419d86ee80a313440074045801e00b402281ab0b462582022c00f0146134c1de800f099600b42d1812b000610dc06580f68087076407d403f866e305201ec00f005a10dc0464037806e00f461e82f11b7d00f617680b1188100de6db8c3b05ea36ca015cc2b1b120bd41788d831c0e3602014c4cb001d009e6ee8de505ea315200bc4d3001d004600785bb086600441f481f90ace37f45c983b88023003c21985bb00e2079400880431de20be400ac1e304720672008c00f0866028c2dd80710022169400a84cb04f6052a00ac00f0b7610cc5c990cd2191004600785bb0866158c2af90cd0501003e014829300e2003c01580150022009c00b82670532083c01e82e9086a40a401b829a807b00541078011002e0a64015831d1d6d00de007802700b20efc0dd911d017a0932015c015001e01f41c4829b0532133c14f8027001e005404880d5041e397475b8163014e0b841b6806d024d00a6230800f002a009c014829b212e1234834816f032500a609780b7052d00560358057099e003e00a802900560ad4007818f092e0a5c149827307fd005600a80448057))) (q (q (ReplayFast.packedGroup 6 0x94018c24f0181007665e8009811e054a000c007001a02ec002808900e21b2c06e801900520c840008cbd04da00f42f5801c800301c40028089000e02ec06e8051011e1ba41928e950356069c0d08001001100be0dc81c4804b001c05d8085177e36540e283028033001c00680bb00e2224400c8007001a02140288029017628345118a290562024c28b814d177e367c0e28e07021a365200dc0570f850066003800d017601440148a23105e251c514400d80520062000c00704b232e4000800d1969006600b801b0062007417b802f1c0e006428e8d9e8033006400d8031005e381c00e8391012a0bdc079800704f2360c0cb8203004a3482017c053005d006e00d80170a3900ae20b80068037006c0d3801b186e30e402881a30081006e00d819b0055006e0038005003203cc12c801b187235cc694810519e6331c07486071caa070c03c401b80a2006c61b80419846005c0028019008203cc6038047185a018c26b8321000e30b4026839d04b203dc61783b5058a0fec1ae80ef0c0239ec10686a906922ffc8438c30808f01340fb839d000e09647038303185e0fec0778e7b0d52044c5ff837b053900ae13180068037006408580048033001421e801b0032125405080068037159c24c81b880330144545800700e2292c15880f50091001e028802b0052006400d806500c2005c00380471231019600c8017000e0014201824914ad006e002801b1496100c3aa804102fa283200dc019000e001400d8041002e1de4023c2ef077a007200dc019000e01ac032801900560ac40038029000a100c00b806705de389c00e82e1076a0c8428e8d830036011c0ed809880cf0f042c1800508062a4c23c83f9165e257402381d913fd01960158029000a100c03888b310be0194385804105b90196038889d00c30ac407387b8805700ac014800508062a2c3b7804114520ccc526402b80520064488802b1499017e0478eee805703cc00280e7087a33c4046822a803300a40028089007601c400c86cb005601c4002803b0112006406e8cba80570c840388005011200ec00c86cb01ba32c4015803d08de0072015ce950002069c0d581a1196a32e40c180088033001401d802900be0144610819100e20214002808908de0074028802b0052017c70380b900ee00ec6108303038a410c03081af0116019404d809f01560062032c085000a014402f803b03b20c0a030cd8305ee30aa02fc00508de00ac014802f864203da015c0050ba2384200dcd9f00c63632009c13f0892345a002c013002e001409883bc800b00a400e801b034e068401583210052005c28e80048057007401480170a3a012c02f80290036068400481a70356004c07f806101e60144015807d118e0c8c65e8d8119d2347c161802e8057031c0ff80c719d6367c65f8d6b04ba0e44032401b803630d417982f70ece364a00dc05f059a012c6168e07185d004e014801700e20c84015801300ce147420e809d003606445d390071221019e01580bc802700ac0548071013a004c0158029064208ac033826d20220fc2033c0b1004e02340564013805600a4190807f0456004c1b582a10ade0fa41f584251c36019a03fc02b00eb02a403f402b802e0ef41dc808500ea158c2af802b07d20de4048402b802e0ee41de808503b2005c1de812d002e0ef405b8029064201c406e80971ab6026c015409780a200a413680c300e203743658cba80cb025c03240c79b06012c6c440bf86260bd42248dd6803702fc00d40b1818e02c4166804b1879031e61f8dbd05ea371a058cc4105ee36fa00dc1f9034e01440d0801b04e202c200dc1f9035a00740d080170a2e006c002804b1b19006e28b82ff00be018c6f040138036004c7b840b1818602c46df8dc705fe36da058c0b11b7a0bb46da40b180be012c6d9400f818e0324058800e817f014461040b1816202fa064c2ed05e2309a063cc251aee0bd46bc406980d2001a013c027018e313c0258c56818f0b3417b8dde811b115c003400380e2005c0148051011a099416f8002818b005c014851c8133026404780a28007000c19640c3800605d202ec00301ad003e02e800e817f102c007409d813a003a05ed0d9001d02ee152800e8173000c0a540b781a6003a05ac003043902be001824a815b000c4a140a9a1b6003a051c003100d027e00188088137000c38b4099800639ba049cd03001d02463c9800e811b3b34007408b800614ca044c439001d021e2cf800e810b16ec0074081800625c203dc5a3001d01d62d2800e80db000c4bd40478b3a003a020c437001d00ee219800e804701b43df40218522003a00fc06d0dc900760078bb300e2008401d8437003a01d401184d3003e0104194859d09a209fc6109043028a011a03ac01d034e003c00e8021007610dc5d980710b3a166c26584d1064203dc13f80e11842225c82180890479007e0d1801d801e134c00784cb0642007401d8d23003e36840108d990592040c6768cc1005e361a020c03b0216008200fc021007600740c0801f021606ba00fc00f0006008401d8653086e007c26881ab186603dc623830319320d740a181cd0439007600481a1001e348c010803b086e007c619859b0336132c2688d6d20d6174c2ea86510bc20c846cc80f701b60c0c610835d00ea32640208c4706fe007404d8da10586) (ReplayFast.packedGroup 5 0x402880150fc61e1c787806e802b01c40378247000e39d409181d51005000e006802900fa000c009c00d07d615bc150800f800e003c0148321002600340ae4013801e0ae4040400f801e02b4230827300520174190800d045602346ef400f805200ac057803b00fa017404f80ad0026386c00a80030136006401080510566003c02a80a31a0e374c69b8d5504ba03941718178802700ac057802d005200ec03e805d015a0adc1f880df00260acc004809a805b00ac05480ae800b00a403e802700060012015c02d006200a41e9803b00fa02a401782b707e2037c01a802b022200ca01acdc51b9611246884033858219742ff803305ea370467b8c49199100ce6218c0918923012017c02900fa000c0174031805a290a017ce1b006d00b6006802c805700ac136402d805201f40ae400f85620acc6264001801e0002015c1090001009e0d68000804b021c0004021834a000200ac1010001003603d80008007000c17d82f9001a169c00a400d8006000404384a10265000e0008e1b0042021c0068003067a0dd4593864b0c72012c3504003800200840068101000613fc03a81250709000e00080290042021c0ce800d05c20714041838509f2145c0ec8002804300040068e1b07ca0dbc1bc822d09b2021c099400d800201c41f281010502003409683b68027004c6ec401d83520002006c00d0033067c000400d802e386c1f287eb018a02a411680690052009c01f8035017e03aa004c0210001001e0168000800b000403d81f88003005c003800d0176001404480710052014400c800100120c0c012801d0a820c7c0178031011e363401580cf103d00ae002800700a202ec1818029080601c40158f0f006621f408c8880806300bc028800913e100be00280250032100c11483de804b001c00680510012001405d8019011201c4012802f016600142018071104a0f641e08892805f00640038005001a014405d800900e202240128403104a1daa012c1d3011e08a4544401d801a001c02880bb00120c0c00e80188013001c20b800d00320214004808f03c20b8402880290a2e030461c8321050900260008051005201c40048a9b1526216456f88bc8013000400c800d00a200a40028089001202d4287802f004a02cc3b780450dfd0096014802f00a200944288ead1095009602880291e1e292c545802500d900be038807311721fe444e802584120ac46b54009800200640068051005200140448071004a00246ca8e0718ee367c66380a5016601cc79087f8804b006400284031dfa0c2a004c051005200c2000c00d010a000400482ad005d002600680290126145c00c80510012)) (q (ReplayFast.packedGroup 3 0x17c000802317ae20aa008c001000a002c0078003002e01440088a1f007227b2008c001000a005c007898d00060024519805b07bd002e00780170015003e0018021003a00140078001000a01445118fa90021003e000800700b2003c1248a1a801f00040078f2711e5000e00280031f8e0164008c05100121daa005c0090ef1000e00080511446251c00080511446008400e8009001e002c873800317ae0e6a007c001003620bc5eb810d1d590016000800900a21c2c45988911f8e0b62001c01f0003003c0068001004a010c0028012800304b40068003004e00a403e8013014e00240088071004e0034014807d003a) (ReplayFast.packedGroup 2 0x7100a200a4002800300010016004800500062a2c003876e80030004514400781663f1c0274003800201440038005001a009400b80270006192c007800b121223bc23c808f1d062b7c47081c51001002e005800f0006008400e801700a200140088a931e4e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24934 : (runProg 6 (evenMask 217) (s24934,get4 s24934 0) p24934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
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
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h79 h80 h84 h94 h100 h107 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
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
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s24934 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5219,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1148 7),(R (R Z5752 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2213 u171 171),Z6727,(R Z2213 u171 171),(R Z2213 u171 171)⟩,Z3424⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z5368,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1432,(R (R Z5851 u63 63) u127 127),Z1432,Z1432⟩,⟨(R u121 Z2535 121),(R Z6911 u75 75),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4079⟩,⟨⟨(R u80 Z584 80),Z5492,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1758,Z6124,Z1758,Z1758⟩,⟨(R u126 Z2813 126),(R Z7266 u75 75),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4787 u100 100)⟩,⟨⟨Z917,(R (R Z5649 u63 63) u127 127),Z917,Z917⟩,⟨(R Z1971 u110 110),Z6452,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3022 57),(R (R Z7733 u28 28) u95 95),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4932⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5266,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1239 57),Z5777,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2257,Z6818,Z2257,Z2257⟩,Z3505⟩,⟨⟨(R u65 Z421 65),Z5393,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1496 u77 77) u94 94) u95 95),(R (R Z5870 u63 63) u127 127),(R (R (R Z1496 u77 77) u94 94) u95 95),(R (R (R Z1496 u77 77) u94 94) u95 95)⟩,⟨(R u116 Z2598 116),(R Z7001 u95 95),(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5520 u63 63) u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),(R Z6212 u75 75),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107)⟩,⟨Z2878,(R Z7524 u28 28),Z2878,Z2878⟩,(R (R Z4840 u100 100) u107 107)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5672 u100 100) u107 107),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2038,Z6518,Z2038,Z2038⟩,⟨Z3116,(R Z7754 u28 28),Z3116,Z3116⟩,(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5293,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5800 u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z6852 u95 95),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,Z3635⟩,⟨⟨Z472,Z5427,Z472,Z472⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5996 u95 95),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2665,(R Z7132 u28 28),Z2665,Z2665⟩,(R Z4595 u107 107)⟩,⟨⟨(R u1 Z814 1),(R Z5557 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1876,(R (R Z6284 u77 77) u111 111),Z1876,Z1876⟩,⟨(R u116 Z2922 116),(R Z7589 u28 28),(R u116 Z2922 116),(R u116 Z2922 116)⟩,Z4862⟩,⟨⟨Z1067,(R (R (R Z5697 u63 63) u100 100) u127 127),Z1067,Z1067⟩,⟨(R u57 Z2086 57),(R Z6572 u95 95),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3305 126),(R (R Z7779 u95 95) u111 111),(R u126 Z3305 126),(R u126 Z3305 126)⟩,Z5019⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5334,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5827 u63 63) u127 127),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2454,Z6890,Z2454,Z2454⟩,Z3732⟩,⟨⟨Z491,Z5461,Z491,Z491⟩,⟨Z1712,Z6046,Z1712,Z1712⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7228 u28 28) u75 75),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R (R Z4731 u63 63) u127 127)⟩,⟨⟨(R u84 Z891 84),(R (R Z5589 u100 100) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1928,Z6400,Z1928,Z1928⟩,⟨(R u121 Z2955 121),(R (R Z7649 u28 28) u111 111),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4888 u63 63) u127 127)⟩,⟨⟨Z1108,(R (R Z5731 u63 63) u127 127),Z1108,Z1108⟩,⟨Z2164,Z6656,Z2164,Z2164⟩,⟨Z3373,Z7829,Z3373,Z3373⟩,Z5045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5246 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1197,(R Z5757 u107 107),Z1197,Z1197⟩,⟨Z2245,(R (R Z6755 u75 75) u95 95),Z2245,Z2245⟩,Z3430⟩,⟨⟨(R u7 Z305 7),Z5376,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1436,Z5855,Z1436,Z1436⟩,⟨(R u121 Z2544 121),Z6955,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4215⟩,⟨⟨(R u80 Z589 80),Z5496,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R Z1762 u100 100),Z6150,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2821,(R Z7278 u75 75),Z2821,Z2821⟩,Z4797⟩,⟨⟨(R u84 Z945 84),(R Z5658 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1976 u110 110),Z6472,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z3046 121),(R (R Z7737 u28 28) u95 95),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4940 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5272,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1248 57),(R (R Z5782 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2261,Z6835,Z2261,Z2261⟩,Z3521⟩,⟨⟨Z443,Z5398,Z443,Z443⟩,⟨Z1555,Z5960,Z1555,Z1555⟩,⟨Z2613,(R Z7008 u95 95),Z2613,Z2613⟩,(R (R Z4479 u100 100) u107 107)⟩,⟨⟨(R u80 (R u79 Z785 79) 80),(R Z5526 u100 100),(R u80 (R u79 Z785 79) 80),(R u80 (R u79 Z785 79) 80)⟩,⟨Z1822,(R Z6232 u75 75),Z1822,Z1822⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7530 u28 28),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,(R Z4845 u100 100)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5677 u100 100) u107 107),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z2047,(R Z6538 u28 28),Z2047,Z2047⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7760 u28 28) u111 111),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4992 u100 100)⟩⟩,⟨⟨⟨Z87,Z5301,Z87,Z87⟩,⟨Z1317,(R Z5805 u107 107),Z1317,Z1317⟩,⟨Z2310,Z6859,Z2310,Z2310⟩,Z3644⟩,⟨⟨Z479,(R Z5431 u100 100),Z479,Z479⟩,⟨(R u1 Z1672 1),Z6004,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7138 u95 95),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,(R (R Z4647 u63 63) u127 127)⟩,⟨⟨(R u65 Z845 65),(R (R Z5565 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,Z6356,Z1894,Z1894⟩,⟨(R u57 Z2939 57),(R Z7593 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4867 u63 63) u127 127)⟩,⟨⟨(R Z1074 u69 69),(R Z5705 u100 100),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u121 Z2115 121),(R Z6586 u95 95),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3318,(R Z7790 u95 95),Z3318,Z3318⟩,(R Z5025 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5351 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1391 u75 75),(R (R Z5836 u63 63) u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z6894,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,Z3821⟩,⟨⟨(R Z514 u15 15),Z5467,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1724,Z6056,Z1724,Z1724⟩,⟨Z2751,(R (R Z7249 u28 28) u75 75),Z2751,Z2751⟩,Z4745⟩,⟨⟨Z899,Z5606,Z899,Z899⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6410 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2960 121),(R Z7659 u95 95),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4892⟩,⟨⟨(R Z1124 u94 94),Z5738,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2183 u110 110),Z6672,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3382,Z5052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5251 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1206,Z5764,Z1206,Z1206⟩,⟨Z2249,(R (R Z6769 u28 28) u77 77),Z2249,Z2249⟩,Z3488⟩,⟨⟨(R u7 Z338 7),(R (R Z5381 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1440 84),Z5860,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2551 121),Z6988,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R Z620 u15 15),(R (R Z5502 u63 63) u127 127),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1770,(R Z6178 u75 75),Z1770,Z1770⟩,⟨Z2832,(R (R Z7366 u77 77) u95 95),Z2832,Z2832⟩,(R Z4817 u107 107)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R (R Z5662 u63 63) u100 100) u127 127),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u7 Z1987 7),(R Z6494 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3071,(R Z7743 u28 28),Z3071,Z3071⟩,Z4947⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5278 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1271 121),Z5786,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2266,(R Z6842 u28 28),Z2266,Z2266⟩,Z3547⟩,⟨⟨Z453,Z5403,Z453,Z453⟩,⟨(R (R Z1579 u15 15) u63 63),Z5974,(R (R Z1579 u15 15) u63 63),(R (R Z1579 u15 15) u63 63)⟩,⟨(R u116 Z2640 116),(R (R Z7043 u28 28) u75 75),(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R Z4519 u107 107)⟩,⟨⟨(R u80 (R u79 Z791 79) 80),(R Z5542 u107 107),(R u80 (R u79 Z791 79) 80),(R u80 (R u79 Z791 79) 80)⟩,⟨Z1829,(R Z6252 u77 77),Z1829,Z1829⟩,⟨(R u116 Z2910 116),(R (R Z7536 u95 95) u111 111),(R u116 Z2910 116),(R u116 Z2910 116)⟩,Z4849⟩,⟨⟨Z1023,(R Z5687 u100 100),Z1023,Z1023⟩,⟨Z2054,(R Z6550 u28 28),Z2054,Z2054⟩,⟨(R u126 Z3200 126),(R (R Z7767 u28 28) u111 111),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z5000 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5306 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1337 u94 94),(R Z5812 u107 107),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2344 u77 77) u110 110) u111 111),Z6869,(R (R (R Z2344 u77 77) u110 110) u111 111),(R (R (R Z2344 u77 77) u110 110) u111 111)⟩,Z3661⟩,⟨⟨Z483,(R Z5447 u100 100),Z483,Z483⟩,⟨(R u65 Z1694 65),Z6012,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7163,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z4679⟩,⟨⟨(R u65 Z856 65),(R (R Z5576 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1914,(R Z6364 u28 28),Z1914,Z1914⟩,⟨(R u57 Z2946 57),(R Z7601 u95 95),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4872 u107 107)⟩,⟨⟨Z1079,Z5712,Z1079,Z1079⟩,⟨(R u121 Z2128 121),Z6602,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,Z7798,Z3326,Z3326⟩,Z5032⟩⟩,⟨⟨⟨Z268,(R Z5357 u100 100),Z268,Z268⟩,⟨(R u84 Z1422 84),Z5840,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u80 Z2499 80),(R Z6898 u111 111),(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3854⟩,⟨⟨(R Z519 u15 15),Z5471,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1735,(R Z6068 u95 95),Z1735,Z1735⟩,⟨Z2770,(R (R (R Z7254 u28 28) u75 75) u111 111),Z2770,Z2770⟩,(R Z4772 u100 100)⟩,⟨⟨(R u84 Z904 84),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1953,Z6422,Z1953,Z1953⟩,⟨(R u121 Z2964 121),(R (R Z7694 u28 28) u111 111),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4898⟩,⟨⟨(R u7 Z1132 7),(R (R Z5742 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2188 u110 110),(R Z6692 u111 111),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3388,(R (R Z5056 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1223,Z5772,Z1223,Z1223⟩,⟨Z2253,Z6795,Z2253,Z2253⟩,Z3498⟩,⟨⟨Z387,(R Z5387 u107 107),Z387,Z387⟩,⟨Z1461,(R (R Z5865 u63 63) u127 127),Z1461,Z1461⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z6996 u28 28),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z4283⟩,⟨⟨Z657,(R (R Z5507 u63 63) u127 127),Z657,Z657⟩,⟨Z1791,(R (R Z6196 u28 28) u75 75),Z1791,Z1791⟩,⟨(R (R Z2874 u87 87) u103 103),(R Z7491 u28 28),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,Z4836⟩,⟨⟨(R u84 Z1002 84),(R Z5668 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1995 7),Z6506,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7749 u28 28),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,(R Z4957 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1279 121),(R Z5794 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2287,(R Z6847 u28 28),Z2287,Z2287⟩,Z3610⟩,⟨⟨Z462,(R (R Z5411 u63 63) u127 127),Z462,Z462⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z5986,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2646 116),(R Z7118 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4559⟩,⟨⟨(R u80 Z800 80),Z5549,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R Z1839 u52 52) u164 164),(R Z6268 u77 77),(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u116 Z2916 116),Z7557,(R u116 Z2916 116),(R u116 Z2916 116)⟩,Z4856⟩,⟨⟨Z1049,(R Z5693 u100 100),Z1049,Z1049⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R Z6558 u28 28) u111 111),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R u126 Z3301 126),(R (R Z7773 u95 95) u111 111),(R u126 Z3301 126),(R u126 Z3301 126)⟩,Z5015⟩⟩,⟨⟨⟨Z163,(R (R Z5311 u63 63) u127 127),Z163,Z163⟩,⟨Z1341,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1341,Z1341⟩,⟨Z2406,(R Z6884 u75 75),Z2406,Z2406⟩,Z3691⟩,⟨⟨Z487,(R Z5452 u100 100),Z487,Z487⟩,⟨(R u65 Z1701 65),(R Z6020 u111 111),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2731,(R (R Z7205 u28 28) u75 75),Z2731,Z2731⟩,Z4711⟩,⟨⟨Z882,(R (R Z5583 u63 63) u127 127),Z882,Z882⟩,⟨(R Z1922 u69 69),Z6382,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u121 Z2951 121),Z7639,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4882 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5716 u63 63) u127 127),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6636,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3355,Z7819,Z3355,Z3355⟩,Z5040⟩⟩,⟨⟨⟨Z291,(R (R (R Z5362 u63 63) u100 100) u127 127),Z291,Z291⟩,⟨(R u84 Z1428 84),(R (R Z5846 u63 63) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u57 Z2509 57),(R Z6906 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4011⟩,⟨⟨Z555,(R (R (R Z5480 u63 63) u107 107) u127 127),Z555,Z555⟩,⟨Z1746,Z6086,Z1746,Z1746⟩,⟨(R u126 Z2806 126),(R (R Z7261 u75 75) u95 95),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4779⟩,⟨⟨Z908,Z5641,Z908,Z908⟩,⟨Z1962,Z6434,Z1962,Z1962⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7708,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4902 u63 63) u127 127)⟩,⟨⟨(R u7 Z1141 7),Z5748,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2202,Z6717,Z2202,Z2202⟩,Z3415,(R (R Z5207 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5221 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1149 7),(R Z5754 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2242,(R Z6738 u28 28),Z2242,Z2242⟩,Z3425⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z5371,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1433,(R (R Z5852 u63 63) u127 127),Z1433,Z1433⟩,⟨(R u121 Z2538 121),(R Z6912 u75 75),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4083⟩,⟨⟨(R u80 Z585 80),(R (R Z5493 u63 63) u127 127),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R Z1759 u100 100),Z6126,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u126 Z2815 126),(R Z7267 u75 75),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4790 u107 107)⟩,⟨⟨(R Z938 u20 20),(R (R Z5652 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1972 u110 110),(R Z6456 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3032 57),(R (R Z7734 u28 28) u95 95),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4934⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5268 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1242 57),(R (R Z5778 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2258,(R Z6829 u28 28),Z2258,Z2258⟩,Z3506⟩,⟨⟨(R u65 Z422 65),Z5395,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1497 u77 77) u94 94) u95 95),(R (R Z5871 u63 63) u127 127),(R (R (R Z1497 u77 77) u94 94) u95 95),(R (R (R Z1497 u77 77) u94 94) u95 95)⟩,⟨(R u116 Z2599 116),(R Z7004 u95 95),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z4391⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R Z5521 u100 100),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z6214 u75 75),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨Z2888,(R Z7526 u28 28),Z2888,Z2888⟩,(R Z4842 u100 100)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5673 u100 100) u107 107),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z2041,(R Z6524 u111 111),Z2041,Z2041⟩,⟨(R u116 Z3117 116),(R Z7755 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4977⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5295,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5801 u63 63) u107 107) u127 127),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2293 u100 100) u107 107),(R (R Z6853 u95 95) u111 111),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,Z3637⟩,⟨⟨Z473,Z5428,Z473,Z473⟩,⟨Z1659,Z5998,Z1659,Z1659⟩,⟨(R u116 Z2694 116),(R Z7133 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4599 u107 107)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1879,(R Z6292 u77 77),Z1879,Z1879⟩,⟨(R u116 Z2923 116),(R Z7590 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩,Z4863⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R (R Z5701 u63 63) u100 100) u127 127),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u57 Z2089 57),(R Z6576 u95 95),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3306 126),(R Z7781 u95 95),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z5336,(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R (R Z1388 u75 75) u95 95),(R (R Z5831 u63 63) u127 127),(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,⟨Z2459,(R Z6891 u28 28),Z2459,Z2459⟩,Z3752⟩,⟨⟨Z492,Z5462,Z492,Z492⟩,⟨Z1715,Z6048,Z1715,Z1715⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7229 u75 75) u95 95),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4739 u100 100)⟩,⟨⟨(R u84 Z892 84),(R Z5591 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1931,Z6404,Z1931,Z1931⟩,⟨(R u121 Z2956 121),(R Z7652 u95 95),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4889⟩,⟨⟨Z1118,Z5733,Z1118,Z1118⟩,⟨Z2166,Z6658,Z2166,Z2166⟩,⟨Z3375,Z7836,Z3375,Z3375⟩,(R (R Z5046 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5247 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1202,(R Z5759 u107 107),Z1202,Z1202⟩,⟨Z2246,(R Z6756 u75 75),Z2246,Z2246⟩,Z3441⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z5377,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u84 Z1437 84),(R (R Z5856 u63 63) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2547 121),(R Z6961 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4227⟩,⟨⟨(R u80 Z590 80),Z5497,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1763,Z6156,Z1763,Z1763⟩,⟨Z2825,(R (R Z7322 u28 28) u77 77),Z2825,Z2825⟩,(R (R Z4798 u63 63) u127 127)⟩,⟨⟨(R u84 Z947 84),(R Z5659 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1981 7),Z6476,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3048 121),(R (R Z7740 u28 28) u95 95),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4941⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5274,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1265 121),Z5783,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2262,(R (R Z6839 u28 28) u95 95),Z2262,Z2262⟩,Z3524⟩,⟨⟨Z446,Z5399,Z446,Z446⟩,⟨Z1558,(R Z5962 u75 75),Z1558,Z1558⟩,⟨Z2632,Z7012,Z2632,Z2632⟩,(R Z4491 u100 100)⟩,⟨⟨(R u80 (R u79 Z787 79) 80),(R (R (R Z5531 u63 63) u100 100) u127 127),(R u80 (R u79 Z787 79) 80),(R u80 (R u79 Z787 79) 80)⟩,⟨Z1823,(R Z6240 u77 77),Z1823,Z1823⟩,⟨(R u116 Z2905 116),(R Z7531 u95 95),(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R Z4846 u100 100)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5678 u100 100) u107 107),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2048,(R Z6542 u28 28),Z2048,Z2048⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7762 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4995 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5302 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1322,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1322,Z1322⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6864,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3645⟩,⟨⟨Z480,(R (R Z5442 u63 63) u127 127),Z480,Z480⟩,⟨(R u1 Z1678 1),Z6006,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7141 u95 95),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z4651⟩,⟨⟨(R u65 Z847 65),Z5568,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1902,Z6358,Z1902,Z1902⟩,⟨(R u57 Z2940 57),(R (R Z7594 u28 28) u111 111),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4869 u107 107)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R (R (R Z5706 u63 63) u100 100) u127 127),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u121 Z2117 121),(R Z6588 u95 95),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,(R (R Z7791 u95 95) u111 111),Z3319,Z3319⟩,(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5352 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1392 u75 75) u95 95),(R (R Z5837 u63 63) u127 127),(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z6895,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,Z3823⟩,⟨⟨(R Z515 u15 15),Z5468,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1726,Z6058,Z1726,Z1726⟩,⟨Z2761,(R (R Z7250 u28 28) u75 75),Z2761,Z2761⟩,Z4746⟩,⟨⟨(R u84 Z901 84),Z5611,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6412 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2961 121),(R Z7690 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4893 u63 63) u127 127)⟩,⟨⟨(R Z1126 u94 94),Z5739,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2185 u110 110),Z6674,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3384,(R (R Z5053 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5252 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1207 u20 20),(R (R Z5767 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2250,(R Z6772 u77 77),Z2250,Z2250⟩,Z3489⟩,⟨⟨(R u7 Z340 7),(R Z5384 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1443,(R (R Z5861 u63 63) u127 127),Z1443,Z1443⟩,⟨Z2556,(R (R Z6992 u28 28) u95 95),Z2556,Z2556⟩,(R Z4267 u100 100)⟩,⟨⟨(R Z621 u15 15),Z5504,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1773,(R Z6184 u75 75),Z1773,Z1773⟩,⟨(R Z2850 u63 63),(R (R (R Z7367 u77 77) u95 95) u111 111),(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4822⟩,⟨⟨(R u84 Z997 84),(R (R Z5663 u100 100) u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1990 7),(R Z6496 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7744 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,Z4948⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5279 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1274 121),(R (R Z5787 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2280,(R Z6843 u28 28),Z2280,Z2280⟩,Z3550⟩,⟨⟨Z456,(R (R Z5407 u63 63) u127 127),Z456,Z456⟩,⟨Z1606,Z5978,Z1606,Z1606⟩,⟨(R u116 Z2642 116),(R (R Z7044 u75 75) u95 95),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4539⟩,⟨⟨(R u80 (R u79 Z794 79) 80),Z5545,(R u80 (R u79 Z794 79) 80),(R u80 (R u79 Z794 79) 80)⟩,⟨Z1831,(R (R Z6256 u28 28) u77 77),Z1831,Z1831⟩,⟨(R u116 Z2911 116),(R Z7538 u95 95),(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4850 u107 107)⟩,⟨⟨Z1032,(R Z5689 u100 100),Z1032,Z1032⟩,⟨Z2070,(R Z6552 u28 28),Z2070,Z2070⟩,⟨(R u126 Z3201 126),(R Z7769 u95 95),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R (R (R Z5001 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨Z141,Z5308,Z141,Z141⟩,⟨Z1338,(R (R (R Z5813 u63 63) u107 107) u127 127),Z1338,Z1338⟩,⟨(R (R (R Z2345 u77 77) u110 110) u111 111),Z6874,(R (R (R Z2345 u77 77) u110 110) u111 111),(R (R (R Z2345 u77 77) u110 110) u111 111)⟩,Z3663⟩,⟨⟨Z484,(R Z5448 u100 100),Z484,Z484⟩,⟨(R u65 Z1695 65),Z6014,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z7176 u75 75) u77 77),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z4683⟩,⟨⟨Z859,Z5578,Z859,Z859⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6368 u95 95),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z2947 57),(R (R Z7602 u95 95) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4874 u107 107)⟩,⟨⟨Z1082,Z5713,Z1082,Z1082⟩,⟨Z2136,Z6614,Z2136,Z2136⟩,⟨Z3351,Z7799,Z3351,Z3351⟩,(R (R Z5035 u63 63) u127 127)⟩⟩,⟨⟨⟨Z269,(R Z5358 u100 100),Z269,Z269⟩,⟨Z1423,Z5841,Z1423,Z1423⟩,⟨(R u80 Z2500 80),Z6900,(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3866⟩,⟨⟨Z546,(R (R Z5472 u63 63) u127 127),Z546,Z546⟩,⟨Z1737,Z6074,Z1737,Z1737⟩,⟨Z2771,(R (R Z7256 u28 28) u75 75),Z2771,Z2771⟩,Z4774⟩,⟨⟨(R u84 Z905 84),(R (R Z5631 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1954,Z6424,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7696 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4899⟩,⟨⟨(R u7 Z1135 7),Z5743,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,Z6698,Z2194,Z2194⟩,Z3390,Z5202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5258,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1226 84),(R (R Z5773 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2254,Z6802,Z2254,Z2254⟩,Z3500⟩,⟨⟨(R u1 Z389 1),(R Z5388 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5867 u63 63) u127 127),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6997 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4291⟩,⟨⟨(R (R (R Z673 u16 16) u30 30) u142 142),(R (R Z5508 u63 63) u127 127),(R (R (R Z673 u16 16) u30 30) u142 142),(R (R (R Z673 u16 16) u30 30) u142 142)⟩,⟨(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R (R Z6200 u75 75) u95 95),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z7508,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩,(R (R Z4837 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5669 u100 100),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1996 7),Z6508,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z3105 116),(R Z7750 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4960⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5290,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6848 u95 95),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3613⟩,⟨⟨Z464,(R (R Z5414 u63 63) u127 127),Z464,Z464⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5990 u28 28),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2647 116),(R (R Z7128 u28 28) u95 95),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4567⟩,⟨⟨(R u80 Z803 80),(R (R Z5550 u63 63) u127 127),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R (R Z1844 u52 52) u164 164),(R Z6272 u77 77),(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,⟨(R u116 Z2917 116),(R Z7568 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩,Z4857⟩,⟨⟨Z1054,(R Z5694 u100 100),Z1054,Z1054⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z6560 u28 28) u111 111),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u126 Z3302 126),(R Z7775 u95 95),(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z5016⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5312 u63 63) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1353,Z5817,Z1353,Z1353⟩,⟨Z2412,(R Z6885 u77 77),Z2412,Z2412⟩,Z3696⟩,⟨⟨Z488,(R (R (R Z5453 u63 63) u100 100) u127 127),Z488,Z488⟩,⟨(R u65 Z1703 65),Z6026,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2732,(R (R Z7217 u28 28) u75 75),Z2732,Z2732⟩,(R (R Z4719 u63 63) u127 127)⟩,⟨⟨Z884,Z5584,Z884,Z884⟩,⟨(R (R Z1923 u69 69) u103 103),Z6386,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u121 Z2952 121),(R Z7645 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4884⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5719 u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6638,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3357,Z7823,Z3357,Z3357⟩,(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨Z292,Z5363,Z292,Z292⟩,⟨(R u84 Z1429 84),Z5848,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2512 57),(R (R Z6907 u28 28) u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4019⟩,⟨⟨Z561,Z5486,Z561,Z561⟩,⟨Z1755,(R Z6092 u111 111),Z1755,Z1755⟩,⟨(R u126 Z2807 126),(R (R (R Z7262 u75 75) u95 95) u111 111),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4781⟩,⟨⟨Z909,(R (R Z5642 u63 63) u127 127),Z909,Z909⟩,⟨Z1963,(R Z6440 u111 111),Z1963,Z1963⟩,⟨Z3018,Z7714,Z3018,Z3018⟩,(R (R Z4903 u63 63) u127 127)⟩,⟨⟨(R u7 Z1143 7),(R (R Z5749 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,Z6719,Z2207,Z2207⟩,Z3417,(R Z5210 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5233,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1182,(R Z5755 u107 107),Z1182,Z1182⟩,⟨Z2243,(R Z6739 u95 95),Z2243,Z2243⟩,Z3427⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5372 u63 63) u127 127),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u84 Z1434 84),Z5853,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2541 121),(R Z6920 u77 77),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z587,Z5494,Z587,Z587⟩,⟨(R Z1760 u100 100),(R Z6130 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2816 126),(R Z7273 u75 75),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4793⟩,⟨⟨(R Z940 u20 20),(R Z5653 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1974 u110 110),(R Z6460 u95 95),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3033 57),(R (R Z7735 u28 28) u95 95),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4935⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5270,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1244 57),Z5779,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2259,Z6831,Z2259,Z2259⟩,Z3517⟩,⟨⟨(R (R Z436 u75 75) u77 77),(R (R Z5396 u63 63) u127 127),(R (R Z436 u75 75) u77 77),(R (R Z436 u75 75) u77 77)⟩,⟨(R (R Z1498 u77 77) u94 94),(R (R Z5872 u63 63) u127 127),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R u116 Z2602 116),(R Z7005 u95 95),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R u80 Z689 80),(R (R Z5523 u100 100) u107 107),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1819,(R Z6216 u75 75),Z1819,Z1819⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7527 u28 28),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,(R Z4843 u100 100)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5674 u100 100) u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2042,Z6530,Z2042,Z2042⟩,⟨Z3120,(R (R Z7756 u28 28) u111 111),Z3120,Z3120⟩,(R (R Z4978 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5296,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5803 u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2294 u100 100),Z6856,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3641⟩,⟨⟨Z476,Z5429,Z476,Z476⟩,⟨(R u1 Z1663 1),Z6000,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z7134 u28 28) u111 111),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R (R (R Z4619 u63 63) u107 107) u127 127)⟩,⟨⟨(R u1 Z823 1),Z5560,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1888,Z6350,Z1888,Z1888⟩,⟨Z2924,(R Z7591 u28 28),Z2924,Z2924⟩,Z4864⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5703 u100 100),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u57 Z2095 57),(R Z6580 u95 95),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3315 u127 127),(R Z7783 u95 95),(R Z3315 u127 127),(R Z3315 u127 127)⟩,(R Z5023 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5338,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1389 u95 95),Z5833,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6892 u95 95),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3754⟩,⟨⟨Z497,(R Z5464 u107 107),Z497,Z497⟩,⟨Z1718,Z6050,Z1718,Z1718⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z7238 u28 28) u75 75),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4741⟩,⟨⟨(R u84 Z894 84),(R (R (R Z5597 u63 63) u100 100) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1937,Z6406,Z1937,Z1937⟩,⟨(R u121 Z2957 121),(R Z7655 u95 95),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4890⟩,⟨⟨Z1121,Z5736,Z1121,Z1121⟩,⟨Z2171,Z6660,Z2171,Z2171⟩,⟨Z3378,(R Z7843 u111 111),Z3378,Z3378⟩,(R (R Z5050 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5248 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1203 u20 20),(R (R (R Z5760 u63 63) u107 107) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2247,(R Z6757 u75 75),Z2247,Z2247⟩,Z3443⟩,⟨⟨(R u7 Z335 7),Z5378,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1438 84),Z5858,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2548 121),Z6978,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4239⟩,⟨⟨(R u80 Z591 80),(R (R Z5498 u63 63) u127 127),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R Z1764 u100 100),(R Z6160 u111 111),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2826,(R (R Z7355 u28 28) u77 77),Z2826,Z2826⟩,(R (R Z4812 u63 63) u127 127)⟩,⟨⟨(R u84 Z952 84),(R Z5660 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1984 7),(R Z6484 u111 111),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3059 121),(R Z7741 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4943 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5275,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1268 121),Z5784,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2264,(R Z6840 u28 28),Z2264,Z2264⟩,Z3545⟩,⟨⟨Z450,Z5401,Z450,Z450⟩,⟨(R (R Z1577 u15 15) u63 63),(R Z5964 u75 75),(R (R Z1577 u15 15) u63 63),(R (R Z1577 u15 15) u63 63)⟩,⟨(R (R Z2634 u52 52) u179 179),Z7018,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,(R Z4499 u100 100)⟩,⟨⟨(R u80 (R u79 Z788 79) 80),Z5532,(R u80 (R u79 Z788 79) 80),(R u80 (R u79 Z788 79) 80)⟩,⟨Z1825,(R Z6244 u77 77),Z1825,Z1825⟩,⟨Z2908,(R Z7534 u95 95),Z2908,Z2908⟩,(R Z4847 u100 100)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2052,(R Z6544 u28 28),Z2052,Z2052⟩,⟨(R u126 Z3195 126),(R (R Z7763 u28 28) u111 111),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4998 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5303,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1328,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1328,Z1328⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6865,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3649⟩,⟨⟨Z481,(R Z5444 u100 100),Z481,Z481⟩,⟨(R u65 Z1689 65),Z6008,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2703 116),(R (R Z7142 u95 95) u111 111),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z4659⟩,⟨⟨(R u65 Z849 65),(R (R Z5571 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1903,Z6360,Z1903,Z1903⟩,⟨(R u57 Z2941 57),(R Z7596 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4870 u107 107)⟩,⟨⟨Z1076,(R (R (R Z5707 u63 63) u100 100) u127 127),Z1076,Z1076⟩,⟨(R u121 Z2119 121),(R (R Z6592 u95 95) u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,(R Z7793 u95 95),Z3321,Z3321⟩,(R (R (R Z5028 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨Z247,(R Z5353 u100 100),Z247,Z247⟩,⟨(R (R Z1393 u75 75) u95 95),Z5838,(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨Z2497,Z6896,Z2497,Z2497⟩,Z3824⟩,⟨⟨Z517,Z5469,Z517,Z517⟩,⟨Z1729,Z6060,Z1729,Z1729⟩,⟨Z2766,(R (R Z7252 u28 28) u75 75),Z2766,Z2766⟩,Z4749⟩,⟨⟨(R u84 Z902 84),(R (R Z5616 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6416 u95 95),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2962 121),(R Z7692 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4896⟩,⟨⟨(R Z1127 u94 94),Z5740,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2186,(R Z6680 u111 111),Z2186,Z2186⟩,Z3385,Z5054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5253 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1219 84),Z5768,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2251,(R Z6774 u77 77),Z2251,Z2251⟩,Z3491⟩,⟨⟨(R u7 Z341 7),(R Z5385 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1447,(R (R Z5862 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2560,(R Z6993 u28 28),Z2560,Z2560⟩,Z4271⟩,⟨⟨(R Z625 u15 15),(R (R Z5505 u63 63) u127 127),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1787,(R Z6188 u75 75),Z1787,Z1787⟩,⟨(R Z2851 u63 63),(R Z7378 u77 77),(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4824⟩,⟨⟨(R u84 Z998 84),(R Z5665 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1992 7),(R Z6500 u95 95),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7747 u28 28),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,Z4950⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5282 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1276 121),(R (R Z5788 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2281,(R Z6844 u28 28),Z2281,Z2281⟩,Z3606⟩,⟨⟨Z459,Z5409,Z459,Z459⟩,⟨(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),Z5980,(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160)⟩,⟨(R u116 Z2644 116),(R Z7085 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R (R Z4551 u63 63) u127 127)⟩,⟨⟨(R u80 Z796 80),Z5546,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1833,(R (R Z6260 u77 77) u95 95),Z1833,Z1833⟩,⟨Z2913,Z7542,Z2913,Z2913⟩,Z4852⟩,⟨⟨Z1044,(R Z5691 u100 100),Z1044,Z1044⟩,⟨(R (R Z2077 u100 100) u103 103),(R Z6554 u28 28),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u126 Z3204 126),(R Z7771 u95 95),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z5002⟩⟩,⟨⟨⟨Z156,(R (R Z5309 u63 63) u127 127),Z156,Z156⟩,⟨(R Z1339 u94 94),(R Z5814 u107 107),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2347 u77 77) u111 111),(R Z6875 u111 111),(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,Z3665⟩,⟨⟨Z485,(R Z5449 u100 100),Z485,Z485⟩,⟨(R u65 Z1698 65),Z6016,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z7203 u75 75),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,(R (R Z4691 u63 63) u127 127)⟩,⟨⟨Z864,(R (R Z5580 u63 63) u127 127),Z864,Z864⟩,⟨(R (R Z1920 u69 69) u103 103),Z6370,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7614,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R (R (R Z4875 u63 63) u107 107) u127 127)⟩,⟨⟨Z1088,Z5714,Z1088,Z1088⟩,⟨Z2145,(R Z6618 u111 111),Z2145,Z2145⟩,⟨Z3352,Z7808,Z3352,Z3352⟩,Z5036⟩⟩,⟨⟨⟨Z270,(R Z5360 u100 100),Z270,Z270⟩,⟨(R u84 Z1425 84),(R (R Z5842 u63 63) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z6903 u75 75),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3868⟩,⟨⟨Z548,(R Z5474 u107 107),Z548,Z548⟩,⟨Z1743,Z6076,Z1743,Z1743⟩,⟨(R u126 Z2800 126),(R (R Z7257 u75 75) u95 95),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4775 u107 107)⟩,⟨⟨(R u84 Z906 84),Z5632,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1956,Z6428,Z1956,Z1956⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7701 u95 95),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4900 u63 63) u127 127)⟩,⟨⟨(R u7 Z1137 7),Z5745,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2196,(R Z6708 u111 111),Z2196,Z2196⟩,Z3412,Z5205⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5259 u107 107),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5775,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2255,(R Z6808 u28 28),Z2255,Z2255⟩,Z3501⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5868 u63 63) u127 127),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z6998 u28 28) u111 111),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,Z4299⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R Z5509 u100 100),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z6204 u75 75),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z7518,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,(R Z4838 u100 100)⟩,⟨⟨(R u84 Z1004 84),(R Z5670 u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1997 7),Z6512,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z3114 116),(R (R Z7751 u28 28) u111 111),(R u116 Z3114 116),(R u116 Z3114 116)⟩,Z4963⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5291 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1282,(R Z5796 u107 107),Z1282,Z1282⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z6849 u95 95),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,Z3632⟩,⟨⟨Z469,(R (R Z5416 u63 63) u127 127),Z469,Z469⟩,⟨(R u80 Z1649 80),(R Z5992 u28 28),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2649 116),(R Z7129 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4575⟩,⟨⟨(R u80 (R Z810 u72 72) 80),(R Z5552 u107 107),(R u80 (R Z810 u72 72) 80),(R u80 (R Z810 u72 72) 80)⟩,⟨Z1871,(R Z6276 u77 77),Z1871,Z1871⟩,⟨Z2920,(R Z7578 u28 28),Z2920,Z2920⟩,(R Z4859 u107 107)⟩,⟨⟨Z1056,(R Z5695 u100 100),Z1056,Z1056⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z6566 u28 28),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u126 Z3303 126),(R Z7777 u95 95),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z5017⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5324,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1358,Z5819,Z1358,Z1358⟩,⟨(R Z2423 u15 15),Z6887,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3725⟩,⟨⟨Z489,Z5454,Z489,Z489⟩,⟨(R u65 Z1704 65),(R Z6036 u75 75),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,(R (R Z7218 u75 75) u95 95),Z2735,Z2735⟩,(R (R Z4727 u63 63) u127 127)⟩,⟨⟨(R Z885 u20 20),(R (R Z5585 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1924,(R Z6392 u111 111),Z1924,Z1924⟩,⟨(R u121 Z2953 121),(R Z7647 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4886⟩,⟨⟨Z1103,(R Z5723 u107 107),Z1103,Z1103⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6644 u111 111),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3359,(R Z7824 u111 111),Z3359,Z3359⟩,Z5042⟩⟩,⟨⟨⟨Z293,(R Z5364 u107 107),Z293,Z293⟩,⟨Z1430,(R (R Z5849 u63 63) u127 127),Z1430,Z1430⟩,⟨(R u57 Z2515 57),(R (R Z6908 u75 75) u95 95),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4055⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u140 140),(R (R Z5487 u63 63) u127 127),(R (R (R Z569 u16 16) u28 28) u140 140),(R (R (R Z569 u16 16) u28 28) u140 140)⟩,⟨Z1756,(R Z6104 u75 75),Z1756,Z1756⟩,⟨(R u126 Z2809 126),(R (R Z7264 u75 75) u95 95),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4782⟩,⟨⟨Z910,Z5645,Z910,Z910⟩,⟨Z1966,Z6446,Z1966,Z1966⟩,⟨(R u57 Z3020 57),Z7723,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4928 u107 107)⟩,⟨⟨(R u7 Z1145 7),Z5750,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2208,Z6720,Z2208,Z2208⟩,Z3420,(R Z5213 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5234 u63 63) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1191,(R Z5756 u107 107),Z1191,Z1191⟩,⟨Z2244,(R (R Z6754 u28 28) u75 75),Z2244,Z2244⟩,Z3428⟩,⟨⟨(R Z298 u69 69),(R Z5373 u107 107),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1435 84),Z5854,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2542 121),(R Z6926 u77 77),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4211⟩,⟨⟨Z588,Z5495,Z588,Z588⟩,⟨(R Z1761 u100 100),(R Z6132 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z2818 126),(R Z7274 u75 75),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4794⟩,⟨⟨(R Z942 u20 20),(R Z5656 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1975 u110 110),Z6468,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3034 57),(R (R Z7736 u28 28) u95 95),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5271,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1245 57),Z5781,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2260,Z6832,Z2260,Z2260⟩,Z3519⟩,⟨⟨Z440,Z5397,Z440,Z440⟩,⟨Z1554,Z5954,Z1554,Z1554⟩,⟨Z2611,(R (R Z7006 u95 95) u111 111),Z2611,Z2611⟩,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R Z5524 u100 100),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨Z1820,(R (R Z6224 u75 75) u111 111),Z1820,Z1820⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R Z7528 u28 28) u111 111),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,(R Z4844 u100 100)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5676 u100 100) u107 107),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2044,(R (R Z6536 u28 28) u95 95),Z2044,Z2044⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7759 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5297 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5804 u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2295,Z6858,Z2295,Z2295⟩,Z3642⟩,⟨⟨Z478,(R (R Z5430 u63 63) u127 127),Z478,Z478⟩,⟨(R u1 Z1666 1),Z6002,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2697 116),(R Z7136 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z4623⟩,⟨⟨(R u65 Z843 65),Z5562,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z6352,Z1893,Z1893⟩,⟨Z2928,(R Z7592 u28 28),Z2928,Z2928⟩,Z4866⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R (R (R Z5704 u63 63) u100 100) u127 127),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u57 Z2102 57),(R Z6584 u95 95),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3317,(R Z7787 u95 95),Z3317,Z3317⟩,(R Z5024 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5340 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1390 u75 75) u95 95),(R (R Z5834 u63 63) u127 127),(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),Z6893,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,Z3756⟩,⟨⟨Z503,Z5466,Z503,Z503⟩,⟨Z1723,Z6052,Z1723,Z1723⟩,⟨Z2748,(R (R (R Z7248 u28 28) u75 75) u95 95),Z2748,Z2748⟩,(R Z4742 u107 107)⟩,⟨⟨Z897,Z5598,Z897,Z897⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6408,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2959 121),(R Z7656 u95 95),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4891⟩,⟨⟨(R Z1123 u94 94),(R (R Z5737 u63 63) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2177,(R Z6664 u111 111),Z2177,Z2177⟩,⟨Z3380,Z7845,Z3380,Z3380⟩,Z5051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5249 u100 100) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1205 u20 20),Z5762,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2248,(R Z6759 u75 75),Z2248,Z2248⟩,Z3447⟩,⟨⟨(R u7 Z337 7),Z5380,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1439,(R (R Z5859 u63 63) u127 127),Z1439,Z1439⟩,⟨(R u121 Z2550 121),(R Z6982 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4243⟩,⟨⟨Z609,Z5500,Z609,Z609⟩,⟨Z1767,(R (R Z6172 u75 75) u77 77),Z1767,Z1767⟩,⟨Z2828,(R (R Z7357 u28 28) u77 77),Z2828,Z2828⟩,Z4816⟩,⟨⟨Z958,(R Z5661 u100 100),Z958,Z958⟩,⟨(R u7 Z1986 7),Z6492,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7742 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,Z4946⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5276 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1270 121),(R (R Z5785 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2265,(R Z6841 u28 28),Z2265,Z2265⟩,Z3546⟩,⟨⟨Z452,(R (R Z5402 u63 63) u127 127),Z452,Z452⟩,⟨(R (R Z1578 u15 15) u63 63),(R Z5968 u77 77),(R (R Z1578 u15 15) u63 63),(R (R Z1578 u15 15) u63 63)⟩,⟨(R (R Z2635 u52 52) u179 179),Z7027,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,(R Z4507 u100 100)⟩,⟨⟨(R u80 (R u79 Z790 79) 80),Z5540,(R u80 (R u79 Z790 79) 80),(R u80 (R u79 Z790 79) 80)⟩,⟨Z1827,(R Z6248 u77 77),Z1827,Z1827⟩,⟨(R u116 Z2909 116),(R Z7535 u95 95),(R u116 Z2909 116),(R u116 Z2909 116)⟩,(R (R (R Z4848 u63 63) u100 100) u127 127)⟩,⟨⟨(R u84 Z1017 84),(R (R (R Z5686 u63 63) u100 100) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2053,(R Z6548 u28 28),Z2053,Z2053⟩,⟨(R u126 Z3197 126),(R Z7765 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4999 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5304,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1336 u94 94),(R Z5811 u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6866 u111 111),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3651⟩,⟨⟨Z482,(R (R Z5445 u100 100) u107 107),Z482,Z482⟩,⟨(R u65 Z1692 65),Z6010,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7148,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,(R (R Z4671 u63 63) u127 127)⟩,⟨⟨(R u65 Z854 65),Z5575,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1905,(R Z6362 u28 28),Z1905,Z1905⟩,⟨(R u57 Z2945 57),(R Z7597 u95 95),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4871 u107 107)⟩,⟨⟨Z1077,Z5710,Z1077,Z1077⟩,⟨(R u121 Z2126 121),(R Z6600 u95 95),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3325,(R (R Z7795 u95 95) u111 111),Z3325,Z3325⟩,Z5030⟩⟩,⟨⟨⟨Z267,(R (R Z5354 u100 100) u107 107),Z267,Z267⟩,⟨Z1421,Z5839,Z1421,Z1421⟩,⟨(R u80 Z2498 80),Z6897,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3825⟩,⟨⟨(R Z518 u15 15),Z5470,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1734,(R Z6062 u28 28),Z1734,Z1734⟩,⟨Z2767,(R (R Z7253 u28 28) u75 75),Z2767,Z2767⟩,(R (R Z4750 u63 63) u127 127)⟩,⟨⟨(R u84 Z903 84),(R Z5618 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1951,Z6418,Z1951,Z1951⟩,⟨(R u121 Z2963 121),(R Z7693 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4897 u63 63) u127 127)⟩,⟨⟨(R Z1128 u94 94),Z5741,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2187 u110 110),(R Z6690 u111 111),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3386,(R (R Z5055 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5256 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1221 84),Z5770,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2252,Z6794,Z2252,Z2252⟩,Z3495⟩,⟨⟨(R u7 Z344 7),(R Z5386 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1459,Z5864,Z1459,Z1459⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z6995 u28 28),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z4275⟩,⟨⟨Z652,Z5506,Z652,Z652⟩,⟨Z1788,(R Z6192 u75 75),Z1788,Z1788⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z7379 u77 77),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,(R (R Z4825 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5667 u100 100),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1993 7),Z6502,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7748 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,(R (R Z4951 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5283 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1277 121),(R Z5792 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2284,(R (R Z6845 u28 28) u111 111),Z2284,Z2284⟩,Z3609⟩,⟨⟨Z461,Z5410,Z461,Z461⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5984,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2645 116),(R Z7097 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R Z4555 u107 107)⟩,⟨⟨(R u80 Z797 80),Z5547,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1836,(R Z6264 u77 77),Z1836,Z1836⟩,⟨Z2914,Z7548,Z2914,Z2914⟩,Z4853⟩,⟨⟨Z1046,(R (R (R Z5692 u63 63) u100 100) u127 127),Z1046,Z1046⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),(R Z6556 u28 28),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7772 u95 95),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,Z5010⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5310,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1340 u94 94),(R (R (R Z5815 u63 63) u107 107) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2402,(R Z6878 u111 111),Z2402,Z2402⟩,Z3690⟩,⟨⟨Z486,(R Z5450 u100 100),Z486,Z486⟩,⟨(R u65 Z1700 65),(R Z6018 u111 111),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2719,(R Z7204 u75 75),Z2719,Z2719⟩,(R (R Z4707 u63 63) u127 127)⟩,⟨⟨Z873,Z5582,Z873,Z873⟩,⟨(R (R Z1921 u69 69) u103 103),Z6374,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u121 Z2949 121),Z7623,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4881⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5715,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2151,Z6628,Z2151,Z2151⟩,⟨Z3353,Z7818,Z3353,Z3353⟩,Z5038⟩⟩,⟨⟨⟨Z290,(R Z5361 u100 100),Z290,Z290⟩,⟨Z1427,Z5843,Z1427,Z1427⟩,⟨Z2507,(R Z6905 u75 75),Z2507,Z2507⟩,Z3975⟩,⟨⟨Z550,(R Z5475 u107 107),Z550,Z550⟩,⟨Z1744,Z6082,Z1744,Z1744⟩,⟨(R u126 Z2803 126),(R (R Z7258 u75 75) u95 95),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4777⟩,⟨⟨Z907,(R (R Z5637 u63 63) u127 127),Z907,Z907⟩,⟨Z1957,Z6430,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7705,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4901⟩,⟨⟨(R u7 Z1139 7),(R (R Z5746 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,Z6713,Z2198,Z2198⟩,Z3413,Z5206⟩⟩⟩,⟨⟨⟨⟨Z35,Z5263,Z35,Z35⟩,⟨Z1235,Z5776,Z1235,Z1235⟩,⟨Z2256,Z6814,Z2256,Z2256⟩,Z3503⟩,⟨⟨(R u1 Z398 1),Z5391,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5869,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u116 Z2589 116),(R Z7000 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z4303⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z5517,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),(R Z6208 u75 75),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),(R Z7523 u28 28),(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,(R Z4839 u100 100)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2030,Z6514,Z2030,Z2030⟩,⟨(R u116 Z3115 116),(R Z7753 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩,Z4964⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5292,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1288,(R Z5798 u107 107),Z1288,Z1288⟩,⟨(R Z2291 u107 107),(R Z6851 u95 95),(R Z2291 u107 107),(R Z2291 u107 107)⟩,Z3633⟩,⟨⟨Z470,(R (R Z5417 u63 63) u127 127),Z470,Z470⟩,⟨(R u80 Z1652 80),(R Z5994 u95 95),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2658,(R Z7130 u28 28),Z2658,Z2658⟩,(R Z4591 u107 107)⟩,⟨⟨Z811,(R Z5555 u107 107),Z811,Z811⟩,⟨Z1873,(R Z6280 u77 77),Z1873,Z1873⟩,⟨(R u116 Z2921 116),(R (R Z7588 u28 28) u95 95),(R u116 Z2921 116),(R u116 Z2921 116)⟩,Z4861⟩,⟨⟨Z1058,(R Z5696 u100 100),Z1058,Z1058⟩,⟨Z2083,(R Z6568 u28 28),Z2083,Z2083⟩,⟨(R u126 Z3304 126),(R Z7778 u95 95),(R u126 Z3304 126),(R u126 Z3304 126)⟩,Z5018⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5326 u63 63) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1360,(R (R Z5822 u63 63) u127 127),Z1360,Z1360⟩,⟨(R (R Z2427 u15 15) u63 63),Z6888,(R (R Z2427 u15 15) u63 63),(R (R Z2427 u15 15) u63 63)⟩,Z3729⟩,⟨⟨Z490,(R Z5455 u107 107),Z490,Z490⟩,⟨Z1706,(R Z6040 u77 77),Z1706,Z1706⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7227 u75 75),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R (R Z4729 u63 63) u127 127)⟩,⟨⟨(R Z887 u20 20),(R (R Z5586 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1925,Z6398,Z1925,Z1925⟩,⟨(R u121 Z2954 121),(R Z7648 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4887⟩,⟨⟨Z1105,Z5730,Z1105,Z1105⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6652,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3372,(R Z7827 u111 111),Z3372,Z3372⟩,Z5044⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5367,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u84 Z1431 84),Z5850,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2518 57),(R Z6909 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4059⟩,⟨⟨(R u80 Z583 80),Z5491,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1757,Z6114,Z1757,Z1757⟩,⟨(R u126 Z2812 126),(R Z7265 u75 75),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4783 u63 63) u127 127)⟩,⟨⟨Z915,(R (R Z5646 u63 63) u127 127),Z915,Z915⟩,⟨Z1969,Z6448,Z1969,Z1969⟩,⟨(R u57 Z3021 57),Z7729,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4931⟩,⟨⟨(R u7 Z1146 7),(R (R Z5751 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2210 u171 171),(R Z6721 u28 28),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3422,Z5216⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24934 ok24934)
